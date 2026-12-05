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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Counterexamples and Source Discrepancy Witnesses for `thm:convergence` (`arXiv:2210.11538v1`)

Constructs formal Lean 4 counterexamples under standard Lean axioms on genuine
`IsRegularSampleLoss`, `IsBoundedClosedConvex`, `IsClusteringStructure`, `globalMeasure`, and
`resampledMeasure` models refuting the uncorrected probability and step-size claims in Theorem
`thm:convergence` (`theoretical_results.tex` and
`proof.tex`):

1. **Unconditional step-`(R + 1)` reclustering failure (`thm:convergence`)**:
   `erratum_thm_convergence_recluster_prob_counterexample` refutes the failure tail
   `((ρ₂ / m^(1 - ρ₁)) * p)^R + (m / c_min) * 4 d u'' / (1 + n c_min L̂ D)^d`
   claimed at `(R + 1)` resampled steps (`srFcaResampled ... (R + 1)`) for EVERY `R ≥ 1`,
   arbitrarily large `n_min ≥ n₀`, and ALL positive constants `(u, ρ₁, ρ₂, b₂, u'')` with
   `ρ₁ ∈ (0, 1)`, via the 16-client `scaledLqGrad (8 * √N)` model (`ErrataModels.lean`).
2. **Sharpness of `0 < η ≤ 1 / L` (`erratum_thm_convergence_step_size_counterexample`)**:
   - **Part (a) (`η = 0`)**: satisfies `0 ≤ η ≤ 1 / L`, yet `(1 - μ / L)^(T / 2) * D + 2 B = 0`
     while both `srFca` and `srFcaResampled` freeze at `0` for all `T ≥ 1` and `R ≥ 1`, failing
     the recovery and iterate-error event with probability `1`.
   - **Part (b) (`η = 4`)**: satisfies `0 < η` (violating `η ≤ 1 / L`), yet for all `T ≥ 1` and
     `R ≥ 1`, projected GD oscillates between `{2, -2}` and `{-2, 2}`, leaving iterate error `≥ 1`
     against `(1 - μ / L)^(T / 2) * D + 2 B = 0` with probability `1` for both `srFca` and
     `srFcaResampled`.

## Main declarations

* `Papers.arxiv_2210_11538.erratum_thm_convergence_recluster_prob_counterexample`,
  `Papers.arxiv_2210_11538.erratum_thm_convergence_step_size_counterexample`.

## Source correspondence

* `theoretical_results.tex`: Theorem `\label{thm:convergence}`.
* `proof.tex`: Appendix E.

## Formalization Notes

See `Papers/arxiv_2210_11538/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Step-`(R + 1)` Reclustering Failure in `thm:convergence` -/

section ReclusterProbCounterexample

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
    split_ifs
    rfl
  have hout8 : (mergeClusters 𝒞' ω (1 / 2) 4).1 8 = some (repOf ⟨a8, ha8'⟩) := by
    rw [mergeClusters_def]
    dsimp only
    rw [h𝒞'_top 8 (by decide)]
    change (if h : a8 ∈ active' then
      if 4 ≤ (mergedClients ⟨a8, h⟩).card then some (repOf ⟨a8, h⟩) else none else none) =
      some (repOf ⟨a8, ha8'⟩)
    split_ifs
    rfl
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

private lemma multistep_collapse_sixteen {N : ℕ} (hN : 1 ≤ N) (R : ℕ)
    (samps : Fin (R + 2) → (i : Fin 16) → Fin N → ℝ)
    (hs0 : ∀ i : Fin 16, 8 ≤ i.1 → ∀ j : Fin N, samps 0 i j = 1 / (8 * Real.sqrt N))
    (hbig : Real.sqrt N / 2 < ∑ j : Fin N, samps (Fin.last (R + 1)) 0 j)
    (h01 : ∀ j : Fin N, samps (Fin.last (R + 1)) 0 j = 1 ∨
      samps (Fin.last (R + 1)) 0 j = -1)
    (hrest : ∀ i : Fin 16, i ≠ 0 → ∀ j : Fin N,
      samps (Fin.last (R + 1)) i j = if i.1 < 8 then 0 else 1 / (8 * Real.sqrt N)) :
    ¬ EquivOptClustering
      (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
        (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) (1 / 4) 1 (1 / 2) 4 1 (R + 1) 0 samps).1
      (fun i : Fin 16 ↦ if i.1 < 8 then (0 : Fin 2) else 1) := by
  let sampsPrev : Fin (R + 1) → (i : Fin 16) → Fin N → ℝ := fun r ↦ samps r.castSucc
  have hsPrev0 : ∀ i : Fin 16, 8 ≤ i.1 → ∀ j : Fin N,
      sampsPrev 0 i j = 1 / (8 * Real.sqrt N) := fun i hi j ↦ by
    dsimp only [sampsPrev]; rw [Fin.castSucc_zero]; exact hs0 i hi j
  obtain ⟨hact_ne, hact_card⟩ := srFcaResampled_sixteen_inv hN R sampsPrev hsPrev0
  rw [srFcaResampled_succ]
  exact refineStep_collapse_sixteen hN _ hact_ne hact_card _ hbig h01 hrest

/-- Counterexample to Theorem `\label{thm:convergence}` (`theoretical_results.tex:97–103`,
`proof.tex:573–605`): for arbitrary positive `(u, ρ₁, ρ₂, b₂, u'')` with `ρ₁ ∈ (0, 1)` and
threshold `n₀ : ℕ`, there exists a genuine 1D, 2-cluster (`m = 16`, `C = 2`, `c_min = 8`, `t = 4`,
`β = 1/4`, `thresh = 1/2`, `μ = L = η = T = 1`, `ε₁ = 0`, `ε₂ = 1`, `H_grad = 0`) system with
`n₀ ≤ minSampleSize n` and satisfying all `thm:init` and `thm:refine` side conditions, such that
for EVERY `R : ℕ` with `1 ≤ R`, the claimed `(R + 1)`-step resampled failure probability bound
`((ρ₂ / m^(1 - ρ₁)) * p)^R + (m / c_min) * 4 d u'' / (1 + n c_min L̂ D)^d` is strictly smaller
than the actual failure probability (`≥ 3 / 32`) under `resampledMeasure 𝒟 n (R + 1)`. -/
theorem erratum_thm_convergence_recluster_prob_counterexample
    (u ρ₁ ρ₂ b₂ u'' : ℝ) (hu : 0 < u) (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1)
    (hρ₂ : 0 < ρ₂) (hb₂ : 0 < b₂) (hu'' : 0 < u'') (n₀ : ℕ) :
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
      0 < D ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < β ∧ β < 1 / 2 ∧
      0 < t ∧ t ≤ minClusterSize CStar ∧
      (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ) ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧ 0 < T ∧
      (∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ 0) ∧
      let Lhat : ℝ := euclidLipNorm Lcoord
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      let B : ℝ := Real.sqrt (2 * Lhat * ε₁ / μ)
      let Δ' : ℝ := Δ - μ * B / 2
      0 < Δ ∧ 0 < Δ' ∧
      u * (d : ℝ) ≤ ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
        (D ^ ((2 : ℝ) / 3) * Lhat ^ ((2 : ℝ) / 3)) ∧
      u * (d : ℝ) ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ' ^ ((4 : ℝ) / 3)) / D ^ ((2 : ℝ) / 3))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) /
          (Lhat ^ 2 * Real.log (minClusterSize CStar : ℝ))) ∧
      ∀ (R : ℕ), 1 ≤ R →
        let p : ℝ := (m : ℝ) * (d : ℝ) * Real.exp (-(minSampleSize n : ℝ) * b₂ * Δ /
          (Lhat * Real.sqrt d))
        let claimedTail : ℝ := ((ρ₂ / (m : ℝ) ^ (1 - ρ₁)) * p) ^ R +
          ((m : ℝ) / (minClusterSize CStar : ℝ)) *
            (4 * (d : ℝ) * u'' /
              (1 + (minSampleSize n : ℝ) * (minClusterSize CStar : ℝ) * Lhat * D) ^ d)
        claimedTail <
          (resampledMeasure 𝒟 n (R + 1)).real {samps |
            ¬ EquivOptClustering
              (srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps).1 CStar} ∧
        ∀ Λ : ℝ, claimedTail <
          (resampledMeasure 𝒟 n (R + 1)).real {samps |
            let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
            ¬ (EquivOptClustering res.1 CStar ∧
              ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
                ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                  (1 - μ * η) ^ ((T : ℝ) / 2) * D + Λ + 2 * B)} := by
  classical
  let u_req : ℝ := max (max u (n₀ : ℝ)) (6 * u'')
  have hu_req : 0 < u_req := lt_of_lt_of_le hu ((le_max_left _ _).trans (le_max_left _ _))
  let ε_tail : ℝ := (3 / 64 : ℝ) / max 1 (ρ₂ * 16)
  have hε_tail_pos : 0 < ε_tail := div_pos (by norm_num) (lt_max_of_lt_left zero_lt_one)
  obtain ⟨N, hN_ge1, hN_cond1, hN_cond2, hN_cond3, hN_exp⟩ :=
    exists_nat_asymptotic_M hu_req (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (2 : ℝ) ≤ 8)
      (by positivity : 0 < b₂ / 8) hε_tail_pos
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hu_req_le_N : u_req ≤ (N : ℝ) := by
    have hrpow_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hq_le : (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hfrac_le : ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
        (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) := by
      calc ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
            (4 : ℝ) ^ ((2 : ℝ) / 3)
          ≤ ((N : ℝ) * 1) / (4 : ℝ) ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hrpow_le hq_le (by positivity) hN_real_pos.le) (by positivity)
        _ = (N : ℝ) / (4 : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_one]
        _ ≤ (N : ℝ) / 1 := div_le_div_of_nonneg_left hN_real_pos.le zero_lt_one h4_ge
        _ = (N : ℝ) := div_one _
    exact hN_cond2.trans hfrac_le
  have hn₀_le_N : n₀ ≤ N := by
    have : (n₀ : ℝ) ≤ (N : ℝ) :=
      ((le_max_right u (n₀ : ℝ)).trans (le_max_left _ _)).trans hu_req_le_N
    exact_mod_cast this
  have h6u_le_N : 6 * u'' ≤ (N : ℝ) := (le_max_right _ _).trans hu_req_le_N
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
  have hu_le_req : u ≤ u_req := (le_max_left u (n₀ : ℝ)).trans (le_max_left _ _)
  have hside1 : u * ((1 : ℕ) : ℝ) ≤
      ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
        ((4 : ℝ) ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) := by
    rw [hn_min, hLhat_eq, Nat.cast_one, mul_one]
    exact hu_le_req.trans hN_cond1
  have hside2 : u * ((1 : ℕ) : ℝ) ≤ min
      (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
        (4 : ℝ) ^ ((2 : ℝ) / 3))
      (((minSampleSize n : ℝ) ^ 2 * (1 / 8 : ℝ) ^ 2) /
        (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) := by
    rw [hn_min, hLhat_eq, hcmin, Nat.cast_one, mul_one]
    exact le_min (hu_le_req.trans hN_cond2) (hu_le_req.trans hN_cond3)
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
    fun i w ↦ aestronglyMeasurable_scaledLqLoss 𝒟 M i w,
    fun i ↦ integrable_scaledLqLoss_zero 𝒟 M i,
    h𝒲, hn_min ▸ hN_pos, hLhat_pos, by norm_num, hclust, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by rw [hcmin]; norm_num, by rw [hcmin]; norm_num,
    zero_lt_one, by norm_num, Metric.mem_closedBall_self (by norm_num), zero_lt_one, hhet, ?_⟩
  dsimp only
  rw [hΔ_eq, hB_eq, hΔ'_eq]
  refine ⟨by norm_num, by norm_num, hside1, hside2, ?_⟩
  intro R hR
  rw [hn_min, hLhat_eq, hcmin, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, mul_one, mul_one,
    pow_one]
  let p : ℝ := (16 : ℝ) * 1 * Real.exp (-(N : ℝ) * b₂ * (1 / 8) / (2 + M))
  let x : ℝ := (ρ₂ / (16 : ℝ) ^ (1 - ρ₁)) * p
  have hx_nn : 0 ≤ x := by dsimp only [x, p]; positivity
  have hexp_eq : -(N : ℝ) * b₂ * (1 / 8) / (2 + M) = -(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N) :=
    by dsimp only [M]; ring
  have hx_lt : x < 3 / 64 := by
    have hm_pow : 1 ≤ (16 : ℝ) ^ (1 - ρ₁) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hρ_div : ρ₂ / (16 : ℝ) ^ (1 - ρ₁) ≤ ρ₂ := div_le_self hρ₂.le hm_pow
    have hprod_le : x ≤ max 1 (ρ₂ * 16) *
        Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) := by
      dsimp only [x, p]
      rw [hexp_eq, mul_one]
      calc (ρ₂ / (16 : ℝ) ^ (1 - ρ₁)) *
            ((16 : ℝ) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)))
          ≤ ρ₂ * ((16 : ℝ) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N))) :=
            mul_le_mul_of_nonneg_right hρ_div (by positivity)
        _ = (ρ₂ * 16) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) := by ring
        _ ≤ max 1 (ρ₂ * 16) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hmax_pos : 0 < max 1 (ρ₂ * 16) := lt_max_of_lt_left zero_lt_one
    have hlt : max 1 (ρ₂ * 16) *
        Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) < 3 / 64 :=
      (mul_comm (max 1 (ρ₂ * 16)) _).trans_lt ((lt_div_iff₀ hmax_pos).mp hN_exp)
    exact hprod_le.trans_lt hlt
  have hx_pow_lt : x ^ R < 3 / 64 :=
    (pow_le_of_le_one hx_nn (by linarith) (by omega : R ≠ 0)).trans_lt hx_lt
  have hpoly_lt : ((16 : ℝ) / 8) * (4 * 1 * u'' / (1 + (N : ℝ) * 8 * (2 + M) * 4)) < 3 / 64 := by
    have hden_gt : 192 * u'' < 1 + (N : ℝ) * 8 * (2 + M) * 4 := by
      have h8 : (32 : ℝ) ≤ 8 * (2 + M) * 4 := by linarith
      have h1 : 32 * (N : ℝ) ≤ (N : ℝ) * 8 * (2 + M) * 4 := by
        calc 32 * (N : ℝ) = (N : ℝ) * 32 := by ring
          _ ≤ (N : ℝ) * (8 * (2 + M) * 4) := mul_le_mul_of_nonneg_left h8 hN_real_pos.le
          _ = (N : ℝ) * 8 * (2 + M) * 4 := by ring
      linarith [h6u_le_N, h1]
    have hquot : 8 * u'' / (1 + (N : ℝ) * 8 * (2 + M) * 4) < 8 * u'' / (192 * u'') :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
    have hred : 8 * u'' / (192 * u'') = 1 / 24 := by
      have h192 : (192 : ℝ) * u'' = (8 * u'') * 24 := by ring
      rw [h192, div_mul_cancel_left₀ (by positivity : 8 * u'' ≠ 0), one_div]
    have hterm_eq : ((16 : ℝ) / 8) * (4 * 1 * u'' / (1 + (N : ℝ) * 8 * (2 + M) * 4)) =
        8 * u'' / (1 + (N : ℝ) * 8 * (2 + M) * 4) := by ring
    rw [hterm_eq]
    linarith [hquot, hred]
  have hclaimed_lt : x ^ R + ((16 : ℝ) / 8) * (4 * 1 * u'' / (1 + (N : ℝ) * 8 * (2 + M) * 4)) <
      3 / 32 := by
    linarith
  let S_last : Set (Fin (R + 2) → (i : Fin 16) → Fin N → ℝ) :=
    Function.eval (Fin.last (R + 1)) ⁻¹' (BigSum0 ∩ GoodAE)
  let S₀ : Set (Fin (R + 2) → (i : Fin 16) → Fin N → ℝ) :=
    Function.eval (0 : Fin (R + 2)) ⁻¹' G_top
  have hS_last_prob : (3 / 32 : ℝ) ≤ (resampledMeasure 𝒟 n (R + 1)).real S_last := by
    have hmp := measurePreserving_eval (fun _ : Fin (R + 2) ↦ globalMeasure 𝒟 n)
      (Fin.last (R + 1))
    have hpre : (resampledMeasure 𝒟 n (R + 1)).real S_last =
        (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) := by
      rw [resampledMeasure_def, Measure.real, Measure.real,
        hmp.measure_preimage hBad0_meas.nullMeasurableSet]
    exact hBad0_prob.trans_eq hpre.symm
  have hS₀_null : (resampledMeasure 𝒟 n (R + 1)) S₀ᶜ = 0 := by
    rw [resampledMeasure_def]
    exact measure_pi_eval_compl_null (fun _ : Fin (R + 2) ↦ globalMeasure 𝒟 n)
      (0 : Fin (R + 2)) hG_top_meas hG_top_null
  have : IsProbabilityMeasure (resampledMeasure 𝒟 n (R + 1)) :=
    isProbabilityMeasure_resampledMeasure 𝒟 n (R + 1)
  have hJoint_prob : (3 / 32 : ℝ) ≤ (resampledMeasure 𝒟 n (R + 1)).real (S_last ∩ S₀) :=
    hS_last_prob.trans
      (measureReal_inter_ge_of_compl_null (resampledMeasure 𝒟 n (R + 1)) hS₀_null)
  have hsub_fail : S_last ∩ S₀ ⊆ {samps |
      ¬ EquivOptClustering
        (srFcaResampled 𝒲 (scaledLqGrad M) n (1 / 4) 1 (1 / 2) 4 1 (R + 1) 0 samps).1
        CStar} := by
    intro samps ⟨⟨hbig, hg0_all, hgrest⟩, htop0⟩
    have h01 : ∀ j : Fin N, samps (Fin.last (R + 1)) 0 j = 1 ∨
        samps (Fin.last (R + 1)) 0 j = -1 := hg0_all 0 (by simp)
    have hrest' : ∀ i : Fin 16, i ≠ 0 → ∀ j : Fin N,
        samps (Fin.last (R + 1)) i j = if i.1 < 8 then 0 else 1 / M := fun i hi j ↦
      hgrest i (by simpa [Finset.mem_singleton] using hi) j
    exact multistep_collapse_sixteen hN_ge1 R samps htop0 hbig h01 hrest'
  have hmono : (resampledMeasure 𝒟 n (R + 1)).real (S_last ∩ S₀) ≤
      (resampledMeasure 𝒟 n (R + 1)).real {samps |
        ¬ EquivOptClustering
          (srFcaResampled 𝒲 (scaledLqGrad M) n (1 / 4) 1 (1 / 2) 4 1 (R + 1) 0 samps).1
          CStar} :=
    measureReal_mono hsub_fail (measure_ne_top _ _)
  have hprob1 :
      ((ρ₂ / (16 : ℝ) ^ (1 - ρ₁)) *
        ((16 : ℝ) * Real.exp (-(N : ℝ) * b₂ * (1 / 8) / (2 + M)))) ^ R +
        ((16 : ℝ) / ((8 : ℕ) : ℝ)) *
          (4 * 1 * u'' / (1 + (N : ℝ) * ((8 : ℕ) : ℝ) * (2 + M) * 4)) <
      (resampledMeasure 𝒟 n (R + 1)).real {samps |
        ¬ EquivOptClustering
          (srFcaResampled 𝒲 (scaledLqGrad M) n (1 / 4) 1 (1 / 2) 4 1 (R + 1) 0 samps).1
          CStar} := by
    have hlt' : ((ρ₂ / (16 : ℝ) ^ (1 - ρ₁)) *
        ((16 : ℝ) * Real.exp (-(N : ℝ) * b₂ * (1 / 8) / (2 + M)))) ^ R +
        ((16 : ℝ) / ((8 : ℕ) : ℝ)) *
          (4 * 1 * u'' / (1 + (N : ℝ) * ((8 : ℕ) : ℝ) * (2 + M) * 4)) < 3 / 32 := by
      simpa only [x, p, mul_one, Nat.cast_ofNat] using hclaimed_lt
    exact hlt'.trans_le (hJoint_prob.trans hmono)
  refine ⟨hprob1, fun Λ ↦ hprob1.trans_le (measureReal_mono ?_ (measure_ne_top _ _))⟩
  intro samps hs hgood
  exact hs hgood.1

end ReclusterProbCounterexample

/-! ### 2. Sharpness of Step-Size Hypothesis `0 < η ≤ 1 / L` (`thm:convergence`) -/

section StepSizeCounterexample

private lemma stepSize_metricProj_neg {D₀ a : ℝ} (hD₀ : 0 ≤ D₀) (ha : a ≤ -D₀) :
    Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D₀)
      (ofCoord ![a]) = ofCoord ![-D₀] := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D₀).Nonempty := ⟨0, by simp [hD₀]⟩
  refine ((Optimization.eq_metricProj_iff hne Metric.isClosed_closedBall
    (convex_closedBall 0 D₀)).mpr ⟨?_, fun y hy ↦ ?_⟩).symm
  · rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one, abs_neg, abs_of_nonneg hD₀]
  · rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy0 : -D₀ ≤ coord y 0 := by
      linarith [(neg_abs_le (coord y 0)), (abs_coord_one_eq_norm y).le.trans hy]
    rw [inner_eq_sum_coord, Fin.sum_univ_one]
    simp only [coord_sub, coord_ofCoord, Matrix.cons_val_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_nonneg.mpr hy0)

private lemma stepSize_projGDStep_osc (c : ℝ) (hc : |c| = 1) (T : ℕ) (hT : 1 ≤ T) :
    (projGDStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) 4
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ w - ofCoord ![c]))^[T] (ofCoord ![0]) =
    if T % 2 = 1 then ofCoord ![2 * c] else ofCoord ![-2 * c] := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  have hstep0 : projGDStep 𝒲 4 (fun w ↦ w - ofCoord ![c]) (ofCoord ![0]) = ofCoord ![2 * c] := by
    rw [projGDStep_def]
    have harg : ofCoord ![(0 : ℝ)] - (4 : ℝ) • (ofCoord ![0] - ofCoord ![c]) =
        ofCoord ![4 * c] := by ext k; fin_cases k; simp
    rw [harg]
    rcases abs_eq zero_le_one |>.mp hc with rfl | rfl
    · simpa using metricProj_closedBall_one_of_ge (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
    · simpa using stepSize_metricProj_neg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have hflip :
      projGDStep 𝒲 4 (fun w ↦ w - ofCoord ![c]) (ofCoord ![2 * c]) = ofCoord ![-2 * c] ∧
      projGDStep 𝒲 4 (fun w ↦ w - ofCoord ![c]) (ofCoord ![-2 * c]) = ofCoord ![2 * c] := by
    rcases abs_eq zero_le_one |>.mp hc with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [projGDStep_def]
        have harg : ofCoord ![(2 : ℝ) * 1] - (4 : ℝ) • (ofCoord ![2 * 1] - ofCoord ![1]) =
            ofCoord ![-2] := by ext k; fin_cases k; simp; norm_num
        rw [harg]; simpa using stepSize_metricProj_neg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
      · rw [projGDStep_def]
        have harg : ofCoord ![(-2 : ℝ) * 1] - (4 : ℝ) • (ofCoord ![-2 * 1] - ofCoord ![1]) =
            ofCoord ![10] := by ext k; fin_cases k; simp; norm_num
        rw [harg]
        simpa using metricProj_closedBall_one_of_ge (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
    · refine ⟨?_, ?_⟩
      · rw [projGDStep_def]
        have harg : ofCoord ![(2 : ℝ) * (-1)] - (4 : ℝ) • (ofCoord ![2 * (-1)] - ofCoord ![-1]) =
            ofCoord ![2] := by ext k; fin_cases k; simp; norm_num
        rw [harg]
        simpa using metricProj_closedBall_one_of_ge (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
      · rw [projGDStep_def]
        have harg : ofCoord ![(-2 : ℝ) * (-1)] - (4 : ℝ) • (ofCoord ![-2 * (-1)] - ofCoord ![-1]) =
            ofCoord ![-10] := by ext k; fin_cases k; simp; norm_num
        rw [harg]; simpa using stepSize_metricProj_neg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  induction K with
  | zero => simpa [Function.iterate_one] using hstep0
  | succ K ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    change projGDStep 𝒲 4 (fun w ↦ w - ofCoord ![c])
        (if (K + 1) % 2 = 1 then ofCoord ![2 * c] else ofCoord ![-2 * c]) =
      if (K + 2) % 2 = 1 then ofCoord ![2 * c] else ofCoord ![-2 * c]
    by_cases hmod : (K + 1) % 2 = 1
    · have hmod' : ¬ (K + 2) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte, hmod']; exact hflip.1
    · have hmod' : (K + 2) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte, hmod']; exact hflip.2

private lemma stepSize_zero_proj (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    (projGDStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) 0 g)^[T] 0 = 0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, projGDStep_def, zero_smul, sub_zero]
    exact Optimization.metricProj_eq_self (Metric.mem_closedBall_self (by norm_num))

private lemma stepSize_zero_os (i j : Fin 4) :
    oneShotCluster 1 2 (fun _ : Fin 4 ↦ (0 : EuclideanSpace ℝ (Fin 1))) i =
    oneShotCluster 1 2 (fun _ : Fin 4 ↦ (0 : EuclideanSpace ℝ (Fin 1))) j ∧
    oneShotCluster 1 2 (fun _ : Fin 4 ↦ (0 : EuclideanSpace ℝ (Fin 1))) i ≠ none := by
  classical
  let adj := thresholdAdj 1 (fun _ : Fin 4 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
  have hQ : ∀ u v : Fin 4, u ≠ v → ((0 : Fin 1) = 0 ↔ adj u v) := fun u v huv ↦ by
    simp [adj, thresholdAdj_iff, huv]
  have hP := (@optCorrCluster_eq_of_zero_cost (Fin 4) (Fin 1) _ _ adj (Classical.decRel _)
    (fun _ ↦ (0 : Fin 1)) hQ).1
  let P := @optCorrCluster (Fin 4) _ _ adj (Classical.decRel _)
  have hPall : ∀ i j : Fin 4, P i = P j := fun i j ↦ (hP i j).mpr rfl
  have hcard : ∀ i : Fin 4, 2 ≤ (clusterNodes P (P i)).card := fun i ↦ by
    have hsub : Finset.univ ⊆ clusterNodes P (P i) := fun j _ ↦ by
      rw [mem_clusterNodes_iff]; exact hPall j i
    exact (by decide : 2 ≤ (Finset.univ : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  rw [oneShotCluster_def]; dsimp only
  change (if 2 ≤ (clusterNodes P (P i)).card then some (P i) else none) =
    (if 2 ≤ (clusterNodes P (P j)).card then some (P j) else none) ∧
    (if 2 ≤ (clusterNodes P (P i)).card then some (P i) else none) ≠ none
  rw [hPall i j]
  simp only [hcard j, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self]

private lemma stepSize_zero_bad (samp : (i : Fin 4) → Fin 1 → ℝ) (T R : ℕ) :
    ¬ EquivOptClustering
      (srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
        (fun _ ↦ 1) samp (1 / 4) 0 1 2 T R 0).1
      (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let n : Fin 4 → ℕ := fun _ ↦ 1
  intro hEq
  have hwLocal : localTrainGD 𝒲 (scaledLqGrad 1) n samp 0 T 0 = fun _ ↦ 0 := by
    ext i k; rw [localTrainGD_def, stepSize_zero_proj]
  have hstep0 : (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T 0 0).1 =
      oneShotCluster 1 2 (localTrainGD 𝒲 (scaledLqGrad 1) n samp 0 T 0) := rfl
  have hstep_succ : ∀ k : ℕ, (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T (k + 1) 0).1 =
      (refineStep 𝒲 (scaledLqGrad 1) n samp (localTrainGD 𝒲 (scaledLqGrad 1) n samp 0 T 0)
        (1 / 4) 0 1 2 T 0
        (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T k 0).1).1 := fun k ↦ by
    rw [srFca_def, Function.iterate_succ_apply']; rfl
  have hstep_all : ∀ k : ℕ, ∀ i j : Fin 4,
      (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T k 0).1 i =
      (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T k 0).1 j ∧
      (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T k 0).1 i ≠ none := by
    intro k
    induction k with
    | zero => rw [hstep0, hwLocal]; exact stepSize_zero_os
    | succ k ih =>
      rw [hstep_succ k, hwLocal]
      intro i j
      obtain ⟨a₀, ha₀⟩ := Option.ne_none_iff_exists'.mp (ih 0 0).2
      have hact_eq : activeClusters (srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T k 0).1 =
          {a₀} := by
        ext c; simp only [mem_activeClusters_iff, Finset.mem_singleton]
        exact ⟨fun ⟨u, hu⟩ ↦ Option.some.inj (hu.symm.trans ((ih u 0).1.trans ha₀)),
          fun h ↦ ⟨0, h ▸ ha₀⟩⟩
      obtain ⟨rep', hrep'⟩ := refineStep_of_activeClusters_singleton 𝒲 (scaledLqGrad 1) n samp
        (fun _ ↦ 0) (1 / 4) 0 1 (by norm_num : 2 ≤ 4) T 0 hact_eq
      rw [hrep' i, hrep' j]
      exact ⟨rfl, Option.some_ne_none _⟩
  exact absurd (((equivOptClustering_iff.mp hEq).2 0 2).mp (hstep_all R 0 2).1) (by decide)

private lemma stepSize_zero_res_bad (T R : ℕ) (samps : Fin (R + 1) → (i : Fin 4) → Fin 1 → ℝ) :
    ¬ EquivOptClustering
      (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
        (fun _ ↦ 1) (1 / 4) 0 1 2 T R 0 samps).1
      (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let n : Fin 4 → ℕ := fun _ ↦ 1
  intro hEq
  have hstep_all : ∀ k : ℕ, ∀ sk : Fin (k + 1) → (i : Fin 4) → Fin 1 → ℝ, ∀ i j : Fin 4,
      (srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 0 1 2 T k 0 sk).1 i =
      (srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 0 1 2 T k 0 sk).1 j ∧
      (srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 0 1 2 T k 0 sk).1 i ≠ none := by
    intro k
    induction k with
    | zero =>
      intro sk
      rw [srFcaResampled_zero]
      have hw0 : localTrainGD 𝒲 (scaledLqGrad 1) n (sk 0) 0 T 0 = fun _ ↦ 0 := by
        ext i l; rw [localTrainGD_def, stepSize_zero_proj]
      rw [hw0]; exact stepSize_zero_os
    | succ k ih =>
      intro sk
      rw [srFcaResampled_succ]; dsimp only
      have ih' := ih (fun r ↦ sk r.castSucc)
      have hw : localTrainGD 𝒲 (scaledLqGrad 1) n (sk (Fin.last (k + 1))) 0 T 0 = fun _ ↦ 0 := by
        ext i l; rw [localTrainGD_def, stepSize_zero_proj]
      rw [hw]
      obtain ⟨a₀, ha₀⟩ := Option.ne_none_iff_exists'.mp (ih' 0 0).2
      have hact_eq : activeClusters
          (srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 0 1 2 T k 0 (fun r ↦ sk r.castSucc)).1 =
          {a₀} := by
        ext c; simp only [mem_activeClusters_iff, Finset.mem_singleton]
        exact ⟨fun ⟨u, hu⟩ ↦ Option.some.inj (hu.symm.trans ((ih' u 0).1.trans ha₀)),
          fun h ↦ ⟨0, h ▸ ha₀⟩⟩
      obtain ⟨rep', hrep'⟩ := refineStep_of_activeClusters_singleton 𝒲 (scaledLqGrad 1) n
        (sk (Fin.last (k + 1))) (fun _ ↦ 0) (1 / 4) 0 1 (by norm_num : 2 ≤ 4) T 0 hact_eq
      intro i j
      rw [hrep' i, hrep' j]
      exact ⟨rfl, Option.some_ne_none _⟩
  exact absurd (((equivOptClustering_iff.mp hEq).2 0 2).mp (hstep_all R samps 0 2).1) (by decide)

private lemma stepSize_srFca_succ {d m : ℕ} [NeZero m] {𝒵 : Type*}
    (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (β η thresh : ℝ) (t T R : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    srFca 𝒲 gradF n samp β η thresh t T (R + 1) w₀ =
      refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
        β η thresh t T w₀ (srFca 𝒲 gradF n samp β η thresh t T R w₀).1 := by
  rw [srFca_def, srFca_def]
  exact Function.iterate_succ_apply' _ R _

private lemma stepSize_hcmin_val (c : Fin 2) :
    clusterMinimizer (scaledLqLoss 1)
        (fun i : Fin 4 ↦ if i.1 < 2 then Measure.dirac 1 else Measure.dirac (-1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
        (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) c =
      if c = 0 then ofCoord ![1] else ofCoord ![-1] := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let 𝒟 : Fin 4 → Measure ℝ := fun i ↦ if i.1 < 2 then Measure.dirac 1 else Measure.dirac (-1)
  let CStar : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  rw [clusterMinimizer_def]
  fin_cases c
  · have hc0 : clusterNodes CStar 0 = {0, 1} := by decide
    have hF : clusterPopLoss (scaledLqLoss 1) 𝒟 CStar 0 =
        fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - 1 * coord w 0 := by
      ext w
      rw [clusterPopLoss_def, subsetPopLoss_def, hc0]
      simp only [Finset.card_insert_of_notMem (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
        Finset.card_singleton, Finset.sum_insert
        (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))), Finset.sum_singleton,
        popLoss_scaledLqLoss]
      have h0 : ∫ z, clamp1 z ∂(𝒟 0) = 1 := by
        dsimp only [𝒟]; simp [integral_dirac, clamp1_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
      have h1 : ∫ z, clamp1 z ∂(𝒟 1) = 1 := by
        dsimp only [𝒟]; simp [integral_dirac, clamp1_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
      rw [h0, h1]; ring
    change argminOn (clusterPopLoss (scaledLqLoss 1) 𝒟 CStar 0) 𝒲 =
      if (0 : Fin 2) = 0 then ofCoord ![1] else ofCoord ![-1]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]; simp
  · have hc1 : clusterNodes CStar 1 = {2, 3} := by decide
    have hF : clusterPopLoss (scaledLqLoss 1) 𝒟 CStar 1 =
        fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - (-1) * coord w 0 := by
      ext w
      rw [clusterPopLoss_def, subsetPopLoss_def, hc1]
      simp only [Finset.card_insert_of_notMem (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.card_singleton, Finset.sum_insert
        (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton,
        popLoss_scaledLqLoss]
      have h2 : ∫ z, clamp1 z ∂(𝒟 2) = -1 := by
        dsimp only [𝒟]; simp [integral_dirac, clamp1_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)]
      have h3 : ∫ z, clamp1 z ∂(𝒟 3) = -1 := by
        dsimp only [𝒟]; simp [integral_dirac, clamp1_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)]
      rw [h2, h3]; ring
    change argminOn (clusterPopLoss (scaledLqLoss 1) 𝒟 CStar 1) 𝒲 =
      if (1 : Fin 2) = 0 then ofCoord ![1] else ofCoord ![-1]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]; simp

private lemma stepSize_one_good (samp : (i : Fin 4) → Fin 1 → ℝ)
    (hsamp : ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1) (T : ℕ) (hT : 1 ≤ T) :
    let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    let n : Fin 4 → ℕ := fun _ ↦ 1
    let CStar : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
    let wLoc := localTrainGD 𝒲 (scaledLqGrad 1) n samp 4 T (ofCoord ![0])
    (∀ i : Fin 4,
      wLoc i = if i.1 < 2 then (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
        else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2])) ∧
    EquivOptClustering (oneShotCluster 1 2 wLoc) CStar ∧
    ∀ (S : Finset (Fin 4)), S = {0, 1} ∨ S = {2, 3} →
      trimmedMeanGD 𝒲 (scaledLqGrad 1) n samp (1 / 4) 4 T (ofCoord ![0]) S =
        if S = {0, 1} then (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
        else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2]) := by
  classical
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let n : Fin 4 → ℕ := fun _ ↦ 1
  let CStar : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  have hcmin : minClusterSize CStar = 2 := minClusterSize_two_split (by omega) (by omega)
  have hev : ∀ i : Fin 4, empGrad (scaledLqGrad 1) n samp i =
      fun w ↦ w - ofCoord ![if i.1 < 2 then (1 : ℝ) else -1] := fun i ↦ by
    ext w k; fin_cases k
    rw [empGrad_scaledLqGrad 1 n samp (by simp [n]) w]
    have hc0 : (1 / ((n i : ℕ) : ℝ)) * ∑ j : Fin (n i), clamp1 (samp i j) =
        if i.1 < 2 then (1 : ℝ) else -1 := by
      simp only [n, Fin.sum_univ_one, hsamp i, Nat.cast_one, div_one, one_mul]
      split_ifs <;> exact clamp1_eq_self (by norm_num)
    rw [hc0]; simp
  have hwLoc : ∀ i : Fin 4,
      localTrainGD 𝒲 (scaledLqGrad 1) n samp 4 T (ofCoord ![0]) i =
        if i.1 < 2 then (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
        else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2]) := fun i ↦ by
    rw [localTrainGD_def, hev i]
    by_cases hi : i.1 < 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simpa using stepSize_projGDStep_osc 1 abs_one T hT
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      simpa [mul_neg_one] using stepSize_projGDStep_osc (-1) (by norm_num) T hT
  have hEq_os : EquivOptClustering
      (oneShotCluster 1 2 (localTrainGD 𝒲 (scaledLqGrad 1) n samp 4 T (ofCoord ![0]))) CStar := by
    let adj := thresholdAdj 1 (localTrainGD 𝒲 (scaledLqGrad 1) n samp 4 T (ofCoord ![0]))
    have hdist : ‖ofCoord ![(2 : ℝ)] - ofCoord ![(-2 : ℝ)]‖ = 4 := by
      have hsub : ofCoord ![(2 : ℝ)] - ofCoord ![(-2 : ℝ)] = ofCoord ![4] := by
        ext k; fin_cases k; simp; norm_num
      rw [hsub, norm_ofCoord_one]; norm_num
    have hQ : ∀ u v : Fin 4, u ≠ v → (CStar u = CStar v ↔ adj u v) := fun u v huv ↦ by
      simp only [adj, thresholdAdj_iff, hwLoc u, hwLoc v, CStar]
      by_cases hu : u.1 < 2 <;> by_cases hv : v.1 < 2 <;> by_cases hmod : T % 2 = 1 <;>
        simp [hu, hv, hmod, huv, hdist, norm_sub_rev]
    have hP := (@optCorrCluster_eq_of_zero_cost (Fin 4) (Fin 2) _ _ adj (Classical.decRel _)
      CStar hQ).1
    let P := @optCorrCluster (Fin 4) _ _ adj (Classical.decRel _)
    have hcard : ∀ i : Fin 4, 2 ≤ (clusterNodes P (P i)).card := fun i ↦ by
      have hc_eq : clusterNodes P (P i) = clusterNodes CStar (CStar i) := by
        ext j; simp only [mem_clusterNodes_iff]; exact hP j i
      have hle := minClusterSize_le CStar (CStar i)
      rw [hcmin] at hle
      exact hc_eq.symm ▸ hle
    rw [equivOptClustering_iff]
    constructor
    · intro i; rw [oneShotCluster_def]; dsimp only
      change (if 2 ≤ (clusterNodes P (P i)).card then some (P i) else none) ≠ none
      simp [hcard i]
    · intro i j; rw [oneShotCluster_def]; dsimp only
      change (if 2 ≤ (clusterNodes P (P i)).card then some (P i) else none) =
        (if 2 ≤ (clusterNodes P (P j)).card then some (P j) else none) ↔ CStar i = CStar j
      simp only [hcard i, hcard j, ↓reduceIte, Option.some.injEq]
      exact hP i j
  have htm : ∀ (S : Finset (Fin 4)), S = {0, 1} ∨ S = {2, 3} →
      trimmedMeanGD 𝒲 (scaledLqGrad 1) n samp (1 / 4) 4 T (ofCoord ![0]) S =
        if S = {0, 1} then (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
        else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2]) := fun S hc ↦ by
    have hfn : ∀ w, trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (scaledLqGrad 1) n samp i w) =
        w - ofCoord ![if S = {0, 1} then (1 : ℝ) else -1] := fun w ↦ by
      rw [trimmedMeanFinset_def]
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      rw [coord_trimmedMean, coord_sub, coord_ofCoord]
      have hconst : ∀ j : Fin S.card,
          coord (empGrad (scaledLqGrad 1) n samp ((S.equivFin.symm j).1) w) 0 =
            coord w 0 - (if S = {0, 1} then (1 : ℝ) else -1) := fun j ↦ by
        have hjmem : (S.equivFin.symm j).1 ∈ S := (S.equivFin.symm j).2
        rw [hev _, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
        rcases hc with rfl | rfl
        · have hlt : (({0, 1} : Finset (Fin 4)).equivFin.symm j).1.1 < 2 := by
            have hmem : (({0, 1} : Finset (Fin 4)).equivFin.symm j).1 ∈
                ({0, 1} : Finset (Fin 4)) := hjmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h <;> simp [h]
          simp [hlt]
        · have hge : ¬ (({2, 3} : Finset (Fin 4)).equivFin.symm j).1.1 < 2 := by
            have hmem : (({2, 3} : Finset (Fin 4)).equivFin.symm j).1 ∈
                ({2, 3} : Finset (Fin 4)) := hjmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h <;> simp [h]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      simp_rw [hconst]
      have hSc : S.card = 2 := by rcases hc with rfl | rfl <;> decide
      exact trimmedMean1D_const (by omega) (by norm_num) (by norm_num) _
    rw [trimmedMeanGD_def]
    have heq_fn :
        (fun w ↦ trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (scaledLqGrad 1) n samp i w)) =
        fun w ↦ w - ofCoord ![if S = {0, 1} then (1 : ℝ) else -1] := funext hfn
    rw [heq_fn]
    by_cases hS01 : S = {0, 1}
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS01 h, ite_eq_left_iff.mpr fun h ↦ absurd hS01 h]
      simpa using stepSize_projGDStep_osc 1 abs_one T hT
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS01, ite_eq_right_iff.mpr fun h ↦ absurd h hS01]
      simpa [mul_neg_one] using stepSize_projGDStep_osc (-1) (by norm_num) T hT
  exact ⟨hwLoc, hEq_os, htm⟩

private lemma stepSize_refine_osc (T : ℕ) (hT : 1 ≤ T) (samp : (i : Fin 4) → Fin 1 → ℝ)
    (hsamp : ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1)
    (𝒞 : Fin 4 → Option (Fin 4))
    (h𝒞 : EquivOptClustering 𝒞 (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1)) :
    EquivOptClustering
      (refineStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
        (fun _ ↦ 1) samp
        (localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp 4 T (ofCoord ![0]))
        (1 / 4) 4 1 2 T (ofCoord ![0]) 𝒞).1
      (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) ∧
      ∀ i : Fin 4, ∃ rep : Fin 4,
        (refineStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp
          (localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
            (fun _ ↦ 1) samp 4 T (ofCoord ![0]))
          (1 / 4) 4 1 2 T (ofCoord ![0]) 𝒞).1 i = some rep ∧
        1 ≤ ‖(refineStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp
          (localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
            (fun _ ↦ 1) samp 4 T (ofCoord ![0]))
          (1 / 4) 4 1 2 T (ofCoord ![0]) 𝒞).2 rep -
          (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])‖ := by
  classical
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let n : Fin 4 → ℕ := fun _ ↦ 1
  let CStar : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  have hcmin : minClusterSize CStar = 2 := minClusterSize_two_split (by omega) (by omega)
  obtain ⟨hwLoc, _, htm⟩ := stepSize_one_good samp hsamp T hT
  let wLoc := localTrainGD 𝒲 (scaledLqGrad 1) n samp 4 T (ofCoord ![0])
  let ω : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun c ↦ trimmedMeanGD 𝒲 (scaledLqGrad 1) n samp (1 / 4) 4 T (ofCoord ![0])
      (clusterNodes 𝒞 (some c))
  have h𝒞some : ∀ i : Fin 4, ∃ a : Fin 4, 𝒞 i = some a := fun i ↦
    Option.ne_none_iff_exists'.mp ((equivOptClustering_iff.mp h𝒞).1 i)
  obtain ⟨a₀, ha₀⟩ := h𝒞some 0
  obtain ⟨a₂, ha₂⟩ := h𝒞some 2
  have ha₀_ne_a₂ : a₀ ≠ a₂ := fun heq ↦
    absurd (((equivOptClustering_iff.mp h𝒞).2 0 2).mp (ha₀.trans (heq ▸ ha₂.symm))) (by decide)
  have hc0_eq : clusterNodes 𝒞 (some a₀) = {0, 1} := by
    ext j; simp only [mem_clusterNodes_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [← ha₀, (equivOptClustering_iff.mp h𝒞).2 j 0]; fin_cases j <;> simp
  have hc2_eq : clusterNodes 𝒞 (some a₂) = {2, 3} := by
    ext j; simp only [mem_clusterNodes_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [← ha₂, (equivOptClustering_iff.mp h𝒞).2 j 2]; fin_cases j <;> simp
  have hω_a₀ : ω a₀ = if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2] := by
    dsimp only [ω]; rw [hc0_eq, htm {0, 1} (Or.inl rfl)]; simp
  have hω_a₂ : ω a₂ = if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2] := by
    dsimp only [ω]; rw [hc2_eq, htm {2, 3} (Or.inr rfl)]
    simp [show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide]
  have hact_eq : activeClusters 𝒞 = {a₀, a₂} := by
    ext c; simp only [mem_activeClusters_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      have hc10 : 𝒞 1 = 𝒞 0 := ((equivOptClustering_iff.mp h𝒞).2 1 0).mpr (by decide)
      have hc32 : 𝒞 3 = 𝒞 2 := ((equivOptClustering_iff.mp h𝒞).2 3 2).mpr (by decide)
      fin_cases i
      · exact Or.inl (Option.some.inj (hi.symm.trans ha₀))
      · exact Or.inl (Option.some.inj (hi.symm.trans (hc10.trans ha₀)))
      · exact Or.inr (Option.some.inj (hi.symm.trans ha₂))
      · exact Or.inr (Option.some.inj (hi.symm.trans (hc32.trans ha₂)))
    · rintro (rfl | rfl); exacts [⟨0, ha₀⟩, ⟨2, ha₂⟩]
  have hact_ne : (activeClusters 𝒞).Nonempty := ⟨a₀, by rw [hact_eq]; simp⟩
  have hdist4 : ‖ofCoord ![(2 : ℝ)] - ofCoord ![(-2 : ℝ)]‖ = 4 := by
    have hsub : ofCoord ![(2 : ℝ)] - ofCoord ![(-2 : ℝ)] = ofCoord ![4] := by
      ext k; fin_cases k; simp; norm_num
    rw [hsub, norm_ofCoord_one]; norm_num
  have hnear_low :
      ∀ i : Fin 4, i.1 < 2 → nearestCluster (activeClusters 𝒞) ω (wLoc i) = a₀ := fun i hi ↦ by
    refine nearestCluster_eq_of_strict_min ω (wLoc i) (by rw [hact_eq]; simp) fun c hc hne ↦ ?_
    rw [hact_eq] at hc; rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hc', hω_a₀, hω_a₂]
      have hwi : wLoc i = if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2] := by
        dsimp only [wLoc]; rw [hwLoc i]; simp [hi]
      rw [hwi]
      split_ifs <;> simp [hdist4, norm_sub_rev]
  have hnear_hi : ∀ i : Fin 4, ¬ i.1 < 2 →
      nearestCluster (activeClusters 𝒞) ω (wLoc i) = a₂ := fun i hi ↦ by
    refine nearestCluster_eq_of_strict_min ω (wLoc i) (by rw [hact_eq]; simp) fun c hc hne ↦ ?_
    rw [hact_eq] at hc; rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [hω_a₀, hω_a₂]
      have hwi : wLoc i = if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2] := by
        dsimp only [wLoc]; rw [hwLoc i]; simp [hi]
      rw [hwi]
      split_ifs <;> simp [hdist4, norm_sub_rev]
    · exact absurd (Finset.mem_singleton.mp hc') hne
  let 𝒞' := recluster (activeClusters 𝒞) ω wLoc
  have h𝒞'i : ∀ i : Fin 4, 𝒞' i = some (if i.1 < 2 then a₀ else a₂) := fun i ↦ by
    dsimp only [𝒞']; rw [recluster_of_nonempty hact_ne]
    by_cases hi : i.1 < 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hnear_low i hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hnear_hi i hi]
  have h𝒞' : ∀ i : Fin 4, ∃ a : Fin 4, 𝒞' i = some a ∧
      (if a = a₀ then (0 : Fin 2) else 1) = CStar i := fun i ↦ by
    by_cases hi : i.1 < 2
    · exact ⟨a₀, by simpa [hi] using h𝒞'i i, by dsimp only [CStar]; simp [hi]⟩
    · exact ⟨a₂, by simpa [hi] using h𝒞'i i, by dsimp only [CStar]; simp [hi, ha₀_ne_a₂.symm]⟩
  have hω' : ∀ a ∈ activeClusters 𝒞',
      ‖ω a - (if (if a = a₀ then (0 : Fin 2) else 1) = 0 then
        (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
        else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2]))‖ ≤ 0 := fun a ha ↦ by
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    rw [h𝒞'i i, Option.some.injEq] at hi; subst hi
    by_cases hi2 : i.1 < 2 <;> simp [hi2, ha₀_ne_a₂.symm, hω_a₀, hω_a₂]
  let wStar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    if i.1 < 2 then (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
    else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2])
  let ωStar2 : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun c ↦
    if c = 0 then (if T % 2 = 1 then ofCoord ![2] else ofCoord ![-2])
    else (if T % 2 = 1 then ofCoord ![-2] else ofCoord ![2])
  have hclust2 : IsClusteringStructure wStar2 CStar 0 4 := by
    refine ⟨le_rfl, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [wStar2]; dsimp only [CStar] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;> simp [hi, hj] at hij ⊢
    · dsimp only [wStar2]; dsimp only [CStar] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;> simp [hi, hj] at hij ⊢ <;>
        split_ifs <;> simp [hdist4, norm_sub_rev]
  have hωStar2 : ∀ i : Fin 4, ‖ωStar2 (CStar i) - wStar2 i‖ ≤ 0 := fun i ↦ by
    dsimp only [ωStar2, wStar2, CStar]; by_cases hi : i.1 < 2 <;> simp [hi]
  have ht2 : ∀ c : Fin 2, (clusterNodes CStar c).Nonempty → 2 ≤ (clusterNodes CStar c).card :=
    fun c _ ↦ by have hle := minClusterSize_le CStar c; rw [hcmin] at hle; exact hle
  have hres := mergeClusters_recovers_of_recluster hclust2 le_rfl h𝒞' hωStar2 hω' ht2
    (by norm_num : (0 : ℝ) + 0 < min (1 - 0) (4 - 1) / 2)
  have href_eq :
      refineStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
        (fun _ ↦ 1) samp
        (localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp 4 T (ofCoord ![0]))
        (1 / 4) 4 1 2 T (ofCoord ![0]) 𝒞 = mergeClusters 𝒞' ω 1 2 := by rw [refineStep_def]
  have hCStar_eq : (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) = CStar := rfl
  rw [href_eq, hCStar_eq]
  refine ⟨hres.1, fun i ↦ ?_⟩
  rcases hres.2 i with ⟨rep, hrep, hdist⟩
  refine ⟨rep, hrep, ?_⟩
  have hdist_eq :
      1 ≤ ‖ωStar2 (CStar i) - (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])‖ := by
    have h1 : ∀ a b : ℝ, |a - b| = 1 ∨ |a - b| = 3 → 1 ≤ ‖ofCoord ![a] - ofCoord ![b]‖ := by
      intro a b hab
      have : ofCoord ![a] - ofCoord ![b] = ofCoord ![a - b] := by ext k; fin_cases k; simp
      rw [this, norm_ofCoord_one]; rcases hab with h | h <;> linarith
    dsimp only [ωStar2, CStar]
    by_cases hi : i.1 < 2 <;> by_cases hmod : T % 2 = 1 <;>
      simp only [hi, hmod, ↓reduceIte, Fin.isValue, one_ne_zero]
    · exact h1 2 1 (Or.inl (by norm_num))
    · exact h1 (-2) 1 (Or.inr (by norm_num))
    · exact h1 (-2) (-1) (Or.inl (by norm_num))
    · exact h1 2 (-1) (Or.inr (by norm_num))
  have hzero : ‖ωStar2 (CStar i) - (mergeClusters 𝒞' ω 1 2).2 rep‖ = 0 := by
    rw [norm_sub_rev]
    exact le_antisymm hdist (norm_nonneg _)
  have htri := norm_sub_le_norm_sub_add_norm_sub (ωStar2 (CStar i))
    ((mergeClusters 𝒞' ω 1 2).2 rep) (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])
  rw [hzero, zero_add] at htri
  exact hdist_eq.trans htri

private lemma stepSize_good_sr (T : ℕ) (hT : 1 ≤ T) (samp : (i : Fin 4) → Fin 1 → ℝ)
    (hsamp : ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1) (k : ℕ) (hk : 1 ≤ k) :
    EquivOptClustering
      (srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
        (fun _ ↦ 1) samp (1 / 4) 4 1 2 T k (ofCoord ![0])).1
      (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) ∧
      ∀ i : Fin 4, ∃ rep : Fin 4,
        (srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp (1 / 4) 4 1 2 T k (ofCoord ![0])).1 i = some rep ∧
        1 ≤ ‖(srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp (1 / 4) 4 1 2 T k (ofCoord ![0])).2 rep -
          (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])‖ := by
  obtain ⟨_, hEq_os, _⟩ := stepSize_one_good samp hsamp T hT
  have hall : ∀ m' : ℕ,
      EquivOptClustering
        (srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp (1 / 4) 4 1 2 T m' (ofCoord ![0])).1
        (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) ∧
      (1 ≤ m' → ∀ i : Fin 4, ∃ rep : Fin 4,
        (srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp (1 / 4) 4 1 2 T m' (ofCoord ![0])).1 i = some rep ∧
        1 ≤ ‖(srFca (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) samp (1 / 4) 4 1 2 T m' (ofCoord ![0])).2 rep -
          (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])‖) := by
    intro m'
    induction m' with
    | zero => exact ⟨hEq_os, fun h0 ↦ absurd h0 (by omega)⟩
    | succ m' ih =>
      rw [stepSize_srFca_succ]
      have hstep := stepSize_refine_osc T hT samp hsamp _ ih.1
      exact ⟨hstep.1, fun _ ↦ hstep.2⟩
  exact ⟨(hall k).1, (hall k).2 hk⟩

private lemma stepSize_good_res (T : ℕ) (hT : 1 ≤ T) (k : ℕ) (hk : 1 ≤ k)
    (sk : Fin (k + 1) → (i : Fin 4) → Fin 1 → ℝ)
    (hsk : ∀ r : Fin (k + 1), ∀ i : Fin 4, sk r i 0 = if i.1 < 2 then (1 : ℝ) else -1) :
    EquivOptClustering
      (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
        (fun _ ↦ 1) (1 / 4) 4 1 2 T k (ofCoord ![0]) sk).1
      (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) ∧
      ∀ i : Fin 4, ∃ rep : Fin 4,
        (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) (1 / 4) 4 1 2 T k (ofCoord ![0]) sk).1 i = some rep ∧
        1 ≤ ‖(srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) (1 / 4) 4 1 2 T k (ofCoord ![0]) sk).2 rep -
          (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])‖ := by
  have hall : ∀ m' : ℕ, ∀ (sm : Fin (m' + 1) → (i : Fin 4) → Fin 1 → ℝ),
      (∀ r : Fin (m' + 1), ∀ i : Fin 4, sm r i 0 = if i.1 < 2 then (1 : ℝ) else -1) →
      EquivOptClustering
        (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) (1 / 4) 4 1 2 T m' (ofCoord ![0]) sm).1
        (fun i : Fin 4 ↦ if i.1 < 2 then (0 : Fin 2) else 1) ∧
      (1 ≤ m' → ∀ i : Fin 4, ∃ rep : Fin 4,
        (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) (1 / 4) 4 1 2 T m' (ofCoord ![0]) sm).1 i = some rep ∧
        1 ≤ ‖(srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad 1)
          (fun _ ↦ 1) (1 / 4) 4 1 2 T m' (ofCoord ![0]) sm).2 rep -
          (if i.1 < 2 then ofCoord ![1] else ofCoord ![-1])‖) := by
    intro m'
    induction m' with
    | zero =>
      intro sm hsm
      rw [srFcaResampled_zero]
      exact ⟨(stepSize_one_good (sm 0) (hsm 0) T hT).2.1, fun h0 ↦ absurd h0 (by omega)⟩
    | succ m' ih =>
      intro sm hsm
      rw [srFcaResampled_succ]
      dsimp only
      have ih' := ih (fun r ↦ sm r.castSucc) fun r i ↦ hsm r.castSucc i
      have hstep := stepSize_refine_osc T hT (sm (Fin.last (m' + 1)))
        (hsm (Fin.last (m' + 1))) _ ih'.1
      exact ⟨hstep.1, fun _ ↦ hstep.2⟩
  exact ⟨(hall k sk hsk).1, (hall k sk hsk).2 hk⟩

/-- Counterexample showing `0 < η` and `η ≤ 1 / L` in `thm:convergence`:
(a) at `η = 0` (`0 ≤ η ≤ 1 / L`), both `srFca` and `srFcaResampled` remain frozen at `w₀ = 0`
for all `T ≥ 1` and `R`, collapsing clusters (`¬ EquivOptClustering`) and leaving iterate error `1`
with probability `1`;
(b) at `η = 4` (`0 < η`, violating `η ≤ 1 / L`), on `𝒲 = closedBall 0 2` with `μ = L = 1`
(`D = 4`), `𝒟_0 = 𝒟_1 = δ_1` (`w* = 1`), `𝒟_2 = 𝒟_3 = δ_{-1}` (`w* = -1`), and `w₀ = 0`,
projected GD oscillates between `{2, -2}` and `{-2, 2}` for all `T ≥ 1` and `R ≥ 1`, preserving
`EquivOptClustering` yet leaving iterate error `‖res.2 rep - clusterMinimizer‖ ≥ 1` against
`(1 - μ / L)^(T/2) * D + 2 B = 0` with probability `1`. -/
theorem erratum_thm_convergence_step_size_counterexample :
    (∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh β η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < β ∧ β < 1 / 2 ∧
      0 < t ∧ t ≤ minClusterSize CStar ∧
      0 ≤ η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      ∀ (T R : ℕ), 1 ≤ T → 1 ≤ R →
        (1 - μ / L) ^ ((T : ℝ) / 2) * D + 2 * Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) = 0 ∧
        (globalMeasure 𝒟 n).real {samp |
          let res := srFca 𝒲 gradF n samp β η thresh t T R w₀
          EquivOptClustering res.1 CStar ∧
            ∃ i rep, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤ 0} = 0 ∧
        (resampledMeasure 𝒟 n R).real {samps |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps
          EquivOptClustering res.1 CStar ∧
            ∃ i rep, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤ 0} = 0) ∧
    (∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh β η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < β ∧ β < 1 / 2 ∧
      0 < t ∧ t ≤ minClusterSize CStar ∧
      0 < η ∧ w₀ ∈ 𝒲 ∧
      ∀ (T R : ℕ), 1 ≤ T → 1 ≤ R →
        (1 - μ / L) ^ ((T : ℝ) / 2) * D + 2 * Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) = 0 ∧
        (globalMeasure 𝒟 n).real {samp |
          let res := srFca 𝒲 gradF n samp β η thresh t T R w₀
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ < 1} = 0 ∧
        (resampledMeasure 𝒟 n R).real {samps |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ < 1} = 0) := by
  classical
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 2 + 1
  let 𝒟 : Fin 4 → Measure ℝ := fun i ↦ if i.1 < 2 then Measure.dirac 1 else Measure.dirac (-1)
  have h𝒟_prob : ∀ i : Fin 4, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]; split_ifs <;> infer_instance
  let n : Fin 4 → ℕ := fun _ ↦ 1
  let CStar : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (scaledLqLoss 1) (scaledLqGrad 1) :=
    isRegularSampleLoss_scaledLqLoss (M := 1) zero_le_one
  have h𝒲 : IsBoundedClosedConvex 𝒲 4 := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      isBoundedClosedConvex_closedBall (d := 1) (D₀ := 2) (by norm_num)
  have hn_pos : 0 < minSampleSize n := by rw [minSampleSize_const]; norm_num
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by
    rw [euclidLipNorm_one_const (by norm_num)]; norm_num
  have hnode : ∀ i : Fin 4, nodeMinimizer (scaledLqLoss 1) 𝒟 𝒲 i =
      if i.1 < 2 then ofCoord ![1] else ofCoord ![-1] := fun i ↦ by
    by_cases hi : i.1 < 2
    · have h𝒟i : 𝒟 i = Measure.dirac 1 := by
        dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      exact (nodeMinimizer_scaledLqLoss_dirac 𝒟 1 1 h𝒟i (by norm_num) (by norm_num)).trans
        (by simp)
    · have h𝒟i : 𝒟 i = Measure.dirac (-1) := by
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact (nodeMinimizer_scaledLqLoss_dirac 𝒟 1 (-1) h𝒟i (by norm_num) (by norm_num)).trans
        (by simp)
  have hclust : IsClusteringStructure (nodeMinimizer (scaledLqLoss 1) 𝒟 𝒲) CStar 0 2 := by
    refine ⟨le_rfl, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      dsimp only [CStar] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · simp only [hi, hj, ↓reduceIte, sub_self, norm_zero, le_refl]
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte, sub_self, norm_zero, le_refl]
    · rw [hnode i, hnode j]
      dsimp only [CStar] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte]
        have : ofCoord ![(1 : ℝ)] - ofCoord ![(-1 : ℝ)] = ofCoord ![2] := by
          ext k; fin_cases k; simp; norm_num
        rw [this, norm_ofCoord_one]; norm_num
      · simp only [hi, hj, ↓reduceIte]
        have : ofCoord ![(-1 : ℝ)] - ofCoord ![(1 : ℝ)] = ofCoord ![-2] := by
          ext k; fin_cases k; simp; norm_num
        rw [this, norm_ofCoord_one]; norm_num
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
  have hcmin : minClusterSize CStar = 2 := minClusterSize_two_split (by omega) (by omega)
  have hpow0 : ∀ (T : ℕ), 1 ≤ T →
      (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * 4 +
        2 * Real.sqrt (2 * euclidLipNorm Lcoord * 0 / 1) = 0 := fun T hT ↦ by
    have hTne : (T : ℝ) / 2 ≠ 0 := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    rw [div_self one_ne_zero, sub_self, Real.zero_rpow hTne, zero_mul, mul_zero, zero_div,
      Real.sqrt_zero, mul_zero, add_zero]
  have hGood_null :
      (globalMeasure 𝒟 n)
        {samp : (i : Fin 4) → Fin 1 → ℝ |
          ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1}ᶜ = 0 := by
    have hdirac : ∀ i : Fin 4, 𝒟 i = Measure.dirac (if i.1 < 2 then (1 : ℝ) else -1) := fun i ↦ by
      dsimp only [𝒟]; split_ifs <;> rfl
    have h1 : ∀ i : Fin 4, globalMeasure 𝒟 n
        {samp : (i' : Fin 4) → Fin 1 → ℝ |
          samp i 0 = if i.1 < 2 then (1 : ℝ) else -1}ᶜ = 0 := fun i ↦
      measure_mono_null (s := {samp : (i' : Fin 4) → Fin 1 → ℝ |
          samp i 0 = if i.1 < 2 then (1 : ℝ) else -1}ᶜ)
        (t := {samp : (i' : Fin 4) → Fin (n i') → ℝ |
          ¬ ∀ j : Fin (n i), samp i j = if i.1 < 2 then (1 : ℝ) else -1})
        (fun samp hs h0 ↦ hs (h0 0))
        (ae_iff.mp (globalMeasure_dirac_ae 𝒟 n i (hdirac i)))
    have hsub : {samp : (i : Fin 4) → Fin 1 → ℝ |
        ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1}ᶜ ⊆
        ⋃ i : Fin 4, {samp : (i' : Fin 4) → Fin 1 → ℝ |
          samp i 0 = if i.1 < 2 then (1 : ℝ) else -1}ᶜ := fun samp hs ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion] at hs ⊢
      exact hs
    exact measure_mono_null hsub (measure_iUnion_null h1)
  refine ⟨⟨1, 4, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 4, 0, 2, 1, 1 / 4, 0,
      Lcoord, scaledLqLoss 1, scaledLqGrad 1, 𝒟, h𝒟_prob, n, CStar, 2, 0,
      by decide, hreg, h𝒲, hn_pos, hLhat_pos, hclust, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hcmin.le, le_rfl, by norm_num,
      Metric.mem_closedBall_self (by norm_num), fun T R hT hR ↦ ?_⟩,
    ⟨1, 4, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 4, 0, 2, 1, 1 / 4, 4,
      Lcoord, scaledLqLoss 1, scaledLqGrad 1, 𝒟, h𝒟_prob, n, CStar, 2, ofCoord ![0],
      by decide, hreg, h𝒲, hn_pos, hLhat_pos, hclust, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hcmin.le, by norm_num, ?_, fun T R hT hR ↦ ?_⟩⟩
  · refine ⟨hpow0 T hT, ?_, ?_⟩
    · have hemp : {samp : (i : Fin 4) → Fin 1 → ℝ |
          let res := srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 0 1 2 T R 0
          EquivOptClustering res.1 CStar ∧
            ∃ i rep, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer (scaledLqLoss 1) 𝒟 𝒲 CStar (CStar i)‖ ≤ 0} = ∅ := by
        ext samp
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hEq, _⟩; exact stepSize_zero_bad samp T R hEq
      rw [hemp, measureReal_empty]
    · have hemp : {samps : Fin (R + 1) → (i : Fin 4) → Fin 1 → ℝ |
          let res := srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 0 1 2 T R 0 samps
          EquivOptClustering res.1 CStar ∧
            ∃ i rep, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer (scaledLqLoss 1) 𝒟 𝒲 CStar (CStar i)‖ ≤ 0} = ∅ := by
        ext samps
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hEq, _⟩; exact stepSize_zero_res_bad T R samps hEq
      rw [hemp, measureReal_empty]
  · rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]; norm_num
  · refine ⟨hpow0 T hT, ?_, ?_⟩
    · have hsub : {samp : (i : Fin 4) → Fin 1 → ℝ |
          let res := srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 4 1 2 T R (ofCoord ![0])
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin 4, ∃ rep : Fin 4, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer (scaledLqLoss 1) 𝒟 𝒲 CStar (CStar i)‖ < 1} ⊆
          {samp : (i : Fin 4) → Fin 1 → ℝ |
            ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1}ᶜ := by
        intro samp ⟨_, hlt⟩ hs
        obtain ⟨rep, hrep, hge⟩ := (stepSize_good_sr T hT samp hs R hR).2 0
        rcases hlt 0 with ⟨rep', hrep', hlt0⟩
        rw [hrep] at hrep'; cases Option.some.inj hrep'
        rw [stepSize_hcmin_val] at hlt0
        simp only [CStar, Fin.val_zero, Nat.zero_lt_two, ↓reduceIte] at hge hlt0
        linarith
      have hzero : (globalMeasure 𝒟 n) {samp : (i : Fin 4) → Fin 1 → ℝ |
          let res := srFca 𝒲 (scaledLqGrad 1) n samp (1 / 4) 4 1 2 T R (ofCoord ![0])
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin 4, ∃ rep : Fin 4, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer (scaledLqLoss 1) 𝒟 𝒲 CStar (CStar i)‖ < 1} = 0 :=
        measure_mono_null hsub hGood_null
      rw [Measure.real, hzero, ENNReal.toReal_zero]
    · let G_all : Set (Fin (R + 1) → (i : Fin 4) → Fin 1 → ℝ) :=
        {samps | ∀ r : Fin (R + 1), ∀ i : Fin 4, samps r i 0 = if i.1 < 2 then (1 : ℝ) else -1}
      have hG_null : (resampledMeasure 𝒟 n R) G_allᶜ = 0 := by
        have hr_meas : ∀ _ : Fin (R + 1), MeasurableSet
            {samp : (i : Fin 4) → Fin 1 → ℝ |
              ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1} := fun _ ↦ by
          have heq : {samp : (i : Fin 4) → Fin 1 → ℝ |
              ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1} =
              ⋂ i : Fin 4, (fun samp : (i' : Fin 4) → Fin 1 → ℝ ↦ samp i 0) ⁻¹'
                {if i.1 < 2 then (1 : ℝ) else -1} := by ext samp; simp
          rw [heq]
          exact MeasurableSet.iInter fun i ↦
            ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply i))
              (measurableSet_singleton _)
        have hcomp_null : ∀ r : Fin (R + 1), (resampledMeasure 𝒟 n R)
            (Function.eval r ⁻¹' {samp : (i : Fin 4) → Fin 1 → ℝ |
              ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1})ᶜ = 0 := fun r ↦ by
          rw [resampledMeasure_def]
          exact measure_pi_eval_compl_null (fun _ : Fin (R + 1) ↦ globalMeasure 𝒟 n) r
            (hr_meas r) hGood_null
        have hsub_all : G_allᶜ ⊆ ⋃ r : Fin (R + 1),
            (Function.eval r ⁻¹' {samp : (i : Fin 4) → Fin 1 → ℝ |
              ∀ i : Fin 4, samp i 0 = if i.1 < 2 then (1 : ℝ) else -1})ᶜ := fun samps hs ↦ by
          simp only [G_all, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
            Set.mem_iUnion, Set.mem_preimage] at hs ⊢
          exact hs
        exact measure_mono_null hsub_all (measure_iUnion_null hcomp_null)
      have hsub : {samps : Fin (R + 1) → (i : Fin 4) → Fin 1 → ℝ |
          let res := srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 4 1 2 T R (ofCoord ![0]) samps
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin 4, ∃ rep : Fin 4, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer (scaledLqLoss 1) 𝒟 𝒲 CStar (CStar i)‖ < 1} ⊆
          G_allᶜ := by
        intro samps ⟨_, hlt⟩ hs
        obtain ⟨rep, hrep, hge⟩ := (stepSize_good_res T hT R hR samps hs).2 0
        rcases hlt 0 with ⟨rep', hrep', hlt0⟩
        rw [hrep] at hrep'; cases Option.some.inj hrep'
        rw [stepSize_hcmin_val] at hlt0
        simp only [CStar, Fin.val_zero, Nat.zero_lt_two, ↓reduceIte] at hge hlt0
        linarith
      have hzero : (resampledMeasure 𝒟 n R) {samps : Fin (R + 1) → (i : Fin 4) → Fin 1 → ℝ |
          let res := srFcaResampled 𝒲 (scaledLqGrad 1) n (1 / 4) 4 1 2 T R (ofCoord ![0]) samps
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin 4, ∃ rep : Fin 4, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer (scaledLqLoss 1) 𝒟 𝒲 CStar (CStar i)‖ < 1} = 0 :=
        measure_mono_null hsub hG_null
      rw [Measure.real, hzero, ENNReal.toReal_zero]
end StepSizeCounterexample
end Papers.arxiv_2210_11538
end
