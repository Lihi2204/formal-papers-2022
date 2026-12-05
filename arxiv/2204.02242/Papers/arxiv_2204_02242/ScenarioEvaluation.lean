module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v1),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SampleAverage
public import PaperLib.Statistics.GoodnessOfFit.EnergyScore
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Papers.arxiv_2204_02242.PCACondFlowArchitecture

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scenario Evaluation and Stability / Bias Scaling (`arXiv:2204.02242v1`)

Formalization of Sections 4 and 5.2 (with Table 6 sample-size monotonicity from Section 5.3) of
Eike Cramer, Leonard Paeleke, Alexander Mitsos, and Manuel Dahmen, *Normalizing Flow-based
Day-Ahead Wind Power Scenario Generation for Profitable and Reliable Delivery Commitments by Wind
Farm Operators* (`arXiv:2204.02242v1`), in `namespace Papers.arxiv_2204_02242` using only
standard Lean axioms:

1. **Multivariate Energy Score (`Papers.arxiv_2204_02242.windEnergyScore`,
   `Papers.arxiv_2204_02242.meanDailyEnergyScore`)**:
   built directly on `Statistics.ensembleEnergyScore` and `Statistics.meanEnsembleEnergyScore` over
   canonical `EuclideanSpace ℝ (Fin D)` (`D = 96` in the paper's 15-minute day-ahead case study,
   general `D : ℕ` in all theorems), establishing the exact `ms.tex` lines 317–319 formula,
   nonnegativity, zero characterization, diversity-improvement bound, PCA/orthogonal isometry
   invariance, strict properness on empirical day-ahead distributions, and concrete witnesses for
   Wasserstein-GAN mode collapse and Gaussian-copula outlier inflation.
2. **Kaut–Wallace (2003) Stability and SAA Optimism-Bias Scaling
   (`Papers.arxiv_2204_02242.sampleMean`, `Papers.arxiv_2204_02242.sampleVar`,
   `Papers.arxiv_2204_02242.sampleStd`, `Papers.arxiv_2204_02242.sampleSpread`,
   `Papers.arxiv_2204_02242.saaMaxObj`, `Papers.arxiv_2204_02242.saaMaxOpt`)**:
   population sample mean/variance/standard deviation and max-min spread across independent
   scenario-set instances (Table 4), exact equivalence `2 ≤ Spread / StD ≤ √(2 M)` via the
   Popoviciu variance bound and two-point lower bound, Mak–Morton–Wood upward optimism bias of
   finite-scenario maximization, leave-one-out sample-size monotonicity explaining Table 6, and
   `O(1 / N_S)` variance decay via `ProbabilityTheory.variance_saaIndexedObjective_eq`.

## Main declarations

* Multivariate Energy Score: `windEnergyScore`, `meanDailyEnergyScore`,
  `windEnergyScore_eq_paper_formula`, `meanDailyEnergyScore_eq_avg`, `windEnergyScore_nonneg`,
  `windEnergyScore_eq_zero_iff`, `windEnergyScore_le_meanError`, `windEnergyScore_eq_meanError_iff`,
  `windEnergyScore_isometry_invariant`, `windEnergyScore_pcaDecode_invariant`,
  `mean_windEnergyScore_strict_proper`, `exists_modeCollapse_worse_energyScore`, and
  `exists_outlier_inflates_energyScore`.
* Kaut–Wallace stability and SAA optimism-bias scaling: `sampleMean`, `sampleVar`, `sampleStd`,
  `sampleSpread`, `sampleVar_le_sq_spread_div_four`, `sampleStd_le_half_spread`,
  `sampleSpread_le_sqrt_two_mul_sqrt_card_mul_sampleStd`, `two_mul_sampleStd_le_sampleSpread`,
  `saaMaxObj`, `saaMaxOpt`, `le_integral_saaMaxOpt`, `integral_saaMaxOpt_antitone_card`,
  `integral_saaMaxOpt_antitone_card_iid`, and `variance_saaMaxObj_eq`.

## Source correspondence

From `ms.tex`:

* Section 4 (, lines 314–345, Eq. `ES` lines 317–319):
  `windEnergyScore`, `meanDailyEnergyScore`, `windEnergyScore_eq_paper_formula`,
  `meanDailyEnergyScore_eq_avg`, `windEnergyScore_nonneg`, `windEnergyScore_eq_zero_iff`,
  `windEnergyScore_le_meanError`, `windEnergyScore_eq_meanError_iff`,
  `windEnergyScore_isometry_invariant`, `windEnergyScore_pcaDecode_invariant`,
  `mean_windEnergyScore_strict_proper`, `exists_modeCollapse_worse_energyScore`,
  `exists_outlier_inflates_energyScore`.
* Section 5.2 (, lines 472–528):
  `sampleMean`, `sampleVar`, `sampleStd`, `sampleSpread`, `sampleVar_nonneg`,
  `sampleStd_nonneg`, `sampleSpread_nonneg`, `sampleStd_eq_zero_iff_const`,
  `sampleSpread_eq_zero_iff_const`, `sampleVar_le_sq_spread_div_four`,
  `sampleStd_le_half_spread`, `sampleSpread_le_sqrt_two_mul_sqrt_card_mul_sampleStd`,
  `two_mul_sampleStd_le_sampleSpread`, `sampleStd_add_const`, `sampleSpread_add_const`,
  `sampleStd_const_mul`, `sampleSpread_const_mul`, `variance_saaMaxObj_eq`.
* Sections 5.2 & 5.3 (, lines 577–607):
  `saaMaxObj`, `saaMaxOpt`, `le_integral_saaMaxOpt`,
  `integral_saaMaxOpt_antitone_card`, `integral_saaMaxOpt_antitone_card_iid`.
-/

public section

namespace Papers.arxiv_2204_02242

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

/-! ### 1. Multivariate Energy Score for Wind Capacity Factor Scenarios (Section 4) -/

section EnergyScore

/-- Multivariate Energy Score of an ensemble of `nS` wind capacity factor scenarios in
`EuclideanSpace ℝ (Fin D)` against a realized day-ahead trajectory (`ms.tex` lines 317–319). -/
noncomputable def windEnergyScore {nS D : ℕ}
    (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Statistics.ensembleEnergyScore Finset.univ scenarios realization

/-- Mean daily Energy Score over `nDays` evaluation days (`ms.tex` lines 325–338). -/
noncomputable def meanDailyEnergyScore {nDays nS D : ℕ}
    (scenarios : Fin nDays → Fin nS → EuclideanSpace ℝ (Fin D))
    (realizations : Fin nDays → EuclideanSpace ℝ (Fin D)) : ℝ :=
  Statistics.meanEnsembleEnergyScore Finset.univ Finset.univ (fun s d ↦ scenarios d s) realizations

theorem windEnergyScore_def {nS D : ℕ} (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    windEnergyScore scenarios realization =
      Statistics.ensembleEnergyScore Finset.univ scenarios realization := by
  unfold windEnergyScore; rfl

theorem meanDailyEnergyScore_def {nDays nS D : ℕ}
    (scenarios : Fin nDays → Fin nS → EuclideanSpace ℝ (Fin D))
    (realizations : Fin nDays → EuclideanSpace ℝ (Fin D)) :
    meanDailyEnergyScore scenarios realizations =
      Statistics.meanEnsembleEnergyScore Finset.univ Finset.univ
        (fun s d ↦ scenarios d s) realizations := by
  unfold meanDailyEnergyScore; rfl

/-- Definitional formula matching `ms.tex` lines 317–319 verbatim:
`(1 / N_S) * ∑ s, ‖x - x̂_s‖ - (1 / (2 * N_S^2)) * ∑ s, ∑ s', ‖x̂_s - x̂_s'‖`. -/
theorem windEnergyScore_eq_paper_formula {nS D : ℕ}
    (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    windEnergyScore scenarios realization =
      (1 / (nS : ℝ)) * ∑ s : Fin nS, ‖realization - scenarios s‖ -
        (1 / (2 * (nS : ℝ) ^ 2)) *
          ∑ s : Fin nS, ∑ s' : Fin nS, ‖scenarios s - scenarios s'‖ := by
  rw [windEnergyScore_def, Statistics.ensembleEnergyScore_def]
  simp only [Finset.card_univ, Fintype.card_fin, one_div, inv_mul_eq_div]

/-- Mean daily Energy Score expands as the arithmetic mean of daily `windEnergyScore`s. -/
theorem meanDailyEnergyScore_eq_avg {nDays nS D : ℕ}
    (scenarios : Fin nDays → Fin nS → EuclideanSpace ℝ (Fin D))
    (realizations : Fin nDays → EuclideanSpace ℝ (Fin D)) :
    meanDailyEnergyScore scenarios realizations =
      (∑ d : Fin nDays, windEnergyScore (scenarios d) (realizations d)) / (nDays : ℝ) := by
  rw [meanDailyEnergyScore_def, Statistics.meanEnsembleEnergyScore_def]
  simp only [windEnergyScore_def, Finset.card_univ, Fintype.card_fin]

/-- Negatively oriented score: `windEnergyScore` is always nonnegative. -/
theorem windEnergyScore_nonneg {nS D : ℕ} (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    0 ≤ windEnergyScore scenarios realization :=
  Statistics.ensembleEnergyScore_nonneg Finset.univ scenarios realization

/-- Exact zero characterization: for `nS > 0`, `windEnergyScore` vanishes iff every generated
scenario coincides identically with the realization. -/
theorem windEnergyScore_eq_zero_iff {nS D : ℕ} (hnS : 0 < nS)
    (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    windEnergyScore scenarios realization = 0 ↔
      ∀ s : Fin nS, scenarios s = realization := by
  have hne : (Finset.univ : Finset (Fin nS)).Nonempty := ⟨⟨0, hnS⟩, Finset.mem_univ _⟩
  rw [windEnergyScore_def, Statistics.ensembleEnergyScore_eq_zero_iff hne]
  simp

/-- The diversity term never increases the Energy Score above the mean member error (`ms.tex` line
323). -/
theorem windEnergyScore_le_meanError {nS D : ℕ} (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    windEnergyScore scenarios realization ≤
      (∑ s : Fin nS, ‖realization - scenarios s‖) / (nS : ℝ) := by
  simpa only [windEnergyScore_def, Finset.card_univ, Fintype.card_fin] using
    Statistics.ensembleEnergyScore_le_meanNormError Finset.univ scenarios realization

/-- Equality holds in `windEnergyScore_le_meanError` iff all generated scenarios coincide (i.e.,
strictly diverse ensembles achieve strictly lower Energy Score for fixed member errors). -/
theorem windEnergyScore_eq_meanError_iff {nS D : ℕ}
    (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    windEnergyScore scenarios realization =
        (∑ s : Fin nS, ‖realization - scenarios s‖) / (nS : ℝ) ↔
      ∀ s s' : Fin nS, scenarios s = scenarios s' := by
  simpa only [windEnergyScore_def, Finset.card_univ, Fintype.card_fin, Finset.mem_univ,
    forall_true_left] using
    Statistics.ensembleEnergyScore_eq_meanNormError_iff Finset.univ scenarios realization

/-- Invariance of `windEnergyScore` under any Euclidean isometry (covering orthogonal rotations
and orthonormal PCA projections). -/
theorem windEnergyScore_isometry_invariant {nS D D' : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D')} (hf : Isometry f)
    (scenarios : Fin nS → EuclideanSpace ℝ (Fin D))
    (realization : EuclideanSpace ℝ (Fin D)) :
    windEnergyScore (f ∘ scenarios) (f realization) = windEnergyScore scenarios realization :=
  Statistics.ensembleEnergyScore_isometry hf Finset.univ scenarios realization

/-- Invariance of `windEnergyScore` under orthonormal PCA decoding `pcaDecode μ U` from
`k`-dimensional latent component scores into `D`-dimensional capacity factor space (`ms.tex` lines
228–231, 255–257). -/
theorem windEnergyScore_pcaDecode_invariant {nS D k : ℕ}
    (μ : Fin D → ℝ) {U : Matrix (Fin D) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (latentScenarios : Fin nS → EuclideanSpace ℝ (Fin k))
    (latentRealization : EuclideanSpace ℝ (Fin k)) :
    windEnergyScore (fun s ↦ WithLp.toLp 2 (pcaDecode μ U (latentScenarios s).ofLp))
        (WithLp.toLp 2 (pcaDecode μ U latentRealization.ofLp)) =
      windEnergyScore latentScenarios latentRealization := by
  let dec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin D) :=
    fun w ↦ WithLp.toLp 2 (pcaDecode μ U w.ofLp)
  have hdec : Isometry dec := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    simpa only [dist_eq_norm, dec] using norm_pcaDecode_sub_pcaDecode μ hU x₁ x₂
  exact windEnergyScore_isometry_invariant hdec latentScenarios latentRealization

/-- **Strict properness of the multivariate Energy Score**: among all scenario sets evaluated
against a nonempty empirical distribution of `nDays` daily realizations, the true empirical
realization distribution uniquely minimizes mean Energy Score (`ms.tex` line 315, citing Gneiting et
al. 2008 / Pinson 2012). -/
theorem mean_windEnergyScore_strict_proper {nS nDays D : ℕ}
    (hnS : 0 < nS) (hnDays : 0 < nDays)
    {scenarios : Fin nS → EuclideanSpace ℝ (Fin D)}
    {realizations : Fin nDays → EuclideanSpace ℝ (Fin D)}
    (hdiff : ∃ x : EuclideanSpace ℝ (Fin D),
      ((Finset.univ.filter fun s : Fin nS ↦ scenarios s = x).card : ℝ) / (nS : ℝ) ≠
        ((Finset.univ.filter fun d : Fin nDays ↦ realizations d = x).card : ℝ) /
          (nDays : ℝ)) :
    (∑ d : Fin nDays, windEnergyScore realizations (realizations d)) / (nDays : ℝ) <
      (∑ d : Fin nDays, windEnergyScore scenarios (realizations d)) / (nDays : ℝ) := by
  have hs : (Finset.univ : Finset (Fin nS)).Nonempty := ⟨⟨0, hnS⟩, Finset.mem_univ _⟩
  have ht : (Finset.univ : Finset (Fin nDays)).Nonempty := ⟨⟨0, hnDays⟩, Finset.mem_univ _⟩
  have hdiff' : ∃ x : EuclideanSpace ℝ (Fin D),
      ((Finset.univ.filter fun s : Fin nS ↦ scenarios s = x).card : ℝ) /
          ((Finset.univ : Finset (Fin nS)).card : ℝ) ≠
        ((Finset.univ.filter fun d : Fin nDays ↦ realizations d = x).card : ℝ) /
          ((Finset.univ : Finset (Fin nDays)).card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hdiff
  simpa only [windEnergyScore_def, Finset.card_univ, Fintype.card_fin] using
    Statistics.mean_ensembleEnergyScore_strict_proper hs ht hdiff'

private lemma norm_euclidean_eq_of_first_coord {D : ℕ} (hD : 0 < D) (a b : ℝ) :
    ‖WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then a else 0) -
        WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then b else 0)‖ =
      |a - b| := by
  rw [EuclideanSpace.norm_eq]
  have h0 : (⟨0, hD⟩ : Fin D) ∈ (Finset.univ : Finset (Fin D)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, hD⟩]
  · simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  · intro i _ hi
    have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hval]
  · intro hi
    exact False.elim (hi h0)

private lemma windEnergyScore_pair_first_coord {D : ℕ} (hD : 0 < D) (a b c : ℝ) :
    windEnergyScore
        ![WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then a else 0),
          WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then b else 0)]
        (WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then c else 0)) =
      (|c - a| + |c - b|) / 2 - |a - b| / 4 := by
  have hn : ∀ x y,
      ‖WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then x else 0) -
          WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then y else 0)‖ =
        |x - y| := norm_euclidean_eq_of_first_coord hD
  rw [windEnergyScore_eq_paper_formula, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, sub_self, norm_zero,
    hn, abs_sub_comm b a]
  ring

/-- **Mode-collapse penalty witness** (`ms.tex` lines 277–278, 323, 338): in any positive
dimension `D` (including the 96-dimensional 15-minute day-ahead capacity-factor space), a
mode-collapsed ensemble concentrated at the mean of a symmetric bimodal realization distribution
incurs a strictly worse expected Energy Score than a diverse calibrated ensemble. -/
theorem exists_modeCollapse_worse_energyScore (D : ℕ) (hD : 0 < D) :
    ∃ (diverse collapsed realizations : Fin 2 → EuclideanSpace ℝ (Fin D)),
      (∀ s : Fin 2, collapsed s = ((1 / 2 : ℝ) • (realizations 0 + realizations 1))) ∧
      ((∑ d : Fin 2, windEnergyScore diverse (realizations d)) / 2 <
        (∑ d : Fin 2, windEnergyScore collapsed (realizations d)) / 2) := by
  let v : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun r ↦ WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then r else 0)
  let diverse : Fin 2 → EuclideanSpace ℝ (Fin D) := ![v 1, v (-1)]
  let collapsed : Fin 2 → EuclideanSpace ℝ (Fin D) := ![v 0, v 0]
  refine ⟨diverse, collapsed, diverse, fun s ↦ ?_, ?_⟩
  · ext i; fin_cases s <;> by_cases hi : i.val = 0 <;> simp [collapsed, diverse, v, hi]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [diverse, collapsed, Matrix.cons_val_zero, Matrix.cons_val_one, v,
      windEnergyScore_pair_first_coord hD]
    norm_num

/-- **Outlier inflation witness** (`ms.tex` lines 276, 299, 338): in any positive dimension `D`,
replacing one member of a calibrated centered two-scenario ensemble (both at unit distance from the
realization) with an outlier at distance `R > 1` raises the Energy Score from `1 / 2` to
`(R + 3) / 4 > 1 / 2` (explaining why Gaussian copula outliers yield the highest Energy Score in
Section 4). -/
theorem exists_outlier_inflates_energyScore (D : ℕ) (hD : 0 < D) {R : ℝ} (hR : 1 < R) :
    ∃ (calibrated outlierEnsemble : Fin 2 → EuclideanSpace ℝ (Fin D))
      (realization : EuclideanSpace ℝ (Fin D)),
      outlierEnsemble 0 = calibrated 0 ∧
      (∀ s : Fin 2, ‖calibrated s - realization‖ = 1) ∧
      ‖outlierEnsemble 1 - realization‖ = R ∧
      windEnergyScore calibrated realization = 1 / 2 ∧
      windEnergyScore outlierEnsemble realization = (R + 3) / 4 ∧
      windEnergyScore calibrated realization < windEnergyScore outlierEnsemble realization := by
  let v : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun r ↦ WithLp.toLp (2 : ENNReal) (fun i : Fin D ↦ if i.val = 0 then r else 0)
  have hcal : windEnergyScore ![v 1, v (-1)] (v 0) = 1 / 2 := by
    dsimp only [v]
    rw [windEnergyScore_pair_first_coord hD]
    norm_num
  have hout : windEnergyScore ![v 1, v R] (v 0) = (R + 3) / 4 := by
    dsimp only [v]
    rw [windEnergyScore_pair_first_coord hD,
      show |(0 : ℝ) - 1| = 1 by norm_num,
      show |(0 : ℝ) - R| = R by rw [zero_sub, abs_neg, abs_of_pos (by linarith)],
      show |(1 : ℝ) - R| = R - 1 by rw [abs_sub_comm, abs_of_pos (by linarith)]]
    ring
  refine ⟨![v 1, v (-1)], ![v 1, v R], v 0, rfl, ?_, ?_, hcal, hout, by linarith⟩
  · intro s
    fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, v,
        norm_euclidean_eq_of_first_coord hD] <;>
      norm_num
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, v,
      norm_euclidean_eq_of_first_coord hD, sub_zero, abs_of_pos (show 0 < R by linarith)]

end EnergyScore

/-! ### 2. Kaut & Wallace (2003) Stability Metrics and SAA Optimism-Bias Scaling (Section 5.2) -/

section StabilityMetrics

/-- Sample mean across `M` scenario-set optimal objectives (`Statistics.sampleMean`). -/
noncomputable def sampleMean {M : ℕ} (v : Fin M → ℝ) : ℝ := Statistics.sampleMean v

/-- Population sample variance across `M` scenario-set optimal objectives (`ms.tex` Table 4). -/
noncomputable def sampleVar {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, (v m - sampleMean v) ^ 2) / (M : ℝ)

/-- Population sample standard deviation (`StD` in `ms.tex` Table 4). -/
noncomputable def sampleStd {M : ℕ} (v : Fin M → ℝ) : ℝ := Real.sqrt (sampleVar v)

/-- Max-min spread across `M > 0` scenario-set optimal objectives (`Spread` in `ms.tex` Table 4). -/
noncomputable def sampleSpread {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ v - Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ v

theorem sampleMean_def {M : ℕ} (v : Fin M → ℝ) : sampleMean v = (∑ m : Fin M, v m) / (M : ℝ) := by
  simp only [sampleMean, Statistics.sampleMean_def, Fintype.card_fin]

theorem sampleVar_def {M : ℕ} (v : Fin M → ℝ) :
    sampleVar v = (∑ m : Fin M, (v m - sampleMean v) ^ 2) / (M : ℝ) := by unfold sampleVar; rfl

theorem sampleStd_def {M : ℕ} (v : Fin M → ℝ) : sampleStd v = Real.sqrt (sampleVar v) := by
  unfold sampleStd; rfl

theorem sampleSpread_def {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleSpread hM v =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ v -
        Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ v := by unfold sampleSpread; rfl

theorem sampleVar_nonneg {M : ℕ} (v : Fin M → ℝ) : 0 ≤ sampleVar v :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem sampleStd_nonneg {M : ℕ} (v : Fin M → ℝ) : 0 ≤ sampleStd v := Real.sqrt_nonneg _

theorem sampleSpread_nonneg {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) : 0 ≤ sampleSpread hM v := by
  let i₀ : Fin M := ⟨0, hM⟩
  have hinf := Finset.inf'_le v (Finset.mem_univ i₀)
  have hsup := Finset.le_sup' v (Finset.mem_univ i₀)
  rw [sampleSpread_def]; linarith

theorem sampleVar_eq_totalSumSquares_div {M : ℕ} (v : Fin M → ℝ) :
    sampleVar v = Statistics.totalSumSquares v / (M : ℝ) := by
  simp only [sampleVar_def, Statistics.totalSumSquares_def, sampleMean]

theorem sampleVar_eq_zero_iff_const {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleVar v = 0 ↔ ∀ m₁ m₂ : Fin M, v m₁ = v m₂ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [sampleVar_eq_totalSumSquares_div, div_eq_zero_iff, or_iff_left hMpos.ne',
    Statistics.totalSumSquares_eq_zero_iff]

/-- Ideal stability characterization: sample standard deviation vanishes iff all `M` instances
achieve the exact same optimal objective. -/
theorem sampleStd_eq_zero_iff_const {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleStd v = 0 ↔ ∀ m₁ m₂ : Fin M, v m₁ = v m₂ := by
  rw [sampleStd_def, Real.sqrt_eq_zero (sampleVar_nonneg v), sampleVar_eq_zero_iff_const hM v]

/-- Ideal stability characterization: max-min spread vanishes iff all `M` instances achieve the
exact same optimal objective. -/
theorem sampleSpread_eq_zero_iff_const {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleSpread hM v = 0 ↔ ∀ m₁ m₂ : Fin M, v m₁ = v m₂ := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [sampleSpread_def, sub_eq_zero]
  constructor
  · intro heq m₁ m₂
    have h1_le : v m₁ ≤ Finset.univ.sup' hne v := Finset.le_sup' v (Finset.mem_univ m₁)
    have hle_1 : Finset.univ.inf' hne v ≤ v m₁ := Finset.inf'_le v (Finset.mem_univ m₁)
    have h2_le : v m₂ ≤ Finset.univ.sup' hne v := Finset.le_sup' v (Finset.mem_univ m₂)
    have hle_2 : Finset.univ.inf' hne v ≤ v m₂ := Finset.inf'_le v (Finset.mem_univ m₂)
    linarith
  · intro hconst
    obtain ⟨m₁, _, hm₁⟩ := Finset.exists_mem_eq_sup' hne v
    obtain ⟨m₂, _, hm₂⟩ := Finset.exists_mem_eq_inf' hne v
    rw [hm₁, hm₂, hconst m₁ m₂]

/-- Translation invariance of `sampleMean` (`M > 0`). -/
theorem sampleMean_add_const {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) (c : ℝ) :
    sampleMean (fun m ↦ v m + c) = sampleMean v + c := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Statistics.sampleMean_add_const v c

/-- Translation invariance of `sampleVar`. -/
theorem sampleVar_add_const {M : ℕ} (v : Fin M → ℝ) (c : ℝ) :
    sampleVar (fun m ↦ v m + c) = sampleVar v := by
  rw [sampleVar_eq_totalSumSquares_div, Statistics.totalSumSquares_add_const,
    ← sampleVar_eq_totalSumSquares_div]

/-- Translation invariance of `sampleStd`. -/
theorem sampleStd_add_const {M : ℕ} (v : Fin M → ℝ) (c : ℝ) :
    sampleStd (fun m ↦ v m + c) = sampleStd v := by
  rw [sampleStd_def, sampleVar_add_const, ← sampleStd_def]

private lemma sup'_comp_monotone {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) {f : ℝ → ℝ}
    (hf : Monotone f) :
    let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne (fun m ↦ f (v m)) = f (Finset.univ.sup' hne v) ∧
      Finset.univ.inf' hne (fun m ↦ f (v m)) = f (Finset.univ.inf' hne v) := by
  intro hne
  obtain ⟨ms, hms, hes⟩ := Finset.exists_mem_eq_sup' hne v
  obtain ⟨mi, hmi, hei⟩ := Finset.exists_mem_eq_inf' hne v
  exact ⟨le_antisymm (Finset.sup'_le hne _ fun m hm ↦ hf (Finset.le_sup' v hm))
      (hes ▸ Finset.le_sup' (fun m' ↦ f (v m')) hms),
    le_antisymm (hei ▸ Finset.inf'_le (fun m' ↦ f (v m')) hmi)
      (Finset.le_inf' hne _ fun m hm ↦ hf (Finset.inf'_le v hm))⟩

/-- Translation invariance of `sampleSpread`. -/
theorem sampleSpread_add_const {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) (c : ℝ) :
    sampleSpread hM (fun m ↦ v m + c) = sampleSpread hM v := by
  obtain ⟨hs, hi⟩ := sup'_comp_monotone hM v fun _ _ h ↦ add_le_add_left h c
  rw [sampleSpread_def, sampleSpread_def, hs, hi]
  ring

/-- Quadratic homogeneity of `sampleVar`. -/
theorem sampleVar_const_mul {M : ℕ} (c : ℝ) (v : Fin M → ℝ) :
    sampleVar (fun m ↦ c * v m) = c ^ 2 * sampleVar v := by
  have hfun : (fun m ↦ c * v m) = c • v := rfl
  rw [sampleVar_eq_totalSumSquares_div, hfun, Statistics.totalSumSquares_smul, mul_div_assoc,
    ← sampleVar_eq_totalSumSquares_div]

/-- Positive homogeneity of `sampleStd`: scaling objectives by `c` scales `sampleStd` by `|c|`. -/
theorem sampleStd_const_mul {M : ℕ} (c : ℝ) (v : Fin M → ℝ) :
    sampleStd (fun m ↦ c * v m) = |c| * sampleStd v := by
  rw [sampleStd_def, sampleVar_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← sampleStd_def]

/-- Positive homogeneity of `sampleSpread`: for `0 ≤ c`, scaling objectives by `c` scales
`sampleSpread` by `c`. -/
theorem sampleSpread_const_mul {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 ≤ c) (v : Fin M → ℝ) :
    sampleSpread hM (fun m ↦ c * v m) = c * sampleSpread hM v := by
  obtain ⟨hs, hi⟩ := sup'_comp_monotone hM v fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  rw [sampleSpread_def, sampleSpread_def, hs, hi, mul_sub]

/-- **Popoviciu inequality** for finite ensembles: the population sample variance never exceeds
`Spread² / 4`, proved via Steiner's parallel-axis theorem centered at `(min + max) / 2`.
-/
theorem sampleVar_le_sq_spread_div_four {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleVar v ≤ (sampleSpread hM v) ^ 2 / 4 := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let lo : ℝ := Finset.univ.inf' hne v
  let hi : ℝ := Finset.univ.sup' hne v
  let mid : ℝ := (lo + hi) / 2
  have hsteiner := Statistics.residualSumSquares_const_eq_totalSumSquares_add v mid
  rw [Statistics.residualSumSquares_def, Fintype.card_fin] at hsteiner
  have hsum_le : Statistics.totalSumSquares v ≤ ∑ m : Fin M, (mid - v m) ^ 2 := by
    have hnn : 0 ≤ (M : ℝ) * (mid - Statistics.sampleMean v) ^ 2 := by positivity
    linarith
  have hterm : ∀ m : Fin M, (mid - v m) ^ 2 ≤ (sampleSpread hM v) ^ 2 / 4 := by
    intro m
    have hlo : lo ≤ v m := Finset.inf'_le v (Finset.mem_univ m)
    have hhi : v m ≤ hi := Finset.le_sup' v (Finset.mem_univ m)
    have habs : |mid - v m| ≤ (hi - lo) / 2 := by
      rw [abs_le]
      constructor <;> dsimp only [mid] <;> linarith
    have hsq : (mid - v m) ^ 2 ≤ ((hi - lo) / 2) ^ 2 := by
      rw [← sq_abs (mid - v m)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hrhs : ((hi - lo) / 2) ^ 2 = (sampleSpread hM v) ^ 2 / 4 := by
      rw [sampleSpread_def]
      ring
    exact hsq.trans_eq hrhs
  have hsum_bound : ∑ m : Fin M, (mid - v m) ^ 2 ≤ (M : ℝ) * ((sampleSpread hM v) ^ 2 / 4) := by
    calc ∑ m : Fin M, (mid - v m) ^ 2
      _ ≤ ∑ _m : Fin M, (sampleSpread hM v) ^ 2 / 4 := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (M : ℝ) * ((sampleSpread hM v) ^ 2 / 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sampleVar_eq_totalSumSquares_div]
  exact (div_le_iff₀ hMpos).mpr ((hsum_le.trans hsum_bound).trans_eq (mul_comm _ _))

/-- **Popoviciu standard deviation bound** (`ms.tex` Table 4): `StD ≤ Spread / 2` unconditionally
(satisfied on every row of Table 4, e.g., `1726 ≤ 7874 / 2`, `417 ≤ 1891 / 2`). -/
theorem sampleStd_le_half_spread {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleStd v ≤ sampleSpread hM v / 2 := by
  have hsq : sampleVar v ≤ (sampleSpread hM v / 2) ^ 2 := by
    simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      sampleVar_le_sq_spread_div_four hM v
  rw [sampleStd_def]
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg (sampleSpread_nonneg hM v) (by norm_num), hsq⟩

/-- Equivalent formulation: `2 * sampleStd v ≤ sampleSpread hM v`. -/
theorem two_mul_sampleStd_le_sampleSpread {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    2 * sampleStd v ≤ sampleSpread hM v := by
  linarith [sampleStd_le_half_spread hM v]

/-- **Converse equivalence bound between `Spread` and `StD`** (`ms.tex` Table 4):
`sampleSpread hM v ≤ √(2 * M) * sampleStd v`, establishing quantitative equivalence
`2 * StD ≤ Spread ≤ √(2 M) * StD` for all `M ≥ 1` (`M = 50` in Table 4). -/
theorem sampleSpread_le_sqrt_two_mul_sqrt_card_mul_sampleStd {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) :
    sampleSpread hM v ≤ Real.sqrt (2 * (M : ℝ)) * sampleStd v := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨mMax, _, hmMax⟩ := Finset.exists_mem_eq_sup' hne v
  obtain ⟨mMin, _, hmMin⟩ := Finset.exists_mem_eq_inf' hne v
  have hsq_le : (sampleSpread hM v) ^ 2 ≤ 2 * (M : ℝ) * sampleVar v := by
    rw [sampleSpread_def, hmMax, hmMin]
    have hadd_sq : (v mMax - v mMin) ^ 2 ≤
        2 * ((v mMax - sampleMean v) ^ 2 + (v mMin - sampleMean v) ^ 2) := by
      rw [show v mMax - v mMin = (v mMax - sampleMean v) + (sampleMean v - v mMin) by ring]
      simpa only [show (sampleMean v - v mMin) ^ 2 = (v mMin - sampleMean v) ^ 2 by ring] using
        (add_sq_le : ((v mMax - sampleMean v) + (sampleMean v - v mMin)) ^ 2 ≤ _)
    have hsum_ge : (v mMax - sampleMean v) ^ 2 + (v mMin - sampleMean v) ^ 2 ≤
        ∑ m : Fin M, (v m - sampleMean v) ^ 2 := by
      by_cases heq : mMax = mMin
      · have hconst : ∀ m : Fin M, v m = v mMin := fun m ↦ by
          have hlo := Finset.inf'_le v (Finset.mem_univ m)
          have hhi := Finset.le_sup' v (Finset.mem_univ m)
          rw [hmMax, heq] at hhi; rw [hmMin] at hlo; linarith
        have hmean_eq : sampleMean v = v mMin := by
          simp [sampleMean_def, hconst, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hMpos.ne']
        rw [congrArg v heq, hmean_eq, sub_self, zero_pow two_ne_zero, add_zero]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · rw [← Finset.sum_pair (f := fun m ↦ (v m - sampleMean v) ^ 2) heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hvar_mul : ∑ m : Fin M, (v m - sampleMean v) ^ 2 = (M : ℝ) * sampleVar v := by
      rw [sampleVar_def, mul_div_cancel₀ _ hMpos.ne']
    nlinarith
  have hrhs_sq : (Real.sqrt (2 * (M : ℝ)) * sampleStd v) ^ 2 = 2 * (M : ℝ) * sampleVar v := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sampleStd_def, Real.sq_sqrt (sampleVar_nonneg v)]
  rw [← hrhs_sq] at hsq_le
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (sampleStd_nonneg v))

/-- **Two-stage SAA maximization objective** (`saaMaxObj F ξ x = (∑ i, F x (ξ i)) / N`), aligned
with `ProbabilityTheory.saaIndexedObjective` for maximization stochastic programs such as `(WP)`
(`ms.tex` Sections 5.2–5.3). -/
noncomputable def saaMaxObj {X Ξ : Type*} {N : ℕ} (F : X → Ξ → ℝ) (ξ : Fin N → Ξ) (x : X) : ℝ :=
  ProbabilityTheory.saaIndexedObjective F ξ x

/-- **Optimal SAA maximization value** over a nonempty finite decision set `D ⊆ X`:
`saaMaxOpt D hD F ξ = sup_{x ∈ D} saaMaxObj F ξ x`. -/
noncomputable def saaMaxOpt {X Ξ : Type*} {N : ℕ} (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (ξ : Fin N → Ξ) : ℝ :=
  D.sup' hD (saaMaxObj F ξ)

theorem saaMaxObj_eq {X Ξ : Type*} {N : ℕ} (F : X → Ξ → ℝ) (ξ : Fin N → Ξ) (x : X) :
    saaMaxObj F ξ x = (N : ℝ)⁻¹ * ∑ i : Fin N, F x (ξ i) := by
  simp only [saaMaxObj, ProbabilityTheory.saaIndexedObjective_apply, Fintype.card_fin]

theorem saaMaxOpt_def {X Ξ : Type*} {N : ℕ} (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (ξ : Fin N → Ξ) :
    saaMaxOpt D hD F ξ = D.sup' hD (saaMaxObj F ξ) := by
  unfold saaMaxOpt; rfl

theorem saaMaxObj_le_saaMaxOpt {X Ξ : Type*} {N : ℕ} {D : Finset X} (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (ξ : Fin N → Ξ) {x : X} (hx : x ∈ D) :
    saaMaxObj F ξ x ≤ saaMaxOpt D hD F ξ :=
  Finset.le_sup' (saaMaxObj F ξ) hx

theorem saaMaxOpt_eq_neg_saaOptimalValue {X Ξ : Type*} {N : ℕ} (D : Finset X) (hD : D.Nonempty)
    (F : X → Ξ → ℝ) (ξ : Fin N → Ξ) :
    saaMaxOpt D hD F ξ = -ProbabilityTheory.saaOptimalValue D hD (fun x s ↦ -F x s) ξ := by
  rw [saaMaxOpt_def, ProbabilityTheory.saaOptimalValue_def]
  have hfun : (fun x ↦ -ProbabilityTheory.saaIndexedObjective (fun x s ↦ -F x s) ξ x) =
      saaMaxObj F ξ := by
    ext x; simp only [saaMaxObj, ProbabilityTheory.saaIndexedObjective_apply,
      Finset.sum_neg_distrib, mul_neg, neg_neg]
  rw [← hfun]
  exact le_antisymm (Finset.sup'_le hD _ fun x hx ↦ neg_le_neg (Finset.inf'_le _ hx))
    (neg_le.mp (Finset.le_inf' hD _ fun x hx ↦ neg_le.mp (Finset.le_sup'
      (fun y ↦ -ProbabilityTheory.saaIndexedObjective (fun y s ↦ -F y s) ξ y) hx)))

/-- Bochner integrability of `ω ↦ saaMaxOpt D hD F (fun i ↦ ξ i ω)`. -/
theorem integrable_saaMaxOpt {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {D : Finset X} (hD : D.Nonempty) {F : X → Ξ → ℝ} {ξ : Fin N → Ω → Ξ}
    (hint : ∀ x ∈ D, ∀ i : Fin N, Integrable (fun ω ↦ F x (ξ i ω)) μ) :
    Integrable (fun ω ↦ saaMaxOpt D hD F (fun i ↦ ξ i ω)) μ := by
  have heq : (fun ω ↦ saaMaxOpt D hD F (fun i ↦ ξ i ω)) =
      fun ω ↦ -ProbabilityTheory.saaOptimalValue D hD (fun x s ↦ -F x s) (fun i ↦ ξ i ω) :=
    funext fun ω ↦ saaMaxOpt_eq_neg_saaOptimalValue D hD F (fun i ↦ ξ i ω)
  rw [heq]
  exact (ProbabilityTheory.integrable_saaOptimalValue hD (fun x hx i ↦ (hint x hx i).neg)).neg

/-- **Mak–Morton–Wood Optimism Bias of Finite-Scenario Maximization** (`ms.tex` Section 5.3,
Table 6 line 604: "smaller scenario sets tend to overestimate the expected profits"):
the expected optimal objective of a finite-scenario maximization stochastic program always equals or
exceeds the true optimal expected profit. -/
theorem le_integral_saaMaxOpt {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (hN : 0 < N) {D : Finset X} (hD : D.Nonempty) {F : X → Ξ → ℝ} {ξ : Fin N → Ω → Ξ}
    (hint : ∀ x ∈ D, ∀ i : Fin N, Integrable (fun ω ↦ F x (ξ i ω)) μ)
    (hmean : ∀ x ∈ D, ∀ i : Fin N, ∫ ω, F x (ξ i ω) ∂μ = ∫ ω, F x (ξ ⟨0, hN⟩ ω) ∂μ) :
    D.sup' hD (fun x ↦ ∫ ω, F x (ξ ⟨0, hN⟩ ω) ∂μ) ≤
      ∫ ω, saaMaxOpt D hD F (fun i ↦ ξ i ω) ∂μ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [Finset.sup'_le_iff]
  intro x hx
  have hobj_mean : ∫ ω, saaMaxObj F (fun i ↦ ξ i ω) x ∂μ = ∫ ω, F x (ξ ⟨0, hN⟩ ω) ∂μ := by
    simpa only [saaMaxObj] using ProbabilityTheory.integral_saaIndexedObjective_eq
      (f := fun y ↦ ∫ ω, F y (ξ ⟨0, hN⟩ ω) ∂μ) (hint x hx) (hmean x hx)
  rw [← hobj_mean]
  exact integral_mono (ProbabilityTheory.integrable_saaIndexedObjective (hint x hx))
    (integrable_saaMaxOpt hD hint) fun ω ↦ saaMaxObj_le_saaMaxOpt hD F _ hx

/-- Leave-one-out averaging identity for `saaMaxObj` (`N ≥ 1`): the `(N + 1)`-scenario SAA
objective equals the average of all `N + 1` leave-one-out `N`-scenario SAA objectives. -/
theorem saaMaxObj_succ_eq_avg_succAbove {X Ξ : Type*} {N : ℕ} (hN : 0 < N)
    (F : X → Ξ → ℝ) (ξ : Fin (N + 1) → Ξ) (x : X) :
    saaMaxObj F ξ x =
      ((N + 1 : ℝ))⁻¹ *
        ∑ k : Fin (N + 1), saaMaxObj F (fun i : Fin N ↦ ξ (k.succAbove i)) x := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [saaMaxObj_eq, Nat.cast_add, Nat.cast_one]
  have hdouble : (∑ k : Fin (N + 1), ∑ i : Fin N, F x (ξ (k.succAbove i))) =
      (N : ℝ) * ∑ j : Fin (N + 1), F x (ξ j) := by
    have hsplit : ∀ k : Fin (N + 1),
        (∑ i : Fin N, F x (ξ (k.succAbove i))) = (∑ j : Fin (N + 1), F x (ξ j)) - F x (ξ k) :=
      fun k ↦ by have h := Fin.sum_univ_succAbove (fun j : Fin (N + 1) ↦ F x (ξ j)) k; linarith
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [← Finset.mul_sum, hdouble]
  field_simp [hNpos.ne', hN1pos.ne']

/-- Pointwise leave-one-out subadditivity for `saaMaxOpt`: for `N ≥ 1`, the `(N + 1)`-scenario
optimal SAA maximization value is bounded above by the average of the `N + 1` leave-one-out
`N`-scenario optimal SAA values. -/
theorem saaMaxOpt_succ_le_avg_succAbove {X Ξ : Type*} {N : ℕ} (hN : 0 < N)
    (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ) (ξ : Fin (N + 1) → Ξ) :
    saaMaxOpt D hD F ξ ≤
      ((N + 1 : ℝ))⁻¹ *
        ∑ k : Fin (N + 1), saaMaxOpt D hD F (fun i : Fin N ↦ ξ (k.succAbove i)) := by
  rw [saaMaxOpt_def, Finset.sup'_le_iff]
  intro x hx
  rw [saaMaxObj_succ_eq_avg_succAbove hN]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ saaMaxObj_le_saaMaxOpt hD F _ hx) (by positivity)

/-- **Mak–Morton–Wood Sample-Size Monotonicity of Optimism Bias** (`ms.tex` Table 6: "Average
objective" strictly decreases as `N_S` grows from `3` to `50`): whenever the `N + 1` leave-one-out
`N`-scenario optimal values have identical expectation (e.g., exchangeable or i.i.d. scenarios),
`E[saaMaxOpt (N + 1)] ≤ E[saaMaxOpt N]`. -/
theorem integral_saaMaxOpt_antitone_card {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ)
    {ξ : Fin (N + 1) → Ω → Ξ}
    (hint : ∀ x ∈ D, ∀ j : Fin (N + 1), Integrable (fun ω ↦ F x (ξ j ω)) μ)
    (hident : ∀ k : Fin (N + 1),
      ∫ ω, saaMaxOpt D hD F (fun i : Fin N ↦ ξ (k.succAbove i) ω) ∂μ =
        ∫ ω, saaMaxOpt D hD F (fun i : Fin N ↦ ξ (Fin.succ i) ω) ∂μ) :
    ∫ ω, saaMaxOpt D hD F (fun j ↦ ξ j ω) ∂μ ≤
      ∫ ω, saaMaxOpt D hD F (fun i : Fin N ↦ ξ (Fin.succ i) ω) ∂μ := by
  have hint_full := integrable_saaMaxOpt hD hint
  have hint_loo : ∀ k : Fin (N + 1),
      Integrable (fun ω ↦ saaMaxOpt D hD F (fun i : Fin N ↦ ξ (k.succAbove i) ω)) μ :=
    fun k ↦ integrable_saaMaxOpt hD fun x hx i ↦ hint x hx (k.succAbove i)
  have havg_int : Integrable (fun ω ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k : Fin (N + 1), saaMaxOpt D hD F (fun i : Fin N ↦ ξ (k.succAbove i) ω)) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_loo k).const_mul _
  have hmono :
      ∫ ω, saaMaxOpt D hD F (fun j ↦ ξ j ω) ∂μ ≤
        ∫ ω, ((N + 1 : ℝ))⁻¹ *
          ∑ k : Fin (N + 1), saaMaxOpt D hD F (fun i : Fin N ↦ ξ (k.succAbove i) ω) ∂μ :=
    integral_mono hint_full havg_int fun ω ↦ saaMaxOpt_succ_le_avg_succAbove hN D hD F _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_loo k] at hmono
  simp_rw [hident, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hmono
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  rwa [← mul_assoc, inv_mul_cancel₀ hN1, one_mul] at hmono

private lemma measurable_finset_sup'_real {α X : Type*} [MeasurableSpace α]
    {D : Finset X} (hD : D.Nonempty) {g : X → α → ℝ} (hg : ∀ x ∈ D, Measurable (g x)) :
    Measurable (fun a ↦ D.sup' hD (fun x ↦ g x a)) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hD).elim
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have heq : (fun a ↦ (insert x (∅ : Finset X)).sup' hD (fun y ↦ g y a)) = g x :=
        funext fun a ↦ Finset.sup'_singleton (f := fun y ↦ g y a)
      rw [heq]; exact hg x (Finset.mem_insert_self x ∅)
    · have heq : (fun a ↦ (insert x s).sup' hD (fun y ↦ g y a)) =
          fun a ↦ max (g x a) (s.sup' hs (fun y ↦ g y a)) :=
        funext fun a ↦ Finset.sup'_insert hs (fun y ↦ g y a)
      rw [heq]
      exact (hg x (Finset.mem_insert_self x s)).max
        (ih hs fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

/-- **Mak–Morton–Wood Sample-Size Monotonicity for i.i.d. Scenarios**: for mutually independent,
identically distributed measurable scenario variables `ξ : Fin (N + 1) → Ω → Ξ`,
`E[saaMaxOpt (N + 1)] ≤ E[saaMaxOpt N]`. -/
theorem integral_saaMaxOpt_antitone_card_iid {Ω X Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} {N : ℕ} (hN : 0 < N)
    (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ)
    (hF_meas : ∀ x ∈ D, Measurable (F x)) {ξ : Fin (N + 1) → Ω → Ξ}
    (hindep : iIndepFun ξ μ) (hξ_ident : ∀ j : Fin (N + 1), IdentDistrib (ξ j) (ξ 0) μ μ)
    (hint : ∀ x ∈ D, ∀ j : Fin (N + 1), Integrable (fun ω ↦ F x (ξ j ω)) μ) :
    ∫ ω, saaMaxOpt D hD F (fun j ↦ ξ j ω) ∂μ ≤
      ∫ ω, saaMaxOpt D hD F (fun i : Fin N ↦ ξ (Fin.succ i) ω) ∂μ := by
  classical
  have hξ_aem : ∀ j : Fin (N + 1), AEMeasurable (ξ j) μ := fun j ↦ (hξ_ident j).aemeasurable_fst
  have hsub_law : ∀ k : Fin (N + 1),
      μ.map (fun ω (i : Fin N) ↦ ξ (k.succAbove i) ω) =
        Measure.pi (fun _ : Fin N ↦ μ.map (ξ 0)) := fun k ↦ by
    have hmap_k := (hindep.precomp Fin.succAbove_right_injective).map_fun_eq_pi_map
      fun i ↦ hξ_aem (k.succAbove i)
    have hmarg : (fun i : Fin N ↦ μ.map (ξ (k.succAbove i))) = fun _ : Fin N ↦ μ.map (ξ 0) :=
      funext fun i ↦ (hξ_ident (k.succAbove i)).map_eq
    rwa [hmarg] at hmap_k
  have hopt_meas : Measurable (fun v : Fin N → Ξ ↦ saaMaxOpt D hD F v) := by
    have hfun : (fun v : Fin N → Ξ ↦ saaMaxOpt D hD F v) =
        fun v ↦ D.sup' hD (fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F x (v i)) :=
      funext fun v ↦ by simp only [saaMaxOpt_def, saaMaxObj_eq]
    rw [hfun]
    exact measurable_finset_sup'_real hD fun x hx ↦ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hF_meas x hx).comp (measurable_pi_apply i))
  refine integral_saaMaxOpt_antitone_card hN D hD F hint fun k ↦ ?_
  have hid_k : IdentDistrib (fun ω (i : Fin N) ↦ ξ (k.succAbove i) ω)
      (fun ω (i : Fin N) ↦ ξ (Fin.succ i) ω) μ μ := by
    refine ⟨AEMeasurable.of_eval fun i ↦ hξ_aem (k.succAbove i),
      AEMeasurable.of_eval fun i ↦ hξ_aem (Fin.succ i), ?_⟩
    rw [hsub_law k, ← Fin.succAbove_zero, hsub_law 0]
  exact (hid_k.comp hopt_meas).integral_eq

/-- **`O(1 / N_S)` variance scaling for fixed first-stage decision** (`ms.tex` Table 4): for any
fixed decision `x`, if the scenario payoffs `(F x (ξ i ·))` are pairwise independent in `L²(μ)`
with common variance `σSq`, then `Var(saaMaxObj F ξ x) = σSq / N_S`. -/
theorem variance_saaMaxObj_eq {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) {F : X → Ξ → ℝ} {ξ : Fin N → Ω → Ξ} {x : X} {σSq : ℝ}
    (hL2 : ∀ i : Fin N, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ F x (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ F x (ξ j ω)))
    (hvar : ∀ i : Fin N, variance (fun ω ↦ F x (ξ i ω)) μ = σSq) :
    variance (fun ω ↦ saaMaxObj F (fun i ↦ ξ i ω) x) μ = σSq / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  simpa only [saaMaxObj, Fintype.card_fin] using
    ProbabilityTheory.variance_saaIndexedObjective_eq hL2 hindep hvar

end StabilityMetrics

end Papers.arxiv_2204_02242
