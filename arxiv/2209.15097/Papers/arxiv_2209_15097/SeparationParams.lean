module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.CovarianceSeparation
public import Papers.arxiv_2209_15097.DualCertificate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Separation Parameters and Relative Covariance Operator-Norm Bounds for LA-SDP

Signal-to-noise separation parameters, cluster-size estimates, and relative covariance operator-norm
and spectral KL-ratio bounds for *Likelihood Adjusted Semidefinite Programs for Clustering
Heterogeneous Data* (Yubo Zhuang, Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`), formalized in Lean
with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Separation, cluster-size, and SNR threshold definitions**: `centroidSepSq`,
   `minHarmonicClusterSize`, `minClusterSize`, `covRatioOpNorm`, `chosenDualLambda`,
   `snrThresholdE1`, `snrThresholdE2`, `centerSepResidual`,
   `minHarmonicClusterSize_le_two_mul_minClusterSize`, `sixteen_le_minHarmonicClusterSize`,
   `eight_le_card_clusterFiber`, and `minHarmonicClusterSize_le_div_card`.
2. **Relative covariance operator-norm, KL-ratio, and centroid-transfer estimates**:
   `one_le_covRatioOpNorm`, `opNorm_sqrt_mul_inv_mul_sqrt_le`, `opNorm_relCovDiff_le`,
   `klDivEigRatio_le_two_mul_opNorm`, `min_half_le_covRatioOpNorm_sub_one`,
   `norm_sq_inv_sqrt_toEuclideanLin`, `opNorm_sqrt_mul_inv_sqrt_le`,
   `max_centroid_norm_sq_div_covRatioOpNorm_le`, and `centroidSepSq_div_covRatioOpNorm_le`.
3. **Exact signed off-diagonal target decomposition**: `clusterSampleMean_toEuclideanLin` and
   `blockTargetVec_gmmSample_eq`.

## Source correspondence

- `MAIN.tex`, Section 3.1 (lines 574–591) and Appendix A.5.3 (lines
  1064–1079, 1216–1241): `centroidSepSq`, `minHarmonicClusterSize`, `minClusterSize`,
  `covRatioOpNorm`, `chosenDualLambda`, `snrThresholdE1`, `snrThresholdE2`, and
  `blockTargetVec_gmmSample_eq`.
-/

@[expose] public section

noncomputable section

open Matrix ProbabilityTheory Real TauCeti
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Separation Parameters and SNR Thresholds -/

section SeparationDefinitions

lemma distinctPairs_nonempty {K : ℕ} (hK : 2 ≤ K) :
    (((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2)).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩

/-- Covariance-adjusted centroid separation squared
`Δ^2 = min_{k ≠ l} ‖Σ_k^{-1/2} (μ_k - μ_l)‖^2`, defaulting to `0` when `K ≤ 1`. -/
def centroidSepSq {p K : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hK : 2 ≤ K then
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2).inf'
      (distinctPairs_nonempty hK) fun q ↦
        ‖(CFC.sqrt (Sigma q.1))⁻¹.toEuclideanLin (μ q.1 - μ q.2)‖ ^ 2
  else 0

/-- Definitional unfolding of `centroidSepSq`. -/
lemma centroidSepSq_def {p K : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    centroidSepSq μ Sigma =
      if hK : 2 ≤ K then
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2).inf'
          (distinctPairs_nonempty hK) fun q ↦
            ‖(CFC.sqrt (Sigma q.1))⁻¹.toEuclideanLin (μ q.1 - μ q.2)‖ ^ 2
      else 0 := rfl

/-- Lower bound on pairwise covariance-adjusted centroid separation by `centroidSepSq`. -/
theorem centroidSepSq_le {p K : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) {k l : Fin K} (hkl : k ≠ l) :
    centroidSepSq μ Sigma ≤ ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ k - μ l)‖ ^ 2 := by
  have hK : 2 ≤ K := by
    by_contra!; have h1 : K ≤ 1 := by omega
    exact hkl (Fin.ext (by omega))
  rw [centroidSepSq_def, dite_eq_left hK]
  have hmem : (k, l) ∈
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2) := by
    simp [hkl]
  exact Finset.inf'_le
    (fun q : Fin K × Fin K ↦ ‖(CFC.sqrt (Sigma q.1))⁻¹.toEuclideanLin (μ q.1 - μ q.2)‖ ^ 2)
    hmem

/-- Least pairwise harmonic mean `m = min_{k ≠ l} (2 * n_k * n_l) / (n_k + n_l)` over cluster
sizes `n_k = (clusterFiber z k).card`, defaulting to `0` when `K ≤ 1`. -/
def minHarmonicClusterSize {n K : ℕ} (z : Fin n → Fin K) : ℝ :=
  if hK : 2 ≤ K then
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2).inf'
      (distinctPairs_nonempty hK) fun q ↦
        (2 * ((clusterFiber z q.1).card : ℝ) * ((clusterFiber z q.2).card : ℝ)) /
          (((clusterFiber z q.1).card : ℝ) + ((clusterFiber z q.2).card : ℝ))
  else 0

/-- Definitional unfolding of `minHarmonicClusterSize`. -/
lemma minHarmonicClusterSize_def {n K : ℕ} (z : Fin n → Fin K) :
    minHarmonicClusterSize z =
      if hK : 2 ≤ K then
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2).inf'
          (distinctPairs_nonempty hK) fun q ↦
            (2 * ((clusterFiber z q.1).card : ℝ) * ((clusterFiber z q.2).card : ℝ)) /
              (((clusterFiber z q.1).card : ℝ) + ((clusterFiber z q.2).card : ℝ))
      else 0 := rfl

/-- Upper bound on `minHarmonicClusterSize` by any distinct pair's harmonic mean. -/
theorem minHarmonicClusterSize_le {n K : ℕ} (z : Fin n → Fin K) {k l : Fin K} (hkl : k ≠ l) :
    minHarmonicClusterSize z ≤
      (2 * ((clusterFiber z k).card : ℝ) * ((clusterFiber z l).card : ℝ)) /
        (((clusterFiber z k).card : ℝ) + ((clusterFiber z l).card : ℝ)) := by
  have hK : 2 ≤ K := by
    by_contra!; have h1 : K ≤ 1 := by omega
    exact hkl (Fin.ext (by omega))
  rw [minHarmonicClusterSize_def, dite_eq_left hK]
  have hmem : (k, l) ∈
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2) := by
    simp [hkl]
  exact Finset.inf'_le (fun q : Fin K × Fin K ↦
    (2 * ((clusterFiber z q.1).card : ℝ) * ((clusterFiber z q.2).card : ℝ)) /
      (((clusterFiber z q.1).card : ℝ) + ((clusterFiber z q.2).card : ℝ))) hmem

/-- Reciprocal harmonic mean bound: if `0 < minHarmonicClusterSize z` and clusters `k ≠ l` are
nonempty, then `(n_k + n_l) / (n_k * n_l) ≤ 2 / minHarmonicClusterSize z`. -/
theorem add_div_mul_le_two_div_minHarmonic {n K : ℕ} (z : Fin n → Fin K)
    (hm : 0 < minHarmonicClusterSize z) {k l : Fin K} (hkl : k ≠ l) :
    (((clusterFiber z k).card : ℝ) + ((clusterFiber z l).card : ℝ)) /
        (((clusterFiber z k).card : ℝ) * ((clusterFiber z l).card : ℝ)) ≤
      2 / minHarmonicClusterSize z := by
  have hle := minHarmonicClusterSize_le z hkl
  set a : ℝ := ((clusterFiber z k).card : ℝ)
  set b : ℝ := ((clusterFiber z l).card : ℝ)
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hb_nn : 0 ≤ b := Nat.cast_nonneg _
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · rw [← ha0, mul_zero, zero_mul, zero_div] at hle; linarith
  rcases hb_nn.eq_or_lt with hb0 | hb_pos
  · rw [← hb0, mul_zero, zero_div] at hle; linarith
  rw [div_le_div_iff₀ (mul_pos ha_pos hb_pos) hm]
  linarith [(le_div_iff₀ (add_pos ha_pos hb_pos)).mp hle]

/-- Minimal cluster size `underline{n} = min_k (clusterFiber z k).card`, defaulting to `0` when
`K = 0`. -/
def minClusterSize {n K : ℕ} (z : Fin n → Fin K) : ℝ :=
  if hK : 0 < K then
    Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ((clusterFiber z k).card : ℝ)
  else 0

/-- Definitional unfolding of `minClusterSize`. -/
lemma minClusterSize_def {n K : ℕ} (z : Fin n → Fin K) :
    minClusterSize z =
      if hK : 0 < K then
        Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ((clusterFiber z k).card : ℝ)
      else 0 := rfl

/-- Every cluster size is at least `minClusterSize z`. -/
theorem minClusterSize_le {n K : ℕ} (z : Fin n → Fin K) (k : Fin K) :
    minClusterSize z ≤ ((clusterFiber z k).card : ℝ) := by
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
  rw [minClusterSize_def, dite_eq_left hK]
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Relative covariance operator norm
`M = max_{k ≠ l} ‖Σ_l^{1/2} Σ_k^{-1} Σ_l^{1/2}‖_op`, defaulting to `0` when `K ≤ 1`. -/
def covRatioOpNorm {p K : ℕ} (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hK : 2 ≤ K then
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2).sup'
      (distinctPairs_nonempty hK) fun q ↦
        ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖
  else 0

/-- Definitional unfolding of `covRatioOpNorm`. -/
lemma covRatioOpNorm_def {p K : ℕ} (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    covRatioOpNorm Sigma =
      if hK : 2 ≤ K then
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2).sup'
          (distinctPairs_nonempty hK) fun q ↦
            ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖
      else 0 := rfl

/-- Nonnegativity of `covRatioOpNorm`. -/
theorem covRatioOpNorm_nonneg {p K : ℕ} (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ covRatioOpNorm Sigma := by
  rw [covRatioOpNorm_def]
  split_ifs with hK
  · obtain ⟨q₀, hq₀⟩ := distinctPairs_nonempty hK
    exact (norm_nonneg _).trans (Finset.le_sup' (fun q : Fin K × Fin K ↦
      ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖) hq₀)
  · exact le_rfl

/-- Dual spectral shift `λ = p + (β / (4 * M)) * m * Δ^2`. -/
def chosenDualLambda (p : ℕ) (beta M m deltaSq : ℝ) : ℝ :=
  (p : ℝ) + (beta / (4 * M)) * m * deltaSq

/-- Definitional unfolding of `chosenDualLambda`. -/
lemma chosenDualLambda_def (p : ℕ) (beta M m deltaSq : ℝ) :
    chosenDualLambda p beta M m deltaSq = (p : ℝ) + (beta / (4 * M)) * m * deltaSq := rfl

/-- First SNR separation threshold `E₁` from `arXiv:2209.15097v1` (Appendix A.5.3). -/
def snrThresholdE1 (p n : ℕ) (delta beta eta M m nMin C4 : ℝ) : ℝ :=
  let Rn := ((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
    (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin)
  (4 * (1 + 2 * delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2)) *
    (M + √(M ^ 2 + ((1 - beta) ^ 2 / (1 + delta)) * ((p : ℝ) / (m * Real.log n)) + C4 * Rn))

/-- Definitional unfolding of `snrThresholdE1`. -/
lemma snrThresholdE1_def (p n : ℕ) (delta beta eta M m nMin C4 : ℝ) :
    snrThresholdE1 p n delta beta eta M m nMin C4 =
      let Rn := ((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
        (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin)
      (4 * (1 + 2 * delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2)) *
        (M + √(M ^ 2 + ((1 - beta) ^ 2 / (1 + delta)) * ((p : ℝ) / (m * Real.log n)) + C4 * Rn)) :=
  rfl

/-- Second SNR separation threshold `E₂` from `arXiv:2209.15097v1` (Appendix A.5.3). -/
def snrThresholdE2 (p n K : ℕ) (beta eta M m C5 C6 : ℝ) : ℝ :=
  (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * ((p : ℝ) / Real.log n + 1) +
    (C6 * (K : ℝ) ^ 2 * (1 - beta) / beta) *
      min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / m) *
          (1 + Real.log p / Real.log n) * ((p : ℝ) / Real.log n))
        (((M - 1) * M ^ 2 / beta) *
          (√((p : ℝ) ^ 3 / Real.log n) + √((p : ℝ) * Real.log n)) * ((n : ℝ) / √m))

/-- Definitional unfolding of `snrThresholdE2`. -/
lemma snrThresholdE2_def (p n K : ℕ) (beta eta M m C5 C6 : ℝ) :
    snrThresholdE2 p n K beta eta M m C5 C6 =
      (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * ((p : ℝ) / Real.log n + 1) +
        (C6 * (K : ℝ) ^ 2 * (1 - beta) / beta) *
          min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / m) *
              (1 + Real.log p / Real.log n) * ((p : ℝ) / Real.log n))
            (((M - 1) * M ^ 2 / beta) *
              (√((p : ℝ) ^ 3 / Real.log n) + √((p : ℝ) * Real.log n)) * ((n : ℝ) / √m)) :=
  rfl

/-- Residual fluctuation term `r_{k,l,l'}` (`lem:sepa1`) from `arXiv:2209.15097v1`. -/
def centerSepResidual {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (l' l : Fin K) : ℝ :=
  4 * √(Real.log ((n : ℝ) * K) / ((clusterFiber z l).card : ℝ)) *
      ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ +
    2 * (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) *
      √(2 * (p : ℝ) * Real.log ((n : ℝ) * K)) +
    4 * ((clusterFiber z l').card : ℝ)⁻¹ * Real.log ((n : ℝ) * K)

/-- Definitional unfolding of `centerSepResidual`. -/
lemma centerSepResidual_def {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (l' l : Fin K) :
    centerSepResidual z μ Sigma l' l =
      4 * √(Real.log ((n : ℝ) * K) / ((clusterFiber z l).card : ℝ)) *
          ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ +
        2 * (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) *
          √(2 * (p : ℝ) * Real.log ((n : ℝ) * K)) +
        4 * ((clusterFiber z l').card : ℝ)⁻¹ * Real.log ((n : ℝ) * K) := rfl

/-- Nonnegativity of `centerSepResidual` for `2 ≤ n` and `1 ≤ K`. -/
theorem centerSepResidual_nonneg {p n K : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K) (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (l' l : Fin K) :
    0 ≤ centerSepResidual z μ Sigma l' l := by
  have hlog : 0 ≤ Real.log ((n : ℝ) * K) := by
    apply Real.log_nonneg
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  rw [centerSepResidual_def]
  positivity

/-- `minHarmonicClusterSize z` is at most twice `minClusterSize z` for `2 ≤ K`. -/
theorem minHarmonicClusterSize_le_two_mul_minClusterSize {n K : ℕ} (hK : 2 ≤ K)
    (z : Fin n → Fin K) :
    minHarmonicClusterSize z ≤ 2 * minClusterSize z := by
  have hK0 : 0 < K := by omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hK0⟩, Finset.mem_univ _⟩
    fun k : Fin K ↦ ((clusterFiber z k).card : ℝ)
  have hmin_eq : minClusterSize z = ((clusterFiber z k).card : ℝ) := by
    rw [minClusterSize_def, dite_eq_left hK0, hk]
  have hex_l : ∃ l : Fin K, k ≠ l := by
    by_cases hk0 : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, hK0⟩, fun h ↦ hk0 (congrArg Fin.val h)⟩
  obtain ⟨l, hkl⟩ := hex_l
  have hle := minHarmonicClusterSize_le z hkl
  set a : ℝ := ((clusterFiber z k).card : ℝ)
  set b : ℝ := ((clusterFiber z l).card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  rw [hmin_eq]
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
  · rw [← hab0, div_zero] at hle; linarith
  · exact hle.trans ((div_le_iff₀ hab_pos).mpr (by nlinarith))

/-- Under `0 < delta ≤ 1` and `4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z`,
`16 ≤ minHarmonicClusterSize z`. -/
theorem sixteen_le_minHarmonicClusterSize {n K : ℕ} {delta : ℝ}
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1) {z : Fin n → Fin K}
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z) :
    16 ≤ minHarmonicClusterSize z := by
  refine le_trans ?_ hm
  rw [le_div_iff₀ (sq_pos_of_pos hdelta_pos)]
  have h1 : 0 ≤ 1 - delta := by linarith
  have h2 : 0 ≤ 1 + 3 * delta := by linarith
  nlinarith [mul_nonneg h1 h2]

/-- Under `2 ≤ K`, `0 < delta ≤ 1`, and
`4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z`, every cluster has size `≥ 8`. -/
theorem eight_le_card_clusterFiber {n K : ℕ} (hK : 2 ≤ K) {delta : ℝ}
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1) {z : Fin n → Fin K}
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z) (l : Fin K) :
    (8 : ℝ) ≤ ((clusterFiber z l).card : ℝ) := by
  have h16 := sixteen_le_minHarmonicClusterSize hdelta_pos hdelta_le hm
  have h2 := minHarmonicClusterSize_le_two_mul_minClusterSize hK z
  have hl := minClusterSize_le z l
  linarith

/-- If `2 ≤ K` and `0 < minHarmonicClusterSize z`, every cluster `clusterFiber z l` is nonempty. -/
theorem clusterFiber_nonempty_of_minHarmonicClusterSize_pos {n K : ℕ} (hK : 2 ≤ K)
    {z : Fin n → Fin K} (hm : 0 < minHarmonicClusterSize z) (l : Fin K) :
    (clusterFiber z l).Nonempty := by
  have h2 := minHarmonicClusterSize_le_two_mul_minClusterSize hK z
  have hl := minClusterSize_le z l
  have hpos : (0 : ℝ) < (clusterFiber z l).card := by linarith
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

/-- If `2 ≤ K` and every cluster is nonempty, `0 < minClusterSize z`. -/
theorem minClusterSize_pos_of_nonempty {n K : ℕ} (hK : 2 ≤ K) {z : Fin n → Fin K}
    (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty) :
    0 < minClusterSize z := by
  have hK0 : 0 < K := by omega
  rw [minClusterSize_def, dite_eq_left hK0]
  exact (Finset.lt_inf'_iff _).mpr fun m _ ↦ Nat.cast_pos.mpr (hne m).card_pos

/-- If `2 ≤ K` and every cluster is nonempty, `0 < minHarmonicClusterSize z`. -/
theorem minHarmonicClusterSize_pos_of_nonempty {n K : ℕ} (hK : 2 ≤ K) {z : Fin n → Fin K}
    (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty) :
    0 < minHarmonicClusterSize z := by
  rw [minHarmonicClusterSize_def, dite_eq_left hK]
  exact (Finset.lt_inf'_iff _).mpr fun q _ ↦ by
    have h1 : (0 : ℝ) < (clusterFiber z q.1).card := Nat.cast_pos.mpr (hne q.1).card_pos
    have h2 : (0 : ℝ) < (clusterFiber z q.2).card := Nat.cast_pos.mpr (hne q.2).card_pos
    positivity

/-- Under `0 < delta` and `4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z`,
`4 < minHarmonicClusterSize z` holds for every `delta > 0`. -/
theorem four_lt_minHarmonicClusterSize {n K : ℕ} {delta : ℝ}
    (hdelta_pos : 0 < delta) {z : Fin n → Fin K}
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z) :
    4 < minHarmonicClusterSize z := by
  refine lt_of_lt_of_le ?_ hm
  rw [lt_div_iff₀ (sq_pos_of_pos hdelta_pos)]
  nlinarith

/-- Under `2 ≤ K`, `0 < delta`, and `4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z`,
every cluster has size `≥ 3`. -/
theorem three_le_card_clusterFiber {n K : ℕ} (hK : 2 ≤ K) {delta : ℝ}
    (hdelta_pos : 0 < delta) {z : Fin n → Fin K}
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z) (l : Fin K) :
    (3 : ℝ) ≤ ((clusterFiber z l).card : ℝ) := by
  have h4 := four_lt_minHarmonicClusterSize hdelta_pos hm
  have h2 := minHarmonicClusterSize_le_two_mul_minClusterSize hK z
  have hl := minClusterSize_le z l
  have hgt : 2 < (clusterFiber z l).card := by
    exact_mod_cast (by linarith : (2 : ℝ) < ((clusterFiber z l).card : ℝ))
  exact_mod_cast (by omega : 3 ≤ (clusterFiber z l).card)

/-- For `2 ≤ K`, `minHarmonicClusterSize z ≤ (n : ℝ) / K`. -/
theorem minHarmonicClusterSize_le_div_card {n K : ℕ} (hK : 2 ≤ K) (z : Fin n → Fin K) :
    minHarmonicClusterSize z ≤ (n : ℝ) / K := by
  set m := minHarmonicClusterSize z
  set c : Fin K → ℝ := fun k ↦ ((clusterFiber z k).card : ℝ)
  have hsum_c : ∑ k : Fin K, c k = n := by
    simp only [c, ← Nat.cast_sum, (isLabelPartition_fiber z).card_sum]
  have hpair : ∀ k l : Fin K, k ≠ l → m ≤ (c k + c l) / 2 := fun k l hkl ↦ by
    have hle := minHarmonicClusterSize_le z hkl
    have hck : 0 ≤ c k := Nat.cast_nonneg _
    have hcl : 0 ≤ c l := Nat.cast_nonneg _
    rcases (add_nonneg hck hcl).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero] at hle; linarith
    · exact hle.trans ((div_le_div_iff₀ hpos zero_lt_two).mpr
        (by nlinarith [sq_nonneg (c k - c l)]))
  have hrow : ∀ k : Fin K, ((K : ℝ) - 1) * m ≤
      (1 / 2 : ℝ) * (((K : ℝ) - 2) * c k + n) := fun k ↦ by
    have hcard_er : ((Finset.univ.erase k : Finset (Fin K)).card : ℝ) = (K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_er : ∑ l ∈ Finset.univ.erase k, c l = (n : ℝ) - c k := by
      have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)
      linarith
    calc ((K : ℝ) - 1) * m
        = ∑ _l ∈ Finset.univ.erase k, m := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er]
      _ ≤ ∑ l ∈ Finset.univ.erase k, (c k + c l) / 2 :=
          Finset.sum_le_sum fun l hl ↦ hpair k l (Finset.ne_of_mem_erase hl).symm
      _ = (1 / 2 : ℝ) * (((K : ℝ) - 2) * c k + n) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, hcard_er, hsum_er]; ring
  have htot : (K : ℝ) * (((K : ℝ) - 1) * m) ≤ ((K : ℝ) - 1) * n := by
    calc (K : ℝ) * (((K : ℝ) - 1) * m)
        = ∑ _k : Fin K, ((K : ℝ) - 1) * m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin K, (1 / 2 : ℝ) * (((K : ℝ) - 2) * c k + n) :=
          Finset.sum_le_sum fun k _ ↦ hrow k
      _ = ((K : ℝ) - 1) * n := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [le_div_iff₀ hK_pos]
  nlinarith

end SeparationDefinitions

/-! ### 2. Relative Covariance Operator-Norm and Spectral KL-Ratio Estimates -/

section OperatorNormEstimates

private lemma posDef_sqrt_mul_inv_mul_sqrt_cs {p : ℕ}
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂).PosDef := by
  have hR₂_unit : IsUnit (CFC.sqrt S₂) := hS₂.isStrictlyPositive.isUnit_cfcSqrt S₂
  have hR₂_star : star (CFC.sqrt S₂) = CFC.sqrt S₂ := (CFC.sqrt_nonneg S₂).star_eq
  nth_rewrite 1 [← hR₂_star]
  exact hR₂_unit.posDef_star_left_conjugate_iff.mpr hS₁.inv

private lemma inv_sqrt_mul_self_mul_inv_sqrt_charpoly {p : ℕ}
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂).charpoly =
      ((CFC.sqrt S₁)⁻¹ * S₂ * (CFC.sqrt S₁)⁻¹).charpoly := by
  have hS₁_sq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hS₂_sq : CFC.sqrt S₂ * CFC.sqrt S₂ = S₂ := CFC.sqrt_mul_sqrt_self S₂ hS₂.posSemidef.nonneg
  have hS₁_inv : S₁⁻¹ = (CFC.sqrt S₁)⁻¹ * (CFC.sqrt S₁)⁻¹ := by
    conv_lhs => rw [← hS₁_sq]
    exact Matrix.mul_inv_rev (CFC.sqrt S₁) (CFC.sqrt S₁)
  have h1 : CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ =
      (CFC.sqrt S₂ * (CFC.sqrt S₁)⁻¹) * ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₂) := by
    rw [hS₁_inv]; simp only [Matrix.mul_assoc]
  have h2 : (CFC.sqrt S₁)⁻¹ * S₂ * (CFC.sqrt S₁)⁻¹ =
      ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₂) * (CFC.sqrt S₂ * (CFC.sqrt S₁)⁻¹) := by
    conv_lhs => rw [← hS₂_sq]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.charpoly_mul_comm]

private lemma exists_eigenvalue_inv_eq {p : ℕ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (j : Fin p) :
    ∃ r : Fin p, ((posDef_sqrt_mul_inv_mul_sqrt_cs hS₁ hS₂).isHermitian.eigenvalues j)⁻¹ =
      (posDef_sqrt_mul_inv_mul_sqrt_cs hS₂ hS₁).isHermitian.eigenvalues r := by
  have hH12 := posDef_sqrt_mul_inv_mul_sqrt_cs hS₁ hS₂
  have hH21 := posDef_sqrt_mul_inv_mul_sqrt_cs hS₂ hS₁
  have hchar : (CFC.sqrt S₁ * S₂⁻¹ * CFC.sqrt S₁).charpoly =
      (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂)⁻¹.charpoly := by
    have hS₁_det : IsUnit S₁.det := isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'
    have hR₂_det : IsUnit (CFC.sqrt S₂).det := by
      refine isUnit_iff_ne_zero.mpr ?_
      have hmul : (CFC.sqrt S₂).det * (CFC.sqrt S₂).det = S₂.det := by
        rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self _ hS₂.posSemidef.nonneg]
      exact left_ne_zero_of_mul (hmul ▸ hS₂.det_pos.ne')
    have hinv_eq : (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂)⁻¹ =
        (CFC.sqrt S₂)⁻¹ * S₁ * (CFC.sqrt S₂)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂) *
            ((CFC.sqrt S₂)⁻¹ * S₁ * (CFC.sqrt S₂)⁻¹)
          = CFC.sqrt S₂ * S₁⁻¹ * (CFC.sqrt S₂ * (CFC.sqrt S₂)⁻¹) *
              (S₁ * (CFC.sqrt S₂)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt S₂ * (S₁⁻¹ * S₁) * (CFC.sqrt S₂)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hR₂_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hS₁_det, Matrix.mul_one,
              Matrix.mul_nonsing_inv _ hR₂_det]
    rw [hinv_eq]
    exact inv_sqrt_mul_self_mul_inv_sqrt_charpoly hS₂ hS₁
  let U : Matrix (Fin p) (Fin p) ℝ :=
    (hH12.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH12.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH12.isHermitian.eigenvectorUnitary
  have hH_eq : CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ =
      U * Matrix.diagonal hH12.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH12.isHermitian.spectral_theorem
  have hinv_diag : (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂)⁻¹ =
      U * Matrix.diagonal (fun r ↦ (hH12.isHermitian.eigenvalues r)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [congrArg ((U * Matrix.diagonal (fun r ↦ (hH12.isHermitian.eigenvalues r)⁻¹) *
      Uᴴ) * ·) hH_eq]
    calc (U * Matrix.diagonal (fun r ↦ (hH12.isHermitian.eigenvalues r)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal hH12.isHermitian.eigenvalues * Uᴴ)
        = U * (Matrix.diagonal (fun r ↦ (hH12.isHermitian.eigenvalues r)⁻¹) * (Uᴴ * U) *
            Matrix.diagonal hH12.isHermitian.eigenvalues) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal fun r ↦
            (hH12.isHermitian.eigenvalues r)⁻¹ * hH12.isHermitian.eigenvalues r) * Uᴴ := by
          rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          have hone : Matrix.diagonal (fun r ↦
              (hH12.isHermitian.eigenvalues r)⁻¹ * hH12.isHermitian.eigenvalues r) = 1 := by
            ext r s; by_cases hrs : r = s
            · subst hrs; simp [(hH12.eigenvalues_pos r).ne']
            · simp [hrs]
          rw [hone, Matrix.mul_one, hUU]
  have hcp_diag : (CFC.sqrt S₁ * S₂⁻¹ * CFC.sqrt S₁).charpoly =
      (Matrix.diagonal (fun r ↦ (hH12.isHermitian.eigenvalues r)⁻¹)).charpoly := by
    rw [hchar, hinv_diag, Matrix.charpoly_mul_comm (U * Matrix.diagonal _) Uᴴ,
      ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
  have hmem_root : Polynomial.IsRoot
      (CFC.sqrt S₁ * S₂⁻¹ * CFC.sqrt S₁).charpoly
      (hH12.isHermitian.eigenvalues j)⁻¹ := by
    rw [hcp_diag, Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [hH21.isHermitian.charpoly_eq] at hmem_root
  simp only [Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero] at hmem_root
  exact hmem_root

/-- For `2 ≤ K`, `0 < p`, and positive-definite `Sigma`, `1 ≤ covRatioOpNorm Sigma`. -/
theorem one_le_covRatioOpNorm {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef) :
    1 ≤ covRatioOpNorm Sigma := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let l₀ : Fin K := ⟨1, by omega⟩
  have hkl : k₀ ≠ l₀ := by simp [Fin.ext_iff, k₀, l₀]
  have hH12 := posDef_sqrt_mul_inv_mul_sqrt_cs (hSigma k₀) (hSigma l₀)
  have hH21 := posDef_sqrt_mul_inv_mul_sqrt_cs (hSigma l₀) (hSigma k₀)
  let e₀ : Fin p := ⟨0, hp⟩
  have hpos12 : 0 < hH12.isHermitian.eigenvalues e₀ := hH12.eigenvalues_pos e₀
  have hle12 : hH12.isHermitian.eigenvalues e₀ ≤ covRatioOpNorm Sigma := by
    have hle_norm : hH12.isHermitian.eigenvalues e₀ ≤
        ‖CFC.sqrt (Sigma l₀) * (Sigma k₀)⁻¹ * CFC.sqrt (Sigma l₀)‖ :=
      (le_abs_self _).trans (hH12.isHermitian.abs_eigenvalues_le_l2_opNorm e₀)
    rw [covRatioOpNorm_def, dite_eq_left hK]
    have hmem : (k₀, l₀) ∈
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2) := by
      simp [hkl]
    exact hle_norm.trans (Finset.le_sup' (fun q : Fin K × Fin K ↦
      ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖) hmem)
  by_cases h1 : 1 ≤ hH12.isHermitian.eigenvalues e₀
  · exact h1.trans hle12
  · have hlt1 : hH12.isHermitian.eigenvalues e₀ < 1 := not_le.mp h1
    have hinv_gt : 1 < (hH12.isHermitian.eigenvalues e₀)⁻¹ := (one_lt_inv₀ hpos12).mpr hlt1
    obtain ⟨j, hj⟩ := exists_eigenvalue_inv_eq (hSigma k₀) (hSigma l₀) e₀
    have hinv_le : (hH12.isHermitian.eigenvalues e₀)⁻¹ ≤
        ‖CFC.sqrt (Sigma k₀) * (Sigma l₀)⁻¹ * CFC.sqrt (Sigma k₀)‖ := by
      rw [hj]; exact (le_abs_self _).trans (hH21.isHermitian.abs_eigenvalues_le_l2_opNorm j)
    rw [covRatioOpNorm_def, dite_eq_left hK]
    have hmem : (l₀, k₀) ∈
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2) := by
      simp [hkl.symm]
    exact hinv_gt.le.trans (hinv_le.trans (Finset.le_sup' (fun q : Fin K × Fin K ↦
      ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖) hmem))

/-- For `2 ≤ K`, `0 < p`, and positive-definite `Sigma`, every pair `(a, b) : Fin K × Fin K`
satisfies `‖CFC.sqrt (Sigma b) * (Sigma a)⁻¹ * CFC.sqrt (Sigma b)‖ ≤ covRatioOpNorm Sigma`. -/
theorem opNorm_sqrt_mul_inv_mul_sqrt_le {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (a b : Fin K) :
    ‖CFC.sqrt (Sigma b) * (Sigma a)⁻¹ * CFC.sqrt (Sigma b)‖ ≤ covRatioOpNorm Sigma := by
  rcases eq_or_ne a b with rfl | hab
  · rw [sqrt_mul_inv_mul_sqrt_self (hSigma a)]
    exact Matrix.l2_opNorm_one_le.trans (one_le_covRatioOpNorm hp hK hSigma)
  · rw [covRatioOpNorm_def, dite_eq_left hK]
    have hmem : (a, b) ∈
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter fun q ↦ q.1 ≠ q.2) := by
      simp [hab]
    exact Finset.le_sup' (fun q : Fin K × Fin K ↦
      ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖) hmem

private lemma charpoly_sub_one_root_add_one {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.IsHermitian) {μ : ℝ} (hμ : Polynomial.IsRoot (H - 1).charpoly μ) :
    ∃ j : Fin p, 1 + μ = hH.eigenvalues j := by
  let U : Matrix (Fin p) (Fin p) ℝ :=
    (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH_eq : H = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hsub_eq : H - 1 = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - 1) * Uᴴ := by
    conv_lhs => rw [hH_eq, ← hUU]
    have hdiag : Matrix.diagonal (fun i ↦ hH.eigenvalues i - 1) =
        Matrix.diagonal hH.eigenvalues - 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hsub_eq, Matrix.charpoly_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc, hU'U,
    Matrix.one_mul, Matrix.charpoly_diagonal] at hμ
  simp only [Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero] at hμ
  obtain ⟨j, hj⟩ := hμ
  exact ⟨j, by linarith⟩

/-- For `2 ≤ K`, `0 < p`, and positive-definite `Sigma`, every pair `(a, b) : Fin K × Fin K`
satisfies `‖relCovDiff (Sigma a) (Sigma b)‖ ≤ covRatioOpNorm Sigma - 1`. -/
theorem opNorm_relCovDiff_le {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (a b : Fin K) :
    ‖relCovDiff (Sigma a) (Sigma b)‖ ≤ covRatioOpNorm Sigma - 1 := by
  have hB : (relCovDiff (Sigma a) (Sigma b)).IsHermitian := isHermitian_relCovDiff (hSigma a)
  rw [hB.l2_opNorm_eq_norm_eigenvalues]
  set M := covRatioOpNorm Sigma
  have hM1 : 1 ≤ M := one_le_covRatioOpNorm hp hK hSigma
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hM1)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hH12 := posDef_sqrt_mul_inv_mul_sqrt_cs (hSigma a) (hSigma b)
  have hH21 := posDef_sqrt_mul_inv_mul_sqrt_cs (hSigma b) (hSigma a)
  have hrootB : Polynomial.IsRoot (relCovDiff (Sigma a) (Sigma b)).charpoly (hB.eigenvalues i) := by
    rw [hB.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨j, hj⟩ := charpoly_sub_one_root_add_one hH12.isHermitian hrootB
  have hj_pos : 0 < hH12.isHermitian.eigenvalues j := hH12.eigenvalues_pos j
  have hj_le : hH12.isHermitian.eigenvalues j ≤ M :=
    ((le_abs_self _).trans (hH12.isHermitian.abs_eigenvalues_le_l2_opNorm j)).trans
      (opNorm_sqrt_mul_inv_mul_sqrt_le hp hK hSigma a b)
  obtain ⟨r, hr⟩ := exists_eigenvalue_inv_eq (hSigma a) (hSigma b) j
  have hinv_le : (hH12.isHermitian.eigenvalues j)⁻¹ ≤ M := by
    rw [hr]
    exact ((le_abs_self _).trans (hH21.isHermitian.abs_eigenvalues_le_l2_opNorm r)).trans
      (opNorm_sqrt_mul_inv_mul_sqrt_le hp hK hSigma b a)
  have hMinv_le : M⁻¹ ≤ hH12.isHermitian.eigenvalues j := by
    rw [inv_le_comm₀ hMpos hj_pos]; exact hinv_le
  have h1_sub_Minv : 1 - M⁻¹ ≤ M - 1 := by
    have hmul : 1 - M⁻¹ ≤ (M - 1) * 1 := by
      rw [show (1 : ℝ) - M⁻¹ = (M - 1) * M⁻¹ by field_simp [hMpos.ne']]
      exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hM1) (sub_nonneg.mpr hM1)
    linarith
  constructor <;> linarith

private lemma sub_log_one_add_le_two_mul_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - Real.log (1 + x) ≤ 2 * x ^ 2 := by
  have hx_ge : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have h1x_pos : 0 < 1 + x := by linarith
  have hlog_inv : -Real.log (1 + x) ≤ (1 + x)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  have hdiv : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by
    field_simp [h1x_pos.ne']; ring
  have hdiv_le : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1x_pos]
    nlinarith [sq_nonneg x]
  linarith

/-- When `‖relCovDiff S₁ S₂‖ ≤ 1 / 2` and `0 < p`,
`klDivEigRatio S₁ S₂ ≤ 2 * ‖relCovDiff S₁ S₂‖`. -/
theorem klDivEigRatio_le_two_mul_opNorm {p : ℕ} (hp : 0 < p)
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef)
    (hnorm : ‖relCovDiff S₁ S₂‖ ≤ 1 / 2) :
    klDivEigRatio S₁ S₂ ≤ 2 * ‖relCovDiff S₁ S₂‖ := by
  have hB : (relCovDiff S₁ S₂).IsHermitian := isHermitian_relCovDiff hS₁
  set m := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ |hB.eigenvalues i|
  have hm_eq : ‖relCovDiff S₁ S₂‖ = m := by
    rw [hB.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |hB.eigenvalues i|) (Finset.mem_univ ⟨0, hp⟩)))).mpr fun i ↦ ?_)
      (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm hB.eigenvalues i
  have hkl : klDivEigRatio S₁ S₂ = if m = 0 then 0 else
      (∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))) / ((p : ℝ) * m) := by
    rw [klDivEigRatio_def]
    change (if h : (relCovDiff S₁ S₂).IsHermitian then _ else 0) = _
    rw [dite_eq_left hB, dite_eq_left hp]
    rfl
  rw [hm_eq, hkl]
  by_cases hm0 : m = 0
  · rw [ite_eq_left hm0, hm0, mul_zero]
  · rw [ite_eq_right hm0]
    have hm_pos : 0 < m := lt_of_le_of_ne (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |hB.eigenvalues i|) (Finset.mem_univ ⟨0, hp⟩))) (Ne.symm hm0)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [div_le_iff₀ (mul_pos hp_pos hm_pos)]
    calc ∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))
        ≤ ∑ _i : Fin p, 2 * m ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi_le : |hB.eigenvalues i| ≤ m :=
            Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)
          have hi_half : |hB.eigenvalues i| ≤ 1 / 2 := hi_le.trans (hm_eq ▸ hnorm)
          have hsq : hB.eigenvalues i ^ 2 ≤ m ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi_le 2
          linarith [sub_log_one_add_le_two_mul_sq hi_half]
      _ = 2 * m * ((p : ℝ) * m) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Under `2 ≤ K`, `0 < p`, and `min_{k ≠ l} klDivEigRatio (Sigma k) (Sigma l) ≥ C3 > 0`,
`min (1 / 2) (C3 / 2) ≤ covRatioOpNorm Sigma - 1`. -/
theorem min_half_le_covRatioOpNorm_sub_one {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {C3 : ℝ} (hsep : ∀ k l : Fin K, k ≠ l → C3 ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    min (1 / 2 : ℝ) (C3 / 2) ≤ covRatioOpNorm Sigma - 1 := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let l₀ : Fin K := ⟨1, by omega⟩
  have hkl : k₀ ≠ l₀ := by simp [Fin.ext_iff, k₀, l₀]
  have hop := opNorm_relCovDiff_le hp hK hSigma k₀ l₀
  by_cases hle : ‖relCovDiff (Sigma k₀) (Sigma l₀)‖ ≤ 1 / 2
  · have hkl_le := klDivEigRatio_le_two_mul_opNorm hp (hSigma k₀) hle
    have hC3 := hsep k₀ l₀ hkl
    exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith [not_le.mp hle])

private lemma eigenvalues_relCovDiff_bounds {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (a b : Fin K) (i : Fin p) :
    (covRatioOpNorm Sigma)⁻¹ - 1 ≤
        (isHermitian_relCovDiff (Sigma_l := Sigma b) (hSigma a)).eigenvalues i ∧
      (isHermitian_relCovDiff (Sigma_l := Sigma b) (hSigma a)).eigenvalues i ≤
        covRatioOpNorm Sigma - 1 := by
  have hB := isHermitian_relCovDiff (Sigma_l := Sigma b) (hSigma a)
  set M := covRatioOpNorm Sigma
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_covRatioOpNorm hp hK hSigma)
  have hH12 := posDef_sqrt_mul_inv_mul_sqrt_cs (hSigma a) (hSigma b)
  have hH21 := posDef_sqrt_mul_inv_mul_sqrt_cs (hSigma b) (hSigma a)
  have hrootB : Polynomial.IsRoot (relCovDiff (Sigma a) (Sigma b)).charpoly (hB.eigenvalues i) := by
    rw [hB.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨j, hj⟩ := charpoly_sub_one_root_add_one hH12.isHermitian hrootB
  have hj_pos : 0 < hH12.isHermitian.eigenvalues j := hH12.eigenvalues_pos j
  have hj_le : hH12.isHermitian.eigenvalues j ≤ M :=
    ((le_abs_self _).trans (hH12.isHermitian.abs_eigenvalues_le_l2_opNorm j)).trans
      (opNorm_sqrt_mul_inv_mul_sqrt_le hp hK hSigma a b)
  obtain ⟨r, hr⟩ := exists_eigenvalue_inv_eq (hSigma a) (hSigma b) j
  have hinv_le : (hH12.isHermitian.eigenvalues j)⁻¹ ≤ M := by
    rw [hr]
    exact ((le_abs_self _).trans (hH21.isHermitian.abs_eigenvalues_le_l2_opNorm r)).trans
      (opNorm_sqrt_mul_inv_mul_sqrt_le hp hK hSigma b a)
  have hMinv_le : M⁻¹ ≤ hH12.isHermitian.eigenvalues j := by
    rw [inv_le_comm₀ hMpos hj_pos]; exact hinv_le
  constructor <;> linarith

private lemma sub_log_one_add_le_twenty_four_div_twenty_five_abs {x : ℝ}
    (hx_lo : -(3 / 4 : ℝ) ≤ x) (hx_hi : x ≤ 3) :
    x - Real.log (1 + x) ≤ (24 / 25 : ℝ) * |x| := by
  have h1x_pos : 0 < 1 + x := by linarith
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · rw [abs_of_nonneg hx_nn]
    have hmul : (1 - x / 25) * (1 + x) ≥ 1 := by
      have hid : (1 - x / 25) * (1 + x) - 1 = x * (24 - x) / 25 := by ring
      have hpos : 0 ≤ x * (24 - x) / 25 := div_nonneg (mul_nonneg hx_nn (by linarith)) (by norm_num)
      linarith
    have hexp_neg : 1 - x / 25 ≤ Real.exp (-(x / 25)) := by
      linarith [Real.add_one_le_exp (-(x / 25))]
    have hexp_le : Real.exp (x / 25) ≤ 1 + x := by
      have h1y_pos : 0 < 1 - x / 25 := by linarith
      have hinv : (1 + x)⁻¹ ≤ (Real.exp (x / 25))⁻¹ := by
        rw [← Real.exp_neg]
        exact ((inv_le_iff_one_le_mul₀ h1x_pos).mpr (by linarith [hmul])).trans hexp_neg
      exact (inv_le_inv₀ h1x_pos (Real.exp_pos _)).mp hinv
    have hlog : x / 25 ≤ Real.log (1 + x) := (Real.le_log_iff_exp_le h1x_pos).mpr hexp_le
    linarith
  · rw [abs_of_neg hx_neg]
    set u : ℝ := -x
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have hu_le : u ≤ 3 / 4 := by dsimp [u]; linarith
    set a : ℝ := 49 / 25
    have hpoly : 1 ≤ (1 - u) * ∑ i ∈ Finset.range 5, (a * u) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one]
      norm_num [Nat.factorial]
      set c0 : ℝ := a - 1
      set c1 : ℝ := a ^ 2 / 2 - a
      set c2 : ℝ := a ^ 3 / 6 - a ^ 2 / 2
      set c3 : ℝ := a ^ 4 / 24 - a ^ 3 / 6
      set c4 : ℝ := -(a ^ 4 / 24)
      have hc1 : c1 ≤ 0 := by norm_num [c1, a]
      have hc2 : c2 ≤ 0 := by norm_num [c2, a]
      have hc3 : c3 ≤ 0 := by norm_num [c3, a]
      have hc4 : c4 ≤ 0 := by norm_num [c4, a]
      have hq1 : (3 / 4 : ℝ) * c1 ≤ c1 * u := by nlinarith
      have hq2 : (9 / 16 : ℝ) * c2 ≤ c2 * u ^ 2 := by
        have : u ^ 2 ≤ (9 / 16 : ℝ) := by nlinarith
        nlinarith
      have hq3 : (27 / 64 : ℝ) * c3 ≤ c3 * u ^ 3 := by
        have : u ^ 3 ≤ (27 / 64 : ℝ) := by
          have h2 : u ^ 2 ≤ 9 / 16 := by nlinarith
          nlinarith
        nlinarith
      have hq4 : (81 / 256 : ℝ) * c4 ≤ c4 * u ^ 4 := by
        have : u ^ 4 ≤ (81 / 256 : ℝ) := by
          have h2 : u ^ 2 ≤ 9 / 16 := by nlinarith
          nlinarith
        nlinarith
      have hq_val : 0 ≤ c0 + (3 / 4 : ℝ) * c1 + (9 / 16 : ℝ) * c2 +
          (27 / 64 : ℝ) * c3 + (81 / 256 : ℝ) * c4 := by
        norm_num [c0, c1, c2, c3, c4, a]
      have hq_pos : 0 ≤ c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 :=
        hq_val.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hq1) hq2) hq3) hq4)
      have hid : (1 - u) * (1 + a * u + (a * u) ^ 2 / 2 + (a * u) ^ 3 / 6 +
          (a * u) ^ 4 / 24) - 1 =
          u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) := by
        dsimp only [c0, c1, c2, c3, c4]; ring
      nlinarith [mul_nonneg hu_nn hq_pos]
    have hexp_ge := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * u) 5
    have hmul_exp : 1 ≤ (1 - u) * Real.exp (a * u) :=
      hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
    have h1u_eq : 1 - u = 1 + x := by dsimp [u]; ring
    have hexp_le : Real.exp (-(a * u)) ≤ 1 + x := by
      rw [Real.exp_neg, ← h1u_eq]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have hlog : -(a * u) ≤ Real.log (1 + x) := (Real.le_log_iff_exp_le h1x_pos).mpr hexp_le
    dsimp [a, u] at hlog
    linarith

/-- Under `2 ≤ K`, `0 < p`, and `∀ k ≠ l, 49 / 50 ≤ klDivEigRatio (Sigma k) (Sigma l)`,
`4 ≤ covRatioOpNorm Sigma`. -/
theorem four_le_covRatioOpNorm_of_klDivEigRatio_ge {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l → (49 / 50 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    (4 : ℝ) ≤ covRatioOpNorm Sigma := by
  by_contra! hlt
  let k₀ : Fin K := ⟨0, by omega⟩
  let l₀ : Fin K := ⟨1, by omega⟩
  have hkl : k₀ ≠ l₀ := by simp [Fin.ext_iff, k₀, l₀]
  have hB : (relCovDiff (Sigma k₀) (Sigma l₀)).IsHermitian :=
    isHermitian_relCovDiff (hSigma k₀)
  set M := covRatioOpNorm Sigma
  have hM1 : 1 ≤ M := one_le_covRatioOpNorm hp hK hSigma
  have hMinv : (1 / 4 : ℝ) ≤ M⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) (by linarith)]; exact hlt.le
  set m := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ |hB.eigenvalues i|
  have hkl_val : klDivEigRatio (Sigma k₀) (Sigma l₀) = if m = 0 then 0 else
      (∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))) / ((p : ℝ) * m) := by
    rw [klDivEigRatio_def]
    change (if h : (relCovDiff (Sigma k₀) (Sigma l₀)).IsHermitian then _ else 0) = _
    rw [dite_eq_left hB, dite_eq_left hp]
    rfl
  have hsep0 : (49 / 50 : ℝ) ≤ klDivEigRatio (Sigma k₀) (Sigma l₀) := hsep k₀ l₀ hkl
  rw [hkl_val] at hsep0
  by_cases hm0 : m = 0
  · rw [ite_eq_left hm0] at hsep0; norm_num at hsep0
  · rw [ite_eq_right hm0] at hsep0
    have hm_pos : 0 < m := lt_of_le_of_ne (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |hB.eigenvalues i|) (Finset.mem_univ ⟨0, hp⟩))) (Ne.symm hm0)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hsum_le : ∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i)) ≤
        (24 / 25 : ℝ) * ((p : ℝ) * m) := by
      calc ∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))
          ≤ ∑ _i : Fin p, (24 / 25 : ℝ) * m := Finset.sum_le_sum fun i _ ↦ by
            have hbd := eigenvalues_relCovDiff_bounds hp hK hSigma k₀ l₀ i
            have hterm := sub_log_one_add_le_twenty_four_div_twenty_five_abs
              (by linarith : -(3 / 4 : ℝ) ≤ hB.eigenvalues i) (by linarith : hB.eigenvalues i ≤ 3)
            have hi_le : |hB.eigenvalues i| ≤ m :=
              Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)
            nlinarith
        _ = (24 / 25 : ℝ) * ((p : ℝ) * m) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hdiv_le : (∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))) /
        ((p : ℝ) * m) ≤ 24 / 25 :=
      (div_le_iff₀ (mul_pos hp_pos hm_pos)).mpr hsum_le
    linarith

/-- Squared Euclidean norm under `(CFC.sqrt S)⁻¹` equals `mahalanobisInner S⁻¹`. -/
theorem norm_sq_inv_sqrt_toEuclideanLin {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(CFC.sqrt S)⁻¹.toEuclideanLin v‖ ^ 2 = mahalanobisInner S⁻¹ v v := by
  have hR_H : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hS_inv : S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    exact Matrix.mul_inv_rev (CFC.sqrt S) (CFC.sqrt S)
  rw [← real_inner_self_eq_norm_sq, mahalanobisInner_apply, hS_inv]
  nth_rewrite 1 [← hR_H]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Operator-norm bound `‖CFC.sqrt (Sigma b) * (CFC.sqrt (Sigma a))⁻¹‖ ≤ √(covRatioOpNorm Sigma)`
for `2 ≤ K` and positive-definite `Sigma`. -/
theorem opNorm_sqrt_mul_inv_sqrt_le {p K : ℕ} (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (a b : Fin K) :
    ‖CFC.sqrt (Sigma b) * (CFC.sqrt (Sigma a))⁻¹‖ ≤ √(covRatioOpNorm Sigma) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h0 : CFC.sqrt (Sigma b) * (CFC.sqrt (Sigma a))⁻¹ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact Real.sqrt_nonneg _
  · set A := CFC.sqrt (Sigma b) * (CFC.sqrt (Sigma a))⁻¹
    have hRa_T : (CFC.sqrt (Sigma a))ᵀ = CFC.sqrt (Sigma a) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma a))).isHermitian.eq]
    have hRb_T : (CFC.sqrt (Sigma b))ᵀ = CFC.sqrt (Sigma b) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma b))).isHermitian.eq]
    have hSa_inv : (Sigma a)⁻¹ = (CFC.sqrt (Sigma a))⁻¹ * (CFC.sqrt (Sigma a))⁻¹ := by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self (Sigma a) (hSigma a).posSemidef.nonneg]
      exact Matrix.mul_inv_rev _ _
    have hAA : A * star A = CFC.sqrt (Sigma b) * (Sigma a)⁻¹ * CFC.sqrt (Sigma b) := by
      simp only [A, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hRa_T, hRb_T, hSa_inv,
        Matrix.mul_assoc]
    have hsq : ‖A‖ ^ 2 ≤ covRatioOpNorm Sigma := by
      rw [sq, ← CStarRing.norm_self_mul_star, hAA]
      exact opNorm_sqrt_mul_inv_mul_sqrt_le hp hK hSigma a b
    exact Real.le_sqrt_of_sq_le hsq

private lemma norm_sq_inv_sqrt_le_covRatioOpNorm_mul {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (a k : Fin K) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(CFC.sqrt (Sigma a))⁻¹.toEuclideanLin v‖ ^ 2 ≤
      covRatioOpNorm Sigma * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin v‖ ^ 2 := by
  set u := (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin v
  have hmul : (CFC.sqrt (Sigma k)).det * (CFC.sqrt (Sigma k)).det = (Sigma k).det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self _ (hSigma k).posSemidef.nonneg]
  have hdet : IsUnit (CFC.sqrt (Sigma k)).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hmul ▸ (hSigma k).det_pos.ne'))
  have hv : (CFC.sqrt (Sigma k)).toEuclideanLin u = v := by
    simp only [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [norm_sq_inv_sqrt_toEuclideanLin (hSigma a) v, ← hv, mahalanobisInner_apply]
  have hinner := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (Sigma k) (Sigma a)⁻¹ u
  simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hinner
  rw [hinner]
  set H := CFC.sqrt (Sigma k) * (Sigma a)⁻¹ * CFC.sqrt (Sigma k)
  calc ⟪u, H.toEuclideanLin u⟫
      ≤ ‖u‖ * ‖H.toEuclideanLin u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖H‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec H u) (norm_nonneg u)
    _ = ‖H‖ * ‖u‖ ^ 2 := by ring
    _ ≤ covRatioOpNorm Sigma * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (opNorm_sqrt_mul_inv_mul_sqrt_le hp hK hSigma a k)
          (sq_nonneg _)

/-- Transfer of pairwise Mahalanobis centroid separation across an arbitrary reference cluster
`k : Fin K`. -/
theorem max_centroid_norm_sq_div_covRatioOpNorm_le {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (k l' l : Fin K) :
    max (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2) /
        covRatioOpNorm Sigma ≤
      ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 := by
  have hM_pos : 0 < covRatioOpNorm Sigma :=
    lt_of_lt_of_le zero_lt_one (one_le_covRatioOpNorm hp hK hSigma)
  rw [div_le_iff₀ hM_pos, mul_comm]
  exact max_le (norm_sq_inv_sqrt_le_covRatioOpNorm_mul hp hK hSigma l k (μ l - μ l'))
    (norm_sq_inv_sqrt_le_covRatioOpNorm_mul hp hK hSigma l' k (μ l - μ l'))

/-- Lower bound `centroidSepSq μ Sigma / covRatioOpNorm Sigma ≤
‖(CFC.sqrt (Sigma k))⁻¹ (μ l - μ l')‖ ^ 2` for every reference cluster `k : Fin K` and `l' ≠ l`. -/
theorem centroidSepSq_div_covRatioOpNorm_le {p K : ℕ} (hp : 0 < p) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (k : Fin K) {l' l : Fin K} (hll : l' ≠ l) :
    centroidSepSq μ Sigma / covRatioOpNorm Sigma ≤
      ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 := by
  have hM_nn : 0 ≤ covRatioOpNorm Sigma := covRatioOpNorm_nonneg Sigma
  have hle : centroidSepSq μ Sigma ≤
      max (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2) :=
    (centroidSepSq_le μ Sigma hll.symm).trans (le_max_left _ _)
  exact (div_le_div_of_nonneg_right hle hM_nn).trans
    (max_centroid_norm_sq_div_covRatioOpNorm_le hp hK hSigma μ k l' l)

end OperatorNormEstimates

/-! ### 3. Exact Signed Off-Diagonal Target Decomposition -/

section TargetDecomposition

/-- `Matrix.toEuclideanLin` commutes with `clusterSampleMean`. -/
lemma clusterSampleMean_toEuclideanLin {Ω ι : Type*} {p q : ℕ} (s : Finset ι)
    (A : Matrix (Fin q) (Fin p) ℝ) (Z : ι → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    clusterSampleMean s (fun i ω' ↦ A.toEuclideanLin (Z i ω')) ω =
      A.toEuclideanLin (clusterSampleMean s Z ω) := by
  simp only [clusterSampleMean_def, map_smul, map_sum]

private lemma sampleMean_gmmSample_eq {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) {m : Fin K}
    (hm : (clusterFiber z m).Nonempty) :
    sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) m =
      μ m + clusterSampleMean (clusterFiber z m)
        (fun i ω' ↦ (CFC.sqrt (Sigma m)).toEuclideanLin (Z i ω')) ω := by
  have hc_ne : ((clusterFiber z m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.card_ne_zero
  rw [sampleMean_apply, clusterSampleMean_def,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [gmmSample_apply, (mem_clusterFiber_iff z m i).mp hi]]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
    ← mul_smul, inv_mul_cancel₀ hc_ne, one_smul]

private lemma log_det_sub_log_det_add_trace_relCovDiff {p : ℕ}
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Real.log S₁.det - Real.log S₂.det + (relCovDiff S₁ S₂).trace =
      (p : ℝ) * ‖relCovDiff S₁ S₂‖ * klDivEigRatio S₁ S₂ := by
  have hB : (relCovDiff S₁ S₂).IsHermitian := isHermitian_relCovDiff hS₁
  have h1 : 1 + relCovDiff S₁ S₂ = 1 - (-1 : ℝ) • relCovDiff S₁ S₂ := by
    simp [sub_eq_add_neg]
  have h2 : 1 + relCovDiff S₁ S₂ = CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ := by
    rw [relCovDiff_def]; abel
  have hdet_eig : (1 + relCovDiff S₁ S₂).det = ∏ i : Fin p, (1 + hB.eigenvalues i) := by
    rw [h1, hB.det_one_sub_smul (-1)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [neg_mul]
  have hdet_cov : (1 + relCovDiff S₁ S₂).det = S₂.det * S₁.det⁻¹ := by
    rw [h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    calc (CFC.sqrt S₂).det * S₁.det⁻¹ * (CFC.sqrt S₂).det
        = ((CFC.sqrt S₂).det * (CFC.sqrt S₂).det) * S₁.det⁻¹ := by ring
      _ = (CFC.sqrt S₂ * CFC.sqrt S₂).det * S₁.det⁻¹ := by rw [Matrix.det_mul]
      _ = S₂.det * S₁.det⁻¹ := by rw [CFC.sqrt_mul_sqrt_self S₂ hS₂.posSemidef.nonneg]
  have hlog_cov : Real.log (S₂.det * S₁.det⁻¹) = Real.log S₂.det - Real.log S₁.det := by
    rw [Real.log_mul hS₂.det_pos.ne' (inv_ne_zero hS₁.det_pos.ne'), Real.log_inv]; ring
  have hlog_eig : Real.log (∏ i : Fin p, (1 + hB.eigenvalues i)) =
      ∑ i : Fin p, Real.log (1 + hB.eigenvalues i) :=
    Real.log_prod fun i _ ↦ (one_add_eigenvalue_relCovDiff_pos hS₁ hS₂ hB i).ne'
  have hlog : Real.log S₁.det - Real.log S₂.det =
      -∑ i : Fin p, Real.log (1 + hB.eigenvalues i) := by
    have heq : ∑ i : Fin p, Real.log (1 + hB.eigenvalues i) =
        Real.log S₂.det - Real.log S₁.det := by
      rw [← hlog_eig, ← hdet_eig, hdet_cov, hlog_cov]
    linarith
  rw [hlog, hB.trace_eq_sum_eigenvalues, ← sum_eigenvalues_sub_log_one_add_eq hB,
    Finset.sum_sub_distrib]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

private lemma avg_mahalanobis_sub_eq_pythagorean {p n K : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {l : Fin K} (hl : (G l).Nonempty) (j : Fin n) :
    ((G l).card : ℝ)⁻¹ * (∑ b ∈ G l, mahalanobisInner S⁻¹ (X j - X b) (X j - X b)) =
      mahalanobisInner S⁻¹ (sampleMean G X l - X j) (sampleMean G X l - X j) +
        ((G l).card : ℝ)⁻¹ *
          ∑ b ∈ G l, mahalanobisInner S⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l) := by
  have hinv : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hc_ne : ((G l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.card_ne_zero
  set m := sampleMean G X l
  have hterm : ∀ b ∈ G l, mahalanobisInner S⁻¹ (X j - X b) (X j - X b) =
      mahalanobisInner S⁻¹ (m - X j) (m - X j) +
        mahalanobisInner S⁻¹ (X b - m) (X b - m) +
        2 * mahalanobisInner S⁻¹ (m - X j) (X b - m) := fun b _ ↦ by
    have hsplit : X j - X b = -(m - X j) - (X b - m) := by abel
    rw [hsplit, mahalanobisInner_sub_self hinv (-(m - X j)) (X b - m),
      show -(m - X j) = (-1 : ℝ) • (m - X j) by simp,
      mahalanobisInner_smul_left, mahalanobisInner_smul_right, mahalanobisInner_smul_left]
    ring
  have hcross : ∑ b ∈ G l, mahalanobisInner S⁻¹ (m - X j) (X b - m) = 0 := by
    rw [← mahalanobisInner_sum_right, sum_sub_sampleMean G X hl, mahalanobisInner_zero_right]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross, mul_zero, add_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
  field_simp [hc_ne]

private lemma avg_inner_relCovDiff_sub_mean_eq {Ω : Type*} {p n : ℕ} {s : Finset (Fin n)}
    (hs : s.Nonempty) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsHermitian)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    (s.card : ℝ)⁻¹ *
        (∑ b ∈ s, ⟪Z b ω - clusterSampleMean s Z ω,
          B.toEuclideanLin (Z b ω - clusterSampleMean s Z ω)⟫) =
      (s.card : ℝ)⁻¹ * (∑ b ∈ s, ⟪Z b ω, B.toEuclideanLin (Z b ω)⟫) -
        ⟪clusterSampleMean s Z ω, B.toEuclideanLin (clusterSampleMean s Z ω)⟫ := by
  have hc_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  set Zbar := clusterSampleMean s Z ω
  have hsumZ : ∑ b ∈ s, Z b ω = (s.card : ℝ) • Zbar := by
    dsimp only [Zbar]; rw [clusterSampleMean_def, ← mul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hexp : ∀ b ∈ s, ⟪Z b ω - Zbar, B.toEuclideanLin (Z b ω - Zbar)⟫ =
      ⟪Z b ω, B.toEuclideanLin (Z b ω)⟫ - 2 * ⟪Z b ω, B.toEuclideanLin Zbar⟫ +
        ⟪Zbar, B.toEuclideanLin Zbar⟫ := fun b _ ↦ by
    have hcomm : ⟪Z b ω, B.toEuclideanLin Zbar⟫ = ⟪Zbar, B.toEuclideanLin (Z b ω)⟫ :=
      mahalanobisInner_comm hB (Z b ω) Zbar
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linarith
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, hsumZ, real_inner_smul_left, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
  field_simp [hc_ne]
  ring

/-- **Exact signed off-diagonal target decomposition**: for `l' ≠ l`, `j ∈ clusterFiber z l'`,
nonempty clusters, and positive-definite `Sigma`, `(2 / n_l) * blockTargetVec ... lam k l' l j`
cancels all `(Sigma l)⁻¹` centroid and sample-mean terms against `A_l - A_k`, leaving the pure
`(Sigma k)⁻¹` centroid signal `+‖(CFC.sqrt (Sigma k))⁻¹ (μ l - μ l')‖ ^ 2` plus centered linear,
cross, quadratic, and Wishart fluctuation terms and nonnegative KL-divergence shifts. -/
theorem blockTargetVec_gmmSample_eq {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty)
    (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (lam : ℝ) (ω : Ω)
    (k : Fin K) {l' l : Fin K} (hll : l' ≠ l) {j : Fin n} (hj : j ∈ clusterFiber z l') :
    let ε : Fin n → EuclideanSpace ℝ (Fin p) :=
      fun i ↦ (CFC.sqrt (Sigma (z i))).toEuclideanLin (Z i ω)
    let epsBar : Fin K → EuclideanSpace ℝ (Fin p) :=
      fun m ↦ clusterSampleMean (clusterFiber z m)
        (fun i ω' ↦ (CFC.sqrt (Sigma m)).toEuclideanLin (Z i ω')) ω
    let Zbar : Fin K → EuclideanSpace ℝ (Fin p) :=
      fun m ↦ clusterSampleMean (clusterFiber z m) Z ω
    (2 / ((clusterFiber z l).card : ℝ)) *
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j =
      -((((clusterFiber z l').card : ℝ)⁻¹ + ((clusterFiber z l).card : ℝ)⁻¹) * (lam - (p : ℝ))) +
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
        2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l'),
          (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l - ε j)⟫ +
        (2 * (⟪Zbar l', Z j ω⟫ - ((clusterFiber z l').card : ℝ)⁻¹ * (p : ℝ)) -
          (‖Zbar l'‖ ^ 2 - ((clusterFiber z l').card : ℝ)⁻¹ * (p : ℝ)) +
          (‖Zbar l‖ ^ 2 - ((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ))) -
        2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l),
          (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (ε j)⟫ +
        ((p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l')‖ * klDivEigRatio (Sigma k) (Sigma l') +
          (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l')).trace)) +
        ((p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) +
          (((clusterFiber z l).card : ℝ)⁻¹ *
              (∑ b ∈ clusterFiber z l,
                ⟪Z b ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z b ω)⟫) -
            (relCovDiff (Sigma k) (Sigma l)).trace)) := by
  intro ε epsBar Zbar
  set G := clusterFiber z
  set X := gmmSample z μ Sigma Z ω
  have hG : IsLabelPartition n K G := isLabelPartition_fiber z
  have hcl : ((G l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l).card_ne_zero
  have hcl' : ((G l').card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l').card_ne_zero
  have hzj : z j = l' := (mem_clusterFiber_iff z l' j).mp hj
  have hsim : ∀ (S : Matrix (Fin p) (Fin p) ℝ), S.PosDef → ∀ b : Fin n,
      laSimMatrix S X j b =
        -Real.log S.det - (1 / 2 : ℝ) * mahalanobisInner S⁻¹ (X j - X b) (X j - X b) :=
    fun S hS b ↦ by
      rw [laSimMatrix_apply, mahalanobisInner_sub_self hS.inv.isHermitian (X j) (X b)]; ring
  have hsumA : ∀ m : Fin K,
      (2 / ((G l).card : ℝ)) * (∑ b ∈ G l, laSimMatrix (Sigma m) X j b) =
        -2 * Real.log (Sigma m).det -
          mahalanobisInner (Sigma m)⁻¹ (sampleMean G X l - X j) (sampleMean G X l - X j) -
          ((G l).card : ℝ)⁻¹ *
            ∑ b ∈ G l,
              mahalanobisInner (Sigma m)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l) :=
    fun m ↦ by
      rw [Finset.sum_congr rfl fun b _ ↦ hsim (Sigma m) (hSigma m) b,
        Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul,
        ← Finset.mul_sum]
      have hpyth := avg_mahalanobis_sub_eq_pythagorean (hSigma m) G X (hne l) j
      have hrew : (2 / ((G l).card : ℝ)) *
          (((G l).card : ℝ) * -Real.log (Sigma m).det -
            (1 / 2 : ℝ) * ∑ b ∈ G l, mahalanobisInner (Sigma m)⁻¹ (X j - X b) (X j - X b)) =
          -2 * Real.log (Sigma m).det -
            ((G l).card : ℝ)⁻¹ *
              ∑ b ∈ G l, mahalanobisInner (Sigma m)⁻¹ (X j - X b) (X j - X b) := by
        field_simp [hcl]
      rw [hrew, hpyth]; ring
  have hoff : (2 / ((G l).card : ℝ)) *
      blockTargetVec G (fun m ↦ laSimMatrix (Sigma m) X) lam k l' l j =
      -((((G l').card : ℝ)⁻¹ + ((G l).card : ℝ)⁻¹) * lam) +
        (Real.log (Sigma k).det - Real.log (Sigma l').det) +
        (Real.log (Sigma k).det - Real.log (Sigma l).det) +
        mahalanobisInner (Sigma k)⁻¹ (sampleMean G X l - X j) (sampleMean G X l - X j) -
        mahalanobisInner (Sigma l')⁻¹ (sampleMean G X l' - X j) (sampleMean G X l' - X j) +
        ((G l).card : ℝ)⁻¹ *
          ∑ b ∈ G l,
            (mahalanobisInner (Sigma k)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l) -
              mahalanobisInner (Sigma l)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l)) := by
    rw [blockTargetVec_offDiag_eq G _ lam hll hj, mul_sub, mul_add, hsumA l, hsumA k,
      blockTargetVec_laSimMatrix_eq hG hne Sigma (fun m ↦ (hSigma m).isHermitian) X lam hll hj,
      Finset.sum_sub_distrib]
    field_simp [hcl, hcl']; ring
  have hm_self : ∀ (m : Fin K) (u : EuclideanSpace ℝ (Fin p)),
      mahalanobisInner (Sigma m)⁻¹ ((CFC.sqrt (Sigma m)).toEuclideanLin u)
        ((CFC.sqrt (Sigma m)).toEuclideanLin u) = ‖u‖ ^ 2 := fun m u ↦ by
    have hm_eq := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (Sigma m) (Sigma m)⁻¹ u
    simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      sqrt_mul_inv_mul_sqrt_self (hSigma m), Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq] at hm_eq
    rwa [mahalanobisInner_apply]
  have hquad_m : ∀ (m : Fin K) (u : EuclideanSpace ℝ (Fin p)),
      mahalanobisInner (Sigma k)⁻¹ ((CFC.sqrt (Sigma m)).toEuclideanLin u)
          ((CFC.sqrt (Sigma m)).toEuclideanLin u) -
        mahalanobisInner (Sigma m)⁻¹ ((CFC.sqrt (Sigma m)).toEuclideanLin u)
          ((CFC.sqrt (Sigma m)).toEuclideanLin u) =
        ⟪u, (relCovDiff (Sigma k) (Sigma m)).toEuclideanLin u⟫ := fun m u ↦ by
    have hk_eq := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (Sigma m) (Sigma k)⁻¹ u
    have hm_eq := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (Sigma m) (Sigma m)⁻¹ u
    simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      sqrt_mul_inv_mul_sqrt_self (hSigma m)] at hk_eq hm_eq
    rw [mahalanobisInner_apply, mahalanobisInner_apply, hk_eq, hm_eq, ← inner_sub_right,
      ← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin, ← relCovDiff_def]
  have hdev_l' : mahalanobisInner (Sigma l')⁻¹ (sampleMean G X l' - X j)
      (sampleMean G X l' - X j) = ‖Zbar l'‖ ^ 2 - 2 * ⟪Zbar l', Z j ω⟫ + ‖Z j ω‖ ^ 2 := by
    have hdiff : sampleMean G X l' - X j =
        (CFC.sqrt (Sigma l')).toEuclideanLin (Zbar l' - Z j ω) := by
      rw [sampleMean_gmmSample_eq z μ Sigma Z ω (hne l'), clusterSampleMean_toEuclideanLin]
      simp only [X, gmmSample_apply, hzj, map_sub]; abel
    rw [hdiff, hm_self l' (Zbar l' - Z j ω), norm_sub_sq_real]
  have hwithin_l : ((G l).card : ℝ)⁻¹ *
      (∑ b ∈ G l,
        (mahalanobisInner (Sigma k)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l) -
          mahalanobisInner (Sigma l)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l))) =
      ((G l).card : ℝ)⁻¹ *
          (∑ b ∈ G l, ⟪Z b ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z b ω)⟫) -
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l)‖ ^ 2 + ‖Zbar l‖ ^ 2 := by
    have hb_eq : ∀ b ∈ G l,
        mahalanobisInner (Sigma k)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l) -
          mahalanobisInner (Sigma l)⁻¹ (X b - sampleMean G X l) (X b - sampleMean G X l) =
        ⟪Z b ω - Zbar l,
          (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z b ω - Zbar l)⟫ := fun b hb ↦ by
      have hdiff : X b - sampleMean G X l =
          (CFC.sqrt (Sigma l)).toEuclideanLin (Z b ω - Zbar l) := by
        rw [sampleMean_gmmSample_eq z μ Sigma Z ω (hne l), clusterSampleMean_toEuclideanLin]
        simp only [X, gmmSample_apply, (mem_clusterFiber_iff z l b).mp hb, map_sub]; abel
      rw [hdiff, hquad_m l (Z b ω - Zbar l)]
    rw [Finset.sum_congr rfl hb_eq,
      avg_inner_relCovDiff_sub_mean_eq (hne l) (isHermitian_relCovDiff (hSigma k)) Z ω]
    have hZbar := hquad_m l (Zbar l)
    have heps : (CFC.sqrt (Sigma l)).toEuclideanLin (Zbar l) = epsBar l :=
      (clusterSampleMean_toEuclideanLin (G l) (CFC.sqrt (Sigma l)) Z ω).symm
    rw [hm_self l (Zbar l), heps, ← norm_sq_inv_sqrt_toEuclideanLin (hSigma k) (epsBar l)] at hZbar
    linarith
  have hsig_k : mahalanobisInner (Sigma k)⁻¹ (sampleMean G X l - X j) (sampleMean G X l - X j) =
      ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
        2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l'),
          (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l - ε j)⟫ +
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l)‖ ^ 2 -
        2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l),
          (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (ε j)⟫ +
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (ε j)‖ ^ 2 := by
    have hdiff : sampleMean G X l - X j = (μ l - μ l') + (epsBar l - ε j) := by
      rw [sampleMean_gmmSample_eq z μ Sigma Z ω (hne l)]
      simp only [X, gmmSample_apply, ε, hzj]; abel
    rw [← norm_sq_inv_sqrt_toEuclideanLin (hSigma k), hdiff, map_add, norm_add_sq_real,
      map_sub ((CFC.sqrt (Sigma k))⁻¹.toEuclideanLin) (epsBar l) (ε j),
      norm_sub_sq_real ((CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (epsBar l))]
    ring
  have heps_j : ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (ε j)‖ ^ 2 - ‖Z j ω‖ ^ 2 =
      ⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ := by
    have hj_quad := hquad_m l' (Z j ω)
    have hεj : (CFC.sqrt (Sigma l')).toEuclideanLin (Z j ω) = ε j := by simp [ε, hzj]
    rw [hm_self l' (Z j ω), hεj, ← norm_sq_inv_sqrt_toEuclideanLin (hSigma k) (ε j)] at hj_quad
    exact hj_quad
  have hlog_l' := log_det_sub_log_det_add_trace_relCovDiff (hSigma k) (hSigma l')
  have hlog_l := log_det_sub_log_det_add_trace_relCovDiff (hSigma k) (hSigma l)
  rw [hoff, hsig_k, hdev_l', hwithin_l]
  linarith

end TargetDecomposition

end Papers.arxiv_2209_15097

end
