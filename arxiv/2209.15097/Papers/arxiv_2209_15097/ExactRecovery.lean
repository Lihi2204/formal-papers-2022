module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.DualSlackPSD

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Main Exact Recovery Theorem for Likelihood Adjusted Semidefinite Programs

High-probability exact recovery guarantees (`thm:main_thm`) for the Likelihood Adjusted Semidefinite
Program (LA-SDP) and its Burer–Monteiro factorization under heterogeneous Gaussian mixture models
(Zhuang, Chen, Yang, `arXiv:2209.15097v2`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **`thm_main_thm_explicit` & `thm_main_thm_explicit_cubic`**: explicit-constant realizations of
   `thm:main_thm` (`C₁ = 500`, `C₃ = 99 / 100`, `C₄ = 10`, `C₅ = 100`, `C₆ = 100`, `C₇ = 28`) for
   all `0 < delta` under the sample-size exponent cap
   `(1 + delta) * log n ≤ min (p / 2000) (√n / 7)`, establishing both
   `Zhat = clusterLiftedMatrix (clusterFiber z)` and
   `∑ k, Zhat k = liftedPartitionMatrix (clusterFiber z)` with probability at least
   `1 - 16 * K ^ 2 * n ^ (-delta)` (and `1 - 28 * K ^ 3 * n ^ (-delta)`).
2. **`thm_main_thm`**: universal-constants existential formulation matching `MAIN.tex`
   (`\label{thm:main_thm}`) for all `0 < delta` with the repaired exponent cap
   `(1 + delta) * log n ≤ min (p / 2000) (√n / 7)`.
3. **`thm_main_thm_of_delta_le_four`**: corollary for `0 < delta ≤ 4` and `C₃ = 19999 / 20000`
   deriving the exponent cap automatically from `(H5)` with no extra hypothesis beyond `(H1)–(H5)`.
4. **`bm_exact_recovery_on_goodEvent`, `thm_main_thm_bm`, & `thm_main_thm_bm_of_delta_le_four`**:
   Burer–Monteiro exact recovery corollaries (`eqn:kmeans_asdp_BM`) via
   `bm_exact_recovery_of_lasdp`.

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 574–592)
  and Appendix A.5.3 (lines 1127–1309): `thm_main_thm_explicit`, `thm_main_thm_explicit_cubic`,
  `thm_main_thm`, `thm_main_thm_of_delta_le_four`.
- `MAIN.tex`, Section 4 (`\label{eqn:kmeans_asdp_BM}`, lines
  796–802): `bm_exact_recovery_on_goodEvent`, `thm_main_thm_bm`,
  `thm_main_thm_bm_of_delta_le_four`.

## Scope and formalization notes

- For arbitrary `0 < delta`, `(H1)–(H5)` alone do not prevent failure as `delta` and `M` grow for
  fixed `(p, n)`; hence the repaired `thm:main_thm` formulations include
  `(1 + delta) * log n ≤ min (p / 2000) (√n / 7)` (or `delta ≤ 4` with `C₃ = 19999 / 20000`).
- See `## Formalization Notes` in `Papers/arxiv-2209.15097/README.md`, as well as
  `Papers/arxiv-2209.15097/AlternatingMax.lean`, `Papers/arxiv-2209.15097/ErrataWitnesses.lean`,
  and `Papers/arxiv-2209.15097/ErrataCounterexamples.lean` for formalized counterexamples and
  repairs of `prop:asdp_to_sdp`, `rem:mono`, `lem:sepa2`, `lem:sepa1`, and `thm:main_thm` in
  `arXiv:2209.15097v2`.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2209_15097

/-! ### 1. Exact Recovery Theorem (`thm:main_thm`) -/

section MainExactRecovery

private lemma h1_branch2_of_max_le {p n K : ℕ} {z : Fin n → Fin K}
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} {beta eta : ℝ}
    (hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
          (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n) :
    ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n := by
  have hnonneg : 0 ≤ 500 * (n : ℝ) / minHarmonicClusterSize z := by
    have hm_nn : 0 ≤ minHarmonicClusterSize z := by
      rw [minHarmonicClusterSize_def]
      split_ifs with hK2
      · exact Finset.le_inf' _ _ fun q _ ↦ by positivity
      · exact le_rfl
    exact div_nonneg (by positivity) hm_nn
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg).trans hH1

/-- **Main exact-recovery theorem (`thm:main_thm`, explicit constants with quadratic tail)**:
under the heterogeneous GMM separation, cluster-size, and SNR conditions with constants
`C₁ = 500`, `C₃ = 99 / 100`, `C₄ = 10`, `C₅ = 100`, `C₆ = 100`, `0 < delta`, and
`(1 + delta) * log n ≤ min (p / 2000) (√n / 7)`, with probability at least
`1 - 16 * K ^ 2 * n ^ (-delta)`, `clusterLiftedMatrix (clusterFiber z)` is the unique global
maximizer of the LA-SDP objective over `IsLASDPFeasible n K` (and hence
`∑ k, Zhat k = liftedPartitionMatrix (clusterFiber z)`). -/
theorem thm_main_thm_explicit {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {delta beta eta : ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
          (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hH4 : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hH5 : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    1 - 16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤
      P.real {ω |
        IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) ∧
        ∀ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat →
          lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
              (clusterLiftedMatrix (clusterFiber z)) ≤
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat →
          Zhat = clusterLiftedMatrix (clusterFiber z) ∧
            ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hbranch2 := h1_branch2_of_max_le hH1
  have hm4 := four_lt_minHarmonicClusterSize hdelta_pos hH3
  have hne : ∀ m : Fin K, (clusterFiber z m).Nonempty :=
    clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK (by linarith)
  have hfeas : IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) :=
    isLASDPFeasible_clusterLiftedMatrix (isLabelPartition_fiber z) hne
  have hprob := measureReal_dualSlackGoodEvent_ge z μ hSigma hindep hZ hn hK hdelta_pos
  refine hprob.trans (measureReal_mono fun ω hω ↦ ⟨hfeas, fun Zhat hZhat hmax ↦ ?_⟩)
  exact lasdp_exact_recovery_of_mem_dualSlackGoodEvent z μ Z hp hn hK hSigma hdelta_pos ht_le
    hbeta_pos hbeta_lt heta_pos heta_lt hH3 hH5 hbranch2 hH4 hω hZhat hmax

/-- **Main exact-recovery theorem (`thm:main_thm`, explicit constants with cubic tail
`C₇ = 28`)**: matching the `1 - C₇ K ^ 3 n ^ (-delta)` tail form in `MAIN.tex` (`thm:main_thm`)
for all `0 < delta` with `(1 + delta) * log n ≤ min (p / 2000) (√n / 7)`. -/
theorem thm_main_thm_explicit_cubic {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {delta beta eta : ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
          (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hH4 : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hH5 : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ≤
      P.real {ω |
        IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) ∧
        ∀ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat →
          lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
              (clusterLiftedMatrix (clusterFiber z)) ≤
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat →
          Zhat = clusterLiftedMatrix (clusterFiber z) ∧
            ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} := by
  have hmain := thm_main_thm_explicit z μ hindep hZ hp hn hK hSigma hdelta_pos ht_le hbeta_pos
    hbeta_lt heta_pos heta_lt hH1 hH3 hH4 hH5
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr_nn : 0 ≤ (n : ℝ) ^ (-delta) := (Real.rpow_pos_of_pos hn_pos _).le
  have hcoef : 16 * (K : ℝ) ^ 2 ≤ 28 * (K : ℝ) ^ 3 := by nlinarith
  have htail : 16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤ 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) :=
    mul_le_mul_of_nonneg_right hcoef hnr_nn
  linarith

private lemma ht_le_of_kl_sep_and_delta_le_four {p n K : ℕ} (hp : 0 < p) (hn : 2 ≤ n)
    (hK : 2 ≤ K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) {delta : ℝ} (hdelta_le : delta ≤ 4)
    (hH5 : ∀ k l : Fin K, k ≠ l →
      (19999 / 20000 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l)) :
    (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7) := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let l₀ : Fin K := ⟨1, by omega⟩
  have hkl : k₀ ≠ l₀ := by simp [Fin.ext_iff, k₀, l₀]
  have hmin : min (klDivEigRatio (Sigma k₀) (Sigma l₀))
      (klDivEigRatio (Sigma l₀) (Sigma k₀)) ≤ 1 :=
    min_klDivEigRatio_le_one (hSigma k₀) (hSigma l₀)
  have hmin_ge : (19999 / 20000 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
      min (klDivEigRatio (Sigma k₀) (Sigma l₀)) (klDivEigRatio (Sigma l₀) (Sigma k₀)) :=
    le_min (hH5 k₀ l₀ hkl) (hH5 l₀ k₀ hkl.symm)
  have hratio : Real.log n / (p : ℝ) + (p : ℝ) / (n : ℝ) ≤ 1 / 19999 := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_p : 19999 * Real.log n ≤ (p : ℝ) := by
    have h1 : Real.log n / (p : ℝ) ≤ 1 / 19999 := by linarith [div_nonneg hp_pos.le hn_pos.le]
    rw [div_le_div_iff₀ hp_pos (by norm_num)] at h1; linarith
  have hp_n : 19999 * (p : ℝ) ≤ (n : ℝ) := by
    have h1 : (p : ℝ) / (n : ℝ) ≤ 1 / 19999 := by linarith [div_nonneg hlog_nn hp_pos.le]
    rw [div_le_div_iff₀ hn_pos (by norm_num)] at h1; linarith
  have hmul_log : 399960001 * Real.log n ≤ (n : ℝ) := by linarith
  have hsq_log : 1225 * (Real.log n) ^ 2 ≤ (n : ℝ) := by
    rcases le_or_gt (Real.log n) 100 with hle | hgt
    · calc 1225 * (Real.log n) ^ 2 = (1225 * Real.log n) * Real.log n := by ring
        _ ≤ (1225 * 100) * Real.log n := by gcongr
        _ ≤ 399960001 * Real.log n := by gcongr; norm_num
        _ ≤ (n : ℝ) := hmul_log
    · set x : ℝ := Real.log n / 2
      have hx_nn : 0 ≤ x := by dsimp [x]; linarith
      have hpow4 : x ^ 4 / 24 ≤ Real.exp x := by
        have h5 := Real.sum_le_exp_of_nonneg hx_nn 5
        have hle' : x ^ 4 / 24 ≤ ∑ i ∈ Finset.range 5, x ^ i / i.factorial := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          nlinarith [sq_nonneg x]
        exact hle'.trans h5
      have hx4_sq : (x ^ 4 / 24) ^ 2 ≤ (Real.exp x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hpow4 2
      have hexp_sq : (Real.exp x) ^ 2 = (n : ℝ) := by
        rw [sq, ← Real.exp_add, show x + x = Real.log n by dsimp [x]; ring, Real.exp_log hn_pos]
      have hpow8 : (Real.log n) ^ 8 / 147456 ≤ (n : ℝ) := by
        have hid : (x ^ 4 / 24) ^ 2 = (Real.log n) ^ 8 / 147456 := by dsimp [x]; ring
        linarith
      have hpow6 : (100 : ℝ) ^ 6 ≤ (Real.log n) ^ 6 := pow_le_pow_left₀ (by norm_num) hgt.le 6
      have hmul : (100 : ℝ) ^ 6 * (Real.log n) ^ 2 ≤ (Real.log n) ^ 8 :=
        (mul_le_mul_of_nonneg_right hpow6 (sq_nonneg _)).trans_eq (by ring)
      linarith
  have h1d : (1 + delta) * Real.log n ≤ 5 * Real.log n := by nlinarith
  refine le_min (by linarith) ?_
  have hsqrt : 35 * Real.log n ≤ √(n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [show (35 * Real.log n) ^ 2 = 1225 * (Real.log n) ^ 2 by ring]
  linarith

/-- **Exact recovery on `0 < delta ≤ 4` without an explicit exponent cap**: strengthening the KL
constant in `(H5)` from `99 / 100` to `19999 / 20000 < 1` forces
`(1 + delta) * log n ≤ min (p / 2000) (√n / 7)` automatically for all `0 < delta ≤ 4` (including
e.g. `delta = 2`). -/
theorem thm_main_thm_of_delta_le_four {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {delta beta eta : ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 4)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
          (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hH4 : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hH5 : ∀ k l : Fin K, k ≠ l →
      (19999 / 20000 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l)) :
    1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ≤
      P.real {ω |
        IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) ∧
        ∀ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat →
          lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
              (clusterLiftedMatrix (clusterFiber z)) ≤
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat →
          Zhat = clusterLiftedMatrix (clusterFiber z) ∧
            ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} := by
  have ht_le := ht_le_of_kl_sep_and_delta_le_four hp hn hK hSigma hdelta_le hH5
  have hH5' : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    intro k l hkl
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnn : 0 ≤ 1 + Real.log n / p + (p : ℝ) / n := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num) hnn).trans (hH5 k l hkl)
  exact thm_main_thm_explicit_cubic z μ hindep hZ hp hn hK hSigma hdelta_pos ht_le hbeta_pos
    hbeta_lt heta_pos heta_lt hH1 hH3 hH4 hH5'

section UniversalFormulation

universe u

/-- **Main exact-recovery theorem (`thm:main_thm`, repaired universal-constants existential form)**:
there exist strictly positive universal constants `C₁, C₂, C₃, C₄, C₅, C₆, C₇` (with `C₃ < 1`)
such that for every `0 < delta` satisfying `(1 + delta) * log n ≤ min (p / 2000) (√n / 7)` and
`(H1)–(H5)`,
LA-SDP uniquely recovers both `clusterLiftedMatrix (clusterFiber z)` and
`liftedPartitionMatrix (clusterFiber z)` with probability at least `1 - C₇ * K ^ 3 * n ^ (-delta)`.
-/
theorem thm_main_thm :
    ∃ C1 C2 C3 C4 C5 C6 C7 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ C3 < 1 ∧ 0 < C4 ∧ 0 < C5 ∧ 0 < C6 ∧ 0 < C7 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
        (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
        {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
        {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)},
        iIndepFun Z P →
        (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) →
        0 < p → 2 ≤ n → 2 ≤ K → (∀ m : Fin K, (Sigma m).PosDef) →
        ∀ {delta beta eta : ℝ},
          0 < delta → (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7) →
          0 < beta → beta < 1 → 0 < eta → eta < 1 →
          max ((1 - beta) ^ 2 / beta ^ 2)
              ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
                (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
              (C1 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n →
          delta ≤ (beta ^ 2 / (1 - beta) ^ 2) * (C2 * √(covRatioOpNorm Sigma) / (K : ℝ)) →
          4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z →
          (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
                (minHarmonicClusterSize z) (minClusterSize z) C4 +
              snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
                (minHarmonicClusterSize z) C5 C6) * Real.log n ≤ centroidSepSq μ Sigma →
          (∀ k l : Fin K, k ≠ l →
            C3 * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) →
          1 - C7 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ≤
            P.real {ω |
              IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) ∧
              ∀ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat →
                lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
                    (clusterLiftedMatrix (clusterFiber z)) ≤
                  lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
                    Zhat →
                Zhat = clusterLiftedMatrix (clusterFiber z) ∧
                  ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} := by
  refine ⟨500, 1 / 20, 99 / 100, 10, 100, 100, 28,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro Ω _ p n K P z μ Sigma Z hindep hZ hp hn hK hSigma delta beta eta
    hdelta_pos ht_le hbeta_pos hbeta_lt heta_pos heta_lt hH1 _hH2 hH3 hH4 hH5
  exact thm_main_thm_explicit_cubic z μ hindep hZ hp hn hK hSigma hdelta_pos ht_le hbeta_pos
    hbeta_lt heta_pos heta_lt hH1 hH3 hH4 hH5

end UniversalFormulation

end MainExactRecovery

/-! ### 2. Burer–Monteiro Exact Recovery Corollaries -/

section BurerMonteiroExactRecovery

/-- **Deterministic Burer–Monteiro exact recovery on `dualSlackGoodEvent`**:
for any `0 < s` and any realization `ω ∈ dualSlackGoodEvent`, there exists a BM-feasible
factorization `U_star` globally maximizing `bmObjective` over `IsBMFeasible n K s` with
`U_star k * (U_star k)ᵀ = clusterLiftedMatrix (clusterFiber z) k`, and every BM global maximizer
`U` satisfies `U k * (U k)ᵀ = clusterLiftedMatrix (clusterFiber z) k` and
`∑ k, U k * (U k)ᵀ = liftedPartitionMatrix (clusterFiber z)`. -/
theorem bm_exact_recovery_on_goodEvent {Ω : Type*} {p n K s : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hs : 0 < s)
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K) (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hH1_branch2 : ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) :
    let A := fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)
    ∃ U_star : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U_star ∧
      (∀ k : Fin K, U_star k * (U_star k)ᵀ = clusterLiftedMatrix (clusterFiber z) k) ∧
      (∑ k : Fin K, U_star k * (U_star k)ᵀ = liftedPartitionMatrix (clusterFiber z)) ∧
      (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
        bmObjective A U ≤ bmObjective A U_star) ∧
      (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
        bmObjective A U = bmObjective A U_star →
          (∀ k : Fin K, U k * (U k)ᵀ = clusterLiftedMatrix (clusterFiber z) k) ∧
          (∑ k : Fin K, U k * (U k)ᵀ = liftedPartitionMatrix (clusterFiber z))) := by
  intro A
  let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
    (centroidSepSq μ Sigma)
  have hG := isLabelPartition_fiber z
  have hm4 := four_lt_minHarmonicClusterSize hdelta_pos hm
  have hne : ∀ m : Fin K, (clusterFiber z m).Nonempty :=
    clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK (by linarith)
  have hA : ∀ m : Fin K, (A m).IsHermitian := fun m ↦
    isHermitian_laSimMatrix (hSigma m).isHermitian _
  have hB : ∀ m : Fin K, (blockRankOneB (clusterFiber z) A lam m).IsHermitian := fun m ↦
    isHermitian_blockRankOneB hG hA lam m
  have hpos := blockTargetVec_pos_on_dualSlackGoodEvent z μ Z hp hn hK hSigma hdelta_pos ht_le
    hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hSNR hω
  obtain ⟨hWpsd, hW_strict⟩ := dualSlackMatrix_posSemidef_and_pos_on_goodEvent z μ Z hp hn hK
    hSigma hdelta_pos ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR hω
  have hcert := isDualCertificate_of_blockTargetVec_pos hG hne hA lam hpos hWpsd
  exact bm_exact_recovery_of_lasdp A hG hne hs
    (fun Zhat hZhat ↦ by
      have hle := (lasdpObjective_le_dual hA hB hcert hZhat).2
      have heq := lasdpObjective_clusterLiftedMatrix_eq_dual hG hne hA hB hcert
      linarith)
    (fun Zhat hZhat heq ↦
      (lasdp_exact_recovery_of_mem_dualSlackGoodEvent z μ Z hp hn hK hSigma hdelta_pos ht_le
        hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR hω hZhat heq.symm.le).1)

/-- **High-probability Burer–Monteiro exact recovery**: under the `thm:main_thm` regime and
`0 < s`, `bmObjective` uniquely recovers `clusterLiftedMatrix (clusterFiber z)` and
`liftedPartitionMatrix (clusterFiber z)` with probability at least `1 - 16 * K ^ 2 * n ^ (-delta)`.
-/
theorem thm_main_thm_bm {Ω : Type*} [MeasurableSpace Ω] {p n K s : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {delta beta eta : ℝ} (hs : 0 < s) (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
          (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hH4 : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hH5 : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    1 - 16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤
      P.real {ω |
        let A := fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)
        ∃ U_star : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U_star ∧
          (∀ k : Fin K, U_star k * (U_star k)ᵀ = clusterLiftedMatrix (clusterFiber z) k) ∧
          (∑ k : Fin K, U_star k * (U_star k)ᵀ = liftedPartitionMatrix (clusterFiber z)) ∧
          (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
            bmObjective A U ≤ bmObjective A U_star) ∧
          (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
            bmObjective A U = bmObjective A U_star →
              (∀ k : Fin K, U k * (U k)ᵀ = clusterLiftedMatrix (clusterFiber z) k) ∧
              (∑ k : Fin K, U k * (U k)ᵀ = liftedPartitionMatrix (clusterFiber z)))} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hbranch2 := h1_branch2_of_max_le hH1
  have hprob := measureReal_dualSlackGoodEvent_ge z μ hSigma hindep hZ hn hK hdelta_pos
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  exact bm_exact_recovery_on_goodEvent z μ Z hs hp hn hK hSigma hdelta_pos ht_le hbeta_pos
    hbeta_lt heta_pos heta_lt hH3 hH5 hbranch2 hH4 hω

/-- **Burer–Monteiro exact recovery on `0 < delta ≤ 4` without an explicit exponent cap**:
strengthening `(H5)` to `C₃ = 19999 / 20000 < 1` forces
`(1 + delta) * log n ≤ min (p / 2000) (√n / 7)` automatically for all `0 < delta ≤ 4`, yielding
Burer–Monteiro exact recovery with probability at least `1 - 28 * K ^ 3 * n ^ (-delta)`. -/
theorem thm_main_thm_bm_of_delta_le_four {Ω : Type*} [MeasurableSpace Ω] {p n K s : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {delta beta eta : ℝ} (hs : 0 < s) (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 4)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
          (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hH4 : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hH5 : ∀ k l : Fin K, k ≠ l →
      (19999 / 20000 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l)) :
    1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ≤
      P.real {ω |
        let A := fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)
        ∃ U_star : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U_star ∧
          (∀ k : Fin K, U_star k * (U_star k)ᵀ = clusterLiftedMatrix (clusterFiber z) k) ∧
          (∑ k : Fin K, U_star k * (U_star k)ᵀ = liftedPartitionMatrix (clusterFiber z)) ∧
          (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
            bmObjective A U ≤ bmObjective A U_star) ∧
          (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
            bmObjective A U = bmObjective A U_star →
              (∀ k : Fin K, U k * (U k)ᵀ = clusterLiftedMatrix (clusterFiber z) k) ∧
              (∑ k : Fin K, U k * (U k)ᵀ = liftedPartitionMatrix (clusterFiber z)))} := by
  have ht_le := ht_le_of_kl_sep_and_delta_le_four hp hn hK hSigma hdelta_le hH5
  have hH5' : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    intro k l hkl
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnn : 0 ≤ 1 + Real.log n / p + (p : ℝ) / n := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num) hnn).trans (hH5 k l hkl)
  have hbm := thm_main_thm_bm z μ hindep hZ hs hp hn hK hSigma hdelta_pos ht_le hbeta_pos
    hbeta_lt heta_pos heta_lt hH1 hH3 hH4 hH5'
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr_nn : 0 ≤ (n : ℝ) ^ (-delta) := (Real.rpow_pos_of_pos hn_pos _).le
  have htail : 16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤ 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hnr_nn
  linarith

end BurerMonteiroExactRecovery

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma sqrt_mul_inv_mul_sqrt_self_eq_one {p : ℕ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : D.PosDef) : CFC.sqrt D * D⁻¹ * CFC.sqrt D = 1 := by
  have hmul : (CFC.sqrt D).det * (CFC.sqrt D).det = D.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
  have hR_det : IsUnit (CFC.sqrt D).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hmul ▸ hD.det_pos.ne'))
  have hD_inv : D⁻¹ = (CFC.sqrt D)⁻¹ * (CFC.sqrt D)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
    exact Matrix.mul_inv_rev (CFC.sqrt D) (CFC.sqrt D)
  calc CFC.sqrt D * D⁻¹ * CFC.sqrt D
      = (CFC.sqrt D * (CFC.sqrt D)⁻¹) * ((CFC.sqrt D)⁻¹ * CFC.sqrt D) := by
        rw [hD_inv]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.nonsing_inv_mul _ hR_det, Matrix.mul_one]

private lemma cfc_sqrt_smul_posDef {p : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.PosDef) :
    CFC.sqrt (a • D) = √a • CFC.sqrt D := by
  rw [CFC.sqrt_eq_iff (a • D) (√a • CFC.sqrt D) (hD.posSemidef.smul ha).nonneg
    ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D)).smul (Real.sqrt_nonneg a)).nonneg,
    smul_mul_smul_comm, Real.mul_self_sqrt ha, CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]

private lemma inv_smul_posDef {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.PosDef) :
    (a • D)⁻¹ = a⁻¹ • D⁻¹ := by
  have hD_det : IsUnit D.det := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Matrix.mul_nonsing_inv D hD_det]

private lemma eigenvalues_diagonal_const {p : ℕ} {c : ℝ}
    (hB : (Matrix.diagonal (fun _ : Fin p ↦ c)).IsHermitian) (i : Fin p) :
    hB.eigenvalues i = c := by
  have h1 := hB.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1
  have hroots := Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map (fun _ : Fin p ↦ c))
  simp only [Multiset.map_map, Function.comp_def] at hroots
  have hcp : (Matrix.diagonal (fun _ : Fin p ↦ c)).charpoly =
      (Finset.univ.val.map (fun _ : Fin p ↦ Polynomial.X - Polynomial.C c)).prod := by
    rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  rw [← hcp, h1] at hroots
  have hmem : hB.eigenvalues i ∈ Finset.univ.val.map (fun _ : Fin p ↦ c) :=
    hroots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rcases Multiset.mem_map.mp hmem with ⟨_, _, hce⟩
  exact hce.symm

private lemma klDivEigRatio_of_rel_eq_smul_one {p : ℕ} (hp : 0 < p) {c : ℝ} (hc : c ≠ 0)
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hrel : CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1 = c • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    klDivEigRatio S₁ S₂ = (c - Real.log (1 + c)) / |c| := by
  have hdiag_eq : CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1 = Matrix.diagonal (fun _ : Fin p ↦ c) := by
    rw [hrel]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hB : (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1).IsHermitian := by
    rw [hdiag_eq]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have heig : ∀ i : Fin p, hB.eigenvalues i = c := fun i ↦ by
    revert hB
    rw [hdiag_eq]
    intro hB'
    exact eigenvalues_diagonal_const hB' i
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hc_abs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [klDivEigRatio_def, dite_eq_left hB, dite_eq_left hp]
  have hm_eq : Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |hB.eigenvalues i|) = |c| :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (heig i).symm ▸ le_rfl)
      ((heig ⟨0, hp⟩).symm ▸ Finset.le_sup' (fun i ↦ |hB.eigenvalues i|) (Finset.mem_univ ⟨0, hp⟩))
  rw [hm_eq, ite_eq_right hc_abs_ne]
  have hsum : ∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i)) =
      (p : ℝ) * (c - Real.log (1 + c)) := by
    simp_rw [heig, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [hsum, mul_div_mul_left _ _ hp_ne]

private lemma l2_opNorm_smul_one {p : ℕ} (hp : 0 < p) (c : ℝ) :
    ‖c • (1 : Matrix (Fin p) (Fin p) ℝ)‖ = |c| := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hdiag : c • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ : Fin p ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs]

private lemma exists_thm_main_thm_regime_witness_of_eq (p m₀ : ℕ) (hp_eq : p = 2 ^ 26)
    (hm₀_eq : m₀ = 2 ^ 1500) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p' n K : ℕ)
      (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p'))
      (Sigma : Fin K → Matrix (Fin p') (Fin p') ℝ)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p')) (delta beta eta : ℝ),
      iIndepFun Z P ∧
      (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p'))) P) ∧
      0 < p' ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ m : Fin K, (Sigma m).PosDef) ∧
      (∃ k l : Fin K, Sigma k ≠ Sigma l) ∧
      (∀ m : Fin K, ¬ ∃ c : ℝ, Sigma m = c • 1) ∧
      1 < delta ∧ (1 + delta) * Real.log n ≤ min ((p' : ℝ) / 2000) (√(n : ℝ) / 7) ∧
      0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      max ((1 - beta) ^ 2 / beta ^ 2)
          ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
            (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
          (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n ∧
      delta ≤ (beta ^ 2 / (1 - beta) ^ 2) *
        ((1 / 20 : ℝ) * √(covRatioOpNorm Sigma) / (K : ℝ)) ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (snrThresholdE1 p' n delta beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) (minClusterSize z) 10 +
          snrThresholdE2 p' n K beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma ∧
      (∀ k l : Fin K, k ≠ l →
        (99 / 100 : ℝ) * (1 + Real.log n / p' + (p' : ℝ) / n) ≤
          klDivEigRatio (Sigma k) (Sigma l)) ∧
      (1 / 2 : ℝ) < 1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  let n : ℕ := 2 * m₀
  let K : ℕ := 2
  have hp : 0 < p := by rw [hp_eq]; positivity
  have hp2 : 2 ≤ p := by rw [hp_eq]; norm_num
  have hm₀_pos : 0 < m₀ := by rw [hm₀_eq]; exact pow_pos (by norm_num) _
  have hn : 2 ≤ n := by
    have : 1 ≤ m₀ := hm₀_pos
    omega
  have hK : 2 ≤ K := le_rfl
  let Ω := Fin n → EuclideanSpace ℝ (Fin p)
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ ω i
  have hindep : iIndepFun Z P := ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P := fun i ↦
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) i).hasLaw
  let z : Fin n → Fin 2 := fun i ↦ if i.1 < m₀ then 0 else 1
  have hcard0 : (clusterFiber z 0).card = m₀ := by
    symm
    rw [← Finset.card_fin m₀]
    refine Finset.card_bij (fun (k : Fin m₀) _ ↦ (⟨k.1, by omega⟩ : Fin n))
      (fun k _ ↦ by simp [z])
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ?_)
    have hlt : i.1 < m₀ := by
      by_contra hge
      have hz : z i = 1 := by simp [z, hge]
      have hz0 : z i = 0 := (mem_clusterFiber_iff z 0 i).mp hi
      exact absurd (hz0.symm.trans hz) (by decide)
    exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hcard1 : (clusterFiber z 1).card = m₀ := by
    symm
    rw [← Finset.card_fin m₀]
    refine Finset.card_bij (fun (k : Fin m₀) _ ↦ (⟨k.1 + m₀, by omega⟩ : Fin n))
      (fun k _ ↦ by
        have hge : ¬ (k.1 + m₀ < m₀) := by omega
        simp [z, hge])
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun i hi ↦ ?_)
    have hge : m₀ ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      have hz : z i = 0 := by simp [z, hlt]
      have hz1 : z i = 1 := (mem_clusterFiber_iff z 1 i).mp hi
      exact absurd (hz1.symm.trans hz) (by decide)
    exact ⟨⟨i.1 - m₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hcard_eq : ∀ k : Fin 2, ((clusterFiber z k).card : ℝ) = (m₀ : ℝ) := fun k ↦ by
    fin_cases k <;> simp [hcard0, hcard1]
  have hmem01 : ((0, 1) : Fin 2 × Fin 2) ∈
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin 2)).filter fun q ↦ q.1 ≠ q.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by decide⟩
  have hm_eq : minHarmonicClusterSize z = (m₀ : ℝ) := by
    rw [minHarmonicClusterSize_def, dite_eq_left hK]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun q _ ↦ ?_)
    · refine (Finset.inf'_le _ hmem01).trans_eq ?_
      rw [hcard_eq 0, hcard_eq 1]
      have hm₀_r : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀_pos.ne'
      field_simp [hm₀_r]; ring
    · rw [hcard_eq q.1, hcard_eq q.2]
      have hm₀_r : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀_pos.ne'
      have : (2 * (m₀ : ℝ) * (m₀ : ℝ)) / ((m₀ : ℝ) + (m₀ : ℝ)) = (m₀ : ℝ) := by
        field_simp [hm₀_r]; ring
      exact this.ge
  have hnMin_eq : minClusterSize z = (m₀ : ℝ) := by
    rw [minClusterSize_def, dite_eq_left (by omega : 0 < K)]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hcard_eq 0))
      (Finset.le_inf' _ _ fun k _ ↦ (hcard_eq k).ge)
  let d : Fin p → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else 2
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal d
  have hD_pos : ∀ i : Fin p, 0 < d i := fun i ↦ by dsimp [d]; split_ifs <;> norm_num
  have hD : D.PosDef := Matrix.PosDef.diagonal hD_pos
  let a : ℝ := 10 ^ 5
  have ha_pos : (0 : ℝ) < a := by norm_num [a]
  let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := ![D, a • D]
  have hSigma : ∀ m : Fin 2, (Sigma m).PosDef := Fin.forall_fin_two.mpr ⟨hD, hD.smul ha_pos⟩
  have hSigma_ne : ∃ k l : Fin 2, Sigma k ≠ Sigma l := ⟨0, 1, fun h ↦ by
    have h00 := congrFun (congrFun h ⟨0, hp⟩) ⟨0, hp⟩
    simp [Sigma, D, d, a] at h00
    norm_num at h00⟩
  have hnonscalar : ∀ m : Fin 2, ¬ ∃ c : ℝ, Sigma m = c • 1 := fun m ⟨c, hc⟩ ↦ by
    have h00 := congrFun (congrFun hc ⟨0, hp⟩) ⟨0, hp⟩
    have h11 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
    fin_cases m <;> simp [Sigma, D, d, a] at h00 h11 <;> linarith
  have hsqrt1 : CFC.sqrt (Sigma 1) * (Sigma 0)⁻¹ * CFC.sqrt (Sigma 1) = a • 1 := by
    simp only [Sigma, Matrix.cons_val_zero, Matrix.cons_val_one,
      cfc_sqrt_smul_posDef ha_pos.le hD, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt ha_pos.le, sqrt_mul_inv_mul_sqrt_self_eq_one hD]
  have hsqrt0 : CFC.sqrt (Sigma 0) * (Sigma 1)⁻¹ * CFC.sqrt (Sigma 0) = a⁻¹ • 1 := by
    simp only [Sigma, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_smul_posDef ha_pos.ne' hD, Matrix.mul_smul, Matrix.smul_mul,
      sqrt_mul_inv_mul_sqrt_self_eq_one hD]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  have hM_eq : covRatioOpNorm Sigma = a := by
    rw [covRatioOpNorm_def, dite_eq_left hK]
    refine le_antisymm (Finset.sup'_le _ _ fun q hq ↦ ?_) ?_
    · have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      rcases hfin2 q.1 with h1 | h1 <;> rcases hfin2 q.2 with h2 | h2 <;> rw [h1, h2]
      · exact absurd (h1.trans h2.symm) hqne
      · rw [hsqrt1, l2_opNorm_smul_one hp a, abs_of_pos ha_pos]
      · rw [hsqrt0, l2_opNorm_smul_one hp a⁻¹, abs_of_pos (inv_pos.mpr ha_pos)]
        have : a⁻¹ ≤ a := by norm_num [a]
        exact this
      · exact absurd (h1.trans h2.symm) hqne
    · refine le_trans ?_ (Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦
        ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖) hmem01)
      rw [hsqrt1, l2_opNorm_smul_one hp a, abs_of_pos ha_pos]
  let delta : ℝ := 2
  let beta : ℝ := 1 / 2
  let eta : ℝ := 1 / 2
  have hn_nat : n = 2 ^ 1501 := by
    rw [show n = 2 * m₀ from rfl, hm₀_eq, mul_comm, ← pow_succ]
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ 1501 := by
    rw [hn_nat, Nat.cast_pow, Nat.cast_ofNat]
  have hlogn_gt : (1000 : ℝ) ≤ Real.log n := by
    rw [hn_cast, Real.log_pow]
    have h2 := Real.log_two_gt_d9
    norm_num; linarith
  have hlogn_lt : Real.log n ≤ 1041 := by
    rw [hn_cast, Real.log_pow]
    have h2 := Real.log_two_lt_d9
    norm_num; linarith
  have hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
      ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
      (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n := by
    rw [hM_eq, hm_eq]
    have hdiv : (n : ℝ) / (m₀ : ℝ) = 2 := by
      have hm₀_r : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀_pos.ne'
      dsimp [n]; push_cast; field_simp [hm₀_r]
    have hmax1 : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 / (beta ^ 2 * max ((a - 1) ^ 2) 1)) = 1 := by
      have hm1 : (a - 1) ^ 2 ≤ max ((a - 1) ^ 2) 1 := le_max_left _ _
      have hb1 : (1 - beta) ^ 2 / beta ^ 2 = 1 := by norm_num [beta]
      rw [hb1]
      refine max_eq_left ?_
      have hden : 4 ≤ max ((a - 1) ^ 2) 1 := le_trans (by norm_num [a]) hm1
      have hnum : (1 - beta) * (1 - eta) * (K : ℝ) ^ 2 / beta ^ 2 = 4 := by
        norm_num [beta, eta, K]
      calc (1 - beta) * (1 - eta) * (K : ℝ) ^ 2 / (beta ^ 2 * max ((a - 1) ^ 2) 1)
          = ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 / beta ^ 2) / max ((a - 1) ^ 2) 1 := by
            rw [div_div]
        _ = 4 / max ((a - 1) ^ 2) 1 := by rw [hnum]
        _ ≤ 1 := (div_le_one (by linarith)).mpr hden
    have hmul_eq : 500 * (n : ℝ) / (m₀ : ℝ) = 1000 := by
      rw [mul_div_assoc, hdiv]; norm_num
    rw [hmax1, hmul_eq, one_mul]
    exact hlogn_gt
  have hH2 : delta ≤ (beta ^ 2 / (1 - beta) ^ 2) *
      ((1 / 20 : ℝ) * √(covRatioOpNorm Sigma) / (K : ℝ)) := by
    rw [hM_eq]
    have hsq : (80 : ℝ) ≤ √a := Real.le_sqrt_of_sq_le (by norm_num [a])
    have hb : beta ^ 2 / (1 - beta) ^ 2 = 1 := by norm_num [beta]
    have hK2 : (K : ℝ) = 2 := by norm_num [K]
    rw [hb, hK2, one_mul]
    dsimp [delta]
    calc (2 : ℝ) = (1 / 20 : ℝ) * 80 / 2 := by norm_num
      _ ≤ (1 / 20 : ℝ) * √a / 2 := by gcongr
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_le_n : Real.exp 1000 ≤ (n : ℝ) := by
    calc Real.exp 1000 ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlogn_gt
      _ = (n : ℝ) := Real.exp_log hn_pos_real
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7) := by
    have hp_val : (p : ℝ) = 67108864 := by rw [hp_eq]; norm_num
    have hlog_nn : 0 ≤ Real.log n := by linarith
    have h1d : (1 + delta) * Real.log n ≤ 3 * 1041 := by dsimp [delta]; linarith
    refine le_min (by linarith) ?_
    have h30 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
      calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2_le_exp 30
        _ = Real.exp ((30 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 30).symm
        _ = Real.exp 30 := by norm_num
    have hsq_n : (7 * ((1 + delta) * Real.log n)) ^ 2 ≤ (n : ℝ) := by
      have hle : 7 * ((1 + delta) * Real.log n) ≤ 21861 := by linarith
      have hnn : 0 ≤ 7 * ((1 + delta) * Real.log n) := by dsimp [delta]; positivity
      have hpow : (7 * ((1 + delta) * Real.log n)) ^ 2 ≤ 21861 ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
      have h21861 : (21861 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 30 := by norm_num
      have hexp30 : Real.exp 30 ≤ (n : ℝ) :=
        (Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 1000)).trans hexp_le_n
      exact hpow.trans (h21861.trans (h30.trans hexp30))
    linarith [Real.le_sqrt_of_sq_le hsq_n]
  have hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z := by
    rw [hm_eq]
    have h1001_le_n : (1001 : ℝ) ≤ (n : ℝ) :=
      (by linarith [Real.add_one_le_exp (1000 : ℝ)] : (1001 : ℝ) ≤ Real.exp 1000).trans hexp_le_n
    have hm₀_r : (16 : ℝ) ≤ (m₀ : ℝ) := by
      have hn_eq : (n : ℝ) = 2 * (m₀ : ℝ) := by dsimp [n]; push_cast; rfl
      rw [hn_eq] at h1001_le_n
      linarith only [h1001_le_n]
    dsimp [delta]; linarith only [hm₀_r]
  have hH5 : ∀ k l : Fin 2, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    have hlogp : Real.log n / (p : ℝ) ≤ 1 / 1000 := by
      have hp_val : (p : ℝ) = 67108864 := by rw [hp_eq]; norm_num
      rw [hp_val]; linarith
    have hp_div_n : (p : ℝ) / (n : ℝ) ≤ 1 / 1000 := by
      have hp_le_2p36 : (p : ℝ) * 1000 ≤ (2 : ℝ) ^ 36 := by
        rw [hp_eq]; norm_num
      have h2p36_le_exp : (2 : ℝ) ^ 36 ≤ Real.exp 36 := by
        calc (2 : ℝ) ^ 36 ≤ (Real.exp 1) ^ 36 := pow_le_pow_left₀ (by norm_num) h2_le_exp 36
          _ = Real.exp ((36 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 36).symm
          _ = Real.exp 36 := by norm_num
      have hexp36_le_n : Real.exp 36 ≤ (n : ℝ) :=
        (Real.exp_le_exp.mpr (by norm_num : (36 : ℝ) ≤ 1000)).trans hexp_le_n
      have hp_mul_r : (p : ℝ) * 1000 ≤ (n : ℝ) := hp_le_2p36.trans (h2p36_le_exp.trans hexp36_le_n)
      rw [div_le_div_iff₀ hn_pos_real (by norm_num)]
      linarith only [hp_mul_r]
    have hrhs_lt : (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ 993 / 1000 := by
      linarith
    have ha_sub : a - 1 = 99999 := by norm_num [a]
    have ha_inv_sub : a⁻¹ - 1 = -(99999 / 100000) := by norm_num [a]
    have hloga_lt : Real.log a ≤ 12 := by
      have ha_le : a ≤ (2 : ℝ) ^ 17 := by norm_num [a]
      have h1 := (Real.log_le_log ha_pos ha_le).trans_eq (Real.log_pow 2 17)
      norm_cast at h1
      linarith [Real.log_two_lt_d9]
    have hloga_gt : 11 ≤ Real.log a := by
      have ha_ge : (2 : ℝ) ^ 16 ≤ a := by norm_num [a]
      have h1 := Real.log_le_log (by positivity) ha_ge
      rw [Real.log_pow] at h1
      norm_cast at h1
      linarith [Real.log_two_gt_d9]
    intro k l hkl
    rcases hfin2 k with rfl | rfl <;> rcases hfin2 l with rfl | rfl <;> (try exact absurd rfl hkl)
    · have hsub : CFC.sqrt (Sigma 1) * (Sigma 0)⁻¹ * CFC.sqrt (Sigma 1) - 1 = (a - 1) • 1 := by
        rw [hsqrt1, sub_smul, one_smul]
      rw [klDivEigRatio_of_rel_eq_smul_one hp (by norm_num [a]) hsub,
        show 1 + (a - 1) = a by ring, abs_of_pos (by norm_num [a])]
      have hdiv_ge : (993 / 1000 : ℝ) ≤ (a - 1 - Real.log a) / (a - 1) := by
        rw [le_div_iff₀ (by norm_num [a]), ha_sub]
        have h1 : (993 / 1000 : ℝ) * 99999 ≤ 99999 - 12 := by norm_num
        exact h1.trans (sub_le_sub_left hloga_lt 99999)
      exact hrhs_lt.trans hdiv_ge
    · have hsub : CFC.sqrt (Sigma 0) * (Sigma 1)⁻¹ * CFC.sqrt (Sigma 0) - 1 = (a⁻¹ - 1) • 1 := by
        rw [hsqrt0, sub_smul, one_smul]
      rw [klDivEigRatio_of_rel_eq_smul_one hp (by norm_num [a]) hsub,
        show 1 + (a⁻¹ - 1) = a⁻¹ by ring, Real.log_inv, abs_of_neg (by norm_num [a])]
      have hdiv_ge : (993 / 1000 : ℝ) ≤ (a⁻¹ - 1 - -Real.log a) / -(a⁻¹ - 1) := by
        rw [le_div_iff₀ (by norm_num [a]), ha_inv_sub]
        have h1 : (993 / 1000 : ℝ) * -(-(99999 / 100000)) ≤ -(99999 / 100000) + 11 := by
          norm_num
        have h2 : -(99999 / 100000) + 11 ≤ -(99999 / 100000) - -Real.log a := by
          rw [sub_neg_eq_add]
          gcongr
        exact h1.trans h2
      exact hrhs_lt.trans hdiv_ge
  let T : ℝ := (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
      (minHarmonicClusterSize z) (minClusterSize z) 10 +
    snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
      (minHarmonicClusterSize z) 100 100) * Real.log n
  let R : ℝ := √(a * max T 0)
  let e₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun i ↦ if i = ⟨0, hp⟩ then 1 else 0
  let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := ![0, R • e₀]
  have hD_inv : D⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hD_pos i).ne']
    · simp [hij]
  have hmah_D : mahalanobisInner D⁻¹ (R • e₀) (R • e₀) = R ^ 2 := by
    rw [mahalanobisInner_eq_dotProduct, hD_inv]
    simp only [dotProduct, Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      e₀]
    rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
    · simp only [↓reduceIte, mul_one, d, Nat.zero_mod, inv_one]; ring
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ (⟨0, hp⟩ : Fin p)) hmem
  have hmah_aD : mahalanobisInner (a • D)⁻¹ (R • e₀) (R • e₀) = a⁻¹ * R ^ 2 := by
    rw [inv_smul_posDef ha_pos.ne' hD, mahalanobisInner_eq_dotProduct, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← mahalanobisInner_eq_dotProduct, hmah_D]
  have hR_sq : R ^ 2 = a * max T 0 := Real.sq_sqrt (mul_nonneg ha_pos.le (le_max_right _ _))
  have hH4 : T ≤ centroidSepSq μ Sigma := by
    rw [centroidSepSq_def, dite_eq_left hK]
    refine Finset.le_inf' _ _ fun q hq ↦ ?_
    have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    rcases hfin2 q.1 with hk | hk <;> rcases hfin2 q.2 with hl | hl <;> rw [hk, hl]
    · exact absurd (hk.trans hl.symm) hqne
    · rw [norm_sq_inv_sqrt_toEuclideanLin (hSigma 0)]
      simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, Sigma]
      rw [← neg_one_smul ℝ (R • e₀), mahalanobisInner_smul_left, mahalanobisInner_smul_right,
        hmah_D, hR_sq, ← mul_assoc, neg_one_mul, neg_neg, one_mul]
      exact (le_max_left T 0).trans (le_mul_of_one_le_left (le_max_right T 0) (by norm_num [a]))
    · rw [norm_sq_inv_sqrt_toEuclideanLin (hSigma 1)]
      simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Sigma, hmah_aD, hR_sq]
      rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
      exact le_max_left T 0
    · exact absurd (hk.trans hl.symm) hqne
  have hprob_gt : (1 / 2 : ℝ) < 1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
    have hinv_le : (n : ℝ) ^ (-delta) ≤ (n : ℝ)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by norm_num [delta])).trans_eq (Real.rpow_neg_one _)
    have htail : 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) < 1 / 2 := by
      have hK8 : 28 * (K : ℝ) ^ 3 = 224 := by norm_num [K]
      have hn_ge : (449 : ℝ) ≤ (n : ℝ) :=
        (by linarith [Real.add_one_le_exp (1000 : ℝ)] : (449 : ℝ) ≤ Real.exp 1000).trans hexp_le_n
      calc 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta)
          ≤ 28 * (K : ℝ) ^ 3 * (n : ℝ)⁻¹ := by gcongr
        _ = 224 / (n : ℝ) := by rw [hK8, div_eq_mul_inv]
        _ < 1 / 2 := (div_lt_iff₀ hn_pos_real).mpr (by linarith only [hn_ge])
    linarith
  exact ⟨Ω, mΩ, P, p, n, K, z, μ, Sigma, Z, delta, beta, eta, hindep, hZ, hp, hn, hK, hSigma,
    hSigma_ne, hnonscalar, by norm_num [delta], ht_le, by norm_num, by norm_num, by norm_num,
    by norm_num, hH1, hH2, hH3, hH4, hH5, hprob_gt⟩

/-- **Intended-domain joint non-vacuity witness (`thm:main_thm`, `delta = 2 > 1` regime)**:
there exist a probability space `(Ω, P)`, dimensions `p = 2 ^ 26`, `n = 2 ^ 1501`, `K = 2`,
a balanced partition `z : Fin n → Fin 2`, distinct non-scalar anisotropic positive-definite
covariances `Sigma 0 ≠ Sigma 1`, centroids `μ`, independent standard Gaussian latent vectors
`Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)`, and parameters `(delta, beta, eta) = (2, 1 / 2, 1 / 2)`
simultaneously satisfying every hypothesis `(H1)–(H5)` and the exponent cap of
`thm_main_thm_explicit_cubic` (and `thm_main_thm_bm`) with nontrivial exact-recovery probability
bound `1 / 2 < 1 - 28 * K ^ 3 * n ^ (-delta)`. -/
theorem exists_thm_main_thm_regime_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p n K : ℕ)
      (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta beta eta : ℝ),
      iIndepFun Z P ∧
      (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ m : Fin K, (Sigma m).PosDef) ∧
      (∃ k l : Fin K, Sigma k ≠ Sigma l) ∧
      (∀ m : Fin K, ¬ ∃ c : ℝ, Sigma m = c • 1) ∧
      1 < delta ∧ (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7) ∧
      0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      max ((1 - beta) ^ 2 / beta ^ 2)
          ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
            (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
          (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n ∧
      delta ≤ (beta ^ 2 / (1 - beta) ^ 2) *
        ((1 / 20 : ℝ) * √(covRatioOpNorm Sigma) / (K : ℝ)) ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) (minClusterSize z) 10 +
          snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma ∧
      (∀ k l : Fin K, k ≠ l →
        (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      (1 / 2 : ℝ) < 1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) :=
  exists_thm_main_thm_regime_witness_of_eq (2 ^ 26) (2 ^ 1500) rfl rfl

end NonVacuityWitness

end Papers.arxiv_2209_15097

end
