module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
public import Papers.arxiv_2204_08059.Defs

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical Gauss–Markov Chains, Stationary Covariance, and Trajectory Precision Bounds

This module constructs canonical centered multivariate Gauss–Markov chains and establishes
exponential power decay for stable drift matrices, series convergence and Lyapunov identities for
the stationary covariance `Σ_s`, the block Cholesky/innovation factorization of the finite-horizon
trajectory covariance `Σ_N` and precision matrix `Σ_N⁻¹`, and the uniform positive lower bound on
the minimum complex Rayleigh quotient `r(Σ_N⁻¹)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08059.canonicalChainMeasure`,
  `Papers.arxiv_2204_08059.canonicalChain`,
  `Papers.arxiv_2204_08059.isCenteredGaussMarkovChain_canonicalChain`
- `Papers.arxiv_2204_08059.exists_norm_pow_le_of_isStableDrift`,
  `Papers.arxiv_2204_08059.posDef_stationaryCov`,
  `Papers.arxiv_2204_08059.mul_stationaryCov_mul_transpose_add_one`,
  `Papers.arxiv_2204_08059.stationaryCov_eq_inv_one_sub_mul_transpose`,
  `Papers.arxiv_2204_08059.stationaryCov_eq_inv_one_sub_sq`
- `Papers.arxiv_2204_08059.trajDiffMatrix`,
  `Papers.arxiv_2204_08059.trajPropMatrix`,
  `Papers.arxiv_2204_08059.trajInnovCov`,
  `Papers.arxiv_2204_08059.trajectoryCovGen`
- `Papers.arxiv_2204_08059.posDef_trajectoryCovGen`,
  `Papers.arxiv_2204_08059.det_trajectoryCovGen`,
  `Papers.arxiv_2204_08059.inv_trajectoryCovGen_eq`,
  `Papers.arxiv_2204_08059.inv_trajectoryCovGen_add_two`,
  `Papers.arxiv_2204_08059.posDef_invTrajectoryCov`,
  `Papers.arxiv_2204_08059.lem_sigma`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1 (, lines 158–175 and 541–543): `canonicalChainMeasure`,
    `canonicalChain`, `isCenteredGaussMarkovChain_canonicalChain`,
    `exists_norm_pow_le_of_isStableDrift`, `posDef_stationaryCov`,
    `mul_stationaryCov_mul_transpose_add_one`, `stationaryCov_eq_inv_one_sub_mul_transpose`,
    `stationaryCov_eq_inv_one_sub_sq`.
  - Section 2.2 (, , lines 1081–1101 and 1173–1176) and
    Appendix F: `trajDiffMatrix`, `trajPropMatrix`, `trajInnovCov`,
    `trajectoryCovGen`, `posDef_trajectoryCovGen`, `det_trajectoryCovGen`,
    `inv_trajectoryCovGen_eq`, `inv_trajectoryCovGen_add_two`, `inv_invTrajectoryCov`,
    `posDef_invTrajectoryCov`, `lem_sigma`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Canonical Construction of Centered Gauss–Markov Chains -/

section CanonicalChain

/-- Product probability measure `(N(0, S₀)) × ∏_{n ∈ ℕ} N(0, I_d)` on initial state and
innovations realizing a `d`-dimensional centered Gauss–Markov chain. -/
def canonicalChainMeasure {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
  (multivariateGaussian 0 S₀).prod
    (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The canonical chain measure `(N(0, S₀)) × ∏_{n ∈ ℕ} N(0, I_d)` is a probability measure. -/
instance isProbabilityMeasure_canonicalChainMeasure {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (canonicalChainMeasure S₀) := by
  rw [canonicalChainMeasure]
  infer_instance

/-- Canonical sample-path recursion `X_0(ω) = ω.1` and `X_{n+1}(ω) = S X_n(ω) + ω.2(n)` on the
canonical initial-state and innovation product space. -/
def canonicalChain {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, ω => ω.1
  | n + 1, ω => S.toEuclideanLin (canonicalChain S n ω) + ω.2 n

/-- Initial value of the canonical Gauss–Markov chain. -/
@[simp]
theorem canonicalChain_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (ω : EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d))) :
    canonicalChain S 0 ω = ω.1 := by
  rfl

/-- One-step recursion of the canonical Gauss–Markov chain. -/
@[simp]
theorem canonicalChain_succ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d))) :
    canonicalChain S (n + 1) ω = S.toEuclideanLin (canonicalChain S n ω) + ω.2 n := by
  rfl

/-- Every coordinate `canonicalChain S n` is measurable. -/
@[fun_prop]
theorem measurable_canonicalChain {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Measurable (canonicalChain S n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hlin : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ S.toEuclideanLin x) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable
    exact (hlin.comp ih).add ((measurable_pi_apply n).comp measurable_snd)

/-- The canonical construction `(canonicalChainMeasure S₀, canonicalChain S)` satisfies
`IsCenteredGaussMarkovChain` for every drift matrix `S` and covariance parameter `S₀`. -/
theorem isCenteredGaussMarkovChain_canonicalChain {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsCenteredGaussMarkovChain (canonicalChainMeasure S₀) S S₀ (canonicalChain S) where
  measurable_X := measurable_canonicalChain S
  hasLaw_zero :=
    { aemeasurable := measurable_fst.aemeasurable
      map_eq := Measure.fst_prod }
  exists_innovation := by
    let ν : Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    have hsnd : (canonicalChainMeasure S₀).map Prod.snd = ν :=
      Measure.snd_prod (μ := multivariateGaussian 0 S₀) (ν := ν)
    have hfst : (canonicalChainMeasure S₀).map Prod.fst = multivariateGaussian 0 S₀ :=
      Measure.fst_prod (μ := multivariateGaussian 0 S₀) (ν := ν)
    have hG : ∀ n : ℕ, HasLaw (fun (ω : EuclideanSpace ℝ (Fin d) ×
        (ℕ → EuclideanSpace ℝ (Fin d))) ↦ ω.2 n)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) (canonicalChainMeasure S₀) := fun n ↦
      { aemeasurable := ((measurable_pi_apply n).comp measurable_snd).aemeasurable
        map_eq := by
          calc (canonicalChainMeasure S₀).map (fun ω ↦ ω.2 n)
              = ((canonicalChainMeasure S₀).map Prod.snd).map (fun y ↦ y n) := by
                  rw [Measure.map_map (measurable_pi_apply n) measurable_snd]
                  rfl
            _ = ν.map (fun y ↦ y n) := by rw [hsnd]
            _ = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
                  Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦
                    stdGaussian (EuclideanSpace ℝ (Fin d))) n }
    refine ⟨fun n ω ↦ ω.2 n, fun n ↦ (measurable_pi_apply n).comp measurable_snd, hG, ?_, ?_,
      fun _ _ ↦ rfl⟩
    · rw [iIndepFun_iff_hasLaw_Pi_infinitePi hG measurable_snd.aemeasurable]
      exact { aemeasurable := measurable_snd.aemeasurable
              map_eq := hsnd }
    · change IndepFun Prod.fst Prod.snd (canonicalChainMeasure S₀)
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, hfst, hsnd]
      exact Measure.map_id

end CanonicalChain

/-! ### 2. Stability, Stationary Covariance, and Uniform Precision Rayleigh Bound -/

section StabilityAndStationaryCov

open scoped Matrix.Norms.L2Operator

private theorem l2_opNorm_le_toComplexMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ≤ ‖toComplexMatrix A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro x
  let z : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
  have hz_norm : ‖z‖ = ‖x‖ := by
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z]
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp hsq
  have hz_mul : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z).ofLp i =
          (((Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i : ℝ) : ℂ) := by
        simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, z]
      rw [hcoord, Complex.norm_real]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hz_mul, ← hz_norm]
  have hclm := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A)) z
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at hclm

private theorem l2_opNorm_toComplexMatrix_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖toComplexMatrix A‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro z
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
  have hxy_norm : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hns := Complex.normSq_eq_norm_sq (z.ofLp i)
    rw [Complex.normSq_apply] at hns
    simpa [x, y, sq] using hns
  have hmul_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z).ofLp i).re =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i := by
      simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, x]
    have him : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z).ofLp i).im =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A y).ofLp i := by
      simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, y]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
  have hx := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x
  have hy := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hx hy
  have hbound : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z‖ ^ 2 ≤
      (‖A‖ * ‖z‖) ^ 2 := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (toComplexMatrix A) z‖ ^ 2
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 +
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 := hmul_norm
      _ ≤ (‖A‖ * ‖x‖) ^ 2 + (‖A‖ * ‖y‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
            (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      _ = ‖A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (‖A‖ * ‖z‖) ^ 2 := by rw [hxy_norm]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hbound

private theorem toComplexMatrix_pow {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    toComplexMatrix (S ^ n) = (toComplexMatrix S) ^ n := by
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply]

/-- Exponential decay of matrix powers in the Euclidean operator norm for a stable drift matrix
`S` (`ρ(S) < 1`), deduced from Gelfand's spectral-radius formula. -/
theorem exists_norm_pow_le_of_isStableDrift {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) :
    ∃ c > 0, ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖S ^ n‖ ≤ c * s ^ n := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    have hzero : S ^ n = 0 := Matrix.ext fun i _ ↦ Fin.elim0 i
    rw [hzero, norm_zero]
    positivity
  · have : NeZero d := ⟨hd⟩
    rw [isStableDrift_iff] at hS
    let ρ := spectralRadius ℂ (toComplexMatrix S)
    have hρ_lt : ρ < 1 := hS
    have hρ_top : ρ ≠ ⊤ := ne_top_of_lt hρ_lt
    have hρ_lt_one : ρ.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hρ_top ENNReal.one_ne_top).mpr hρ_lt
    have hρ_nonneg : 0 ≤ ρ.toReal := ENNReal.toReal_nonneg
    let s : ℝ := (ρ.toReal + 1) / 2
    have hs_def : s = (ρ.toReal + 1) / 2 := rfl
    have hs_pos : 0 < s := by linarith
    have hs_lt_one : s < 1 := by linarith
    have hρ_lt_s : ρ < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal hρ_top]
      exact ENNReal.ofReal_lt_ofReal_iff hs_pos |>.mpr (by linarith)
    have htend := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (toComplexMatrix S)
    have hev := htend.eventually (gt_mem_nhds hρ_lt_s)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let M : ℕ := max N₀ 1
    have hrange_ne : (Finset.range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let c : ℝ := Finset.sup' (Finset.range (M + 1)) hrange_ne
      (fun k ↦ max 1 (‖S ^ k‖ / s ^ k))
    have hc_ge_one : 1 ≤ c := by
      have h0 : max 1 (‖S ^ 0‖ / s ^ 0) ≤ c :=
        Finset.le_sup' (fun k ↦ max 1 (‖S ^ k‖ / s ^ k)) (Finset.mem_range.mpr (by omega))
      exact (le_max_left 1 _).trans h0
    refine ⟨c, lt_of_lt_of_le zero_lt_one hc_ge_one, s, ⟨hs_pos, hs_lt_one⟩, fun n ↦ ?_⟩
    by_cases hn : n ≤ M
    · have hmem : n ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hdiv : ‖S ^ n‖ / s ^ n ≤ c :=
        (le_max_right 1 _).trans (Finset.le_sup' (fun k ↦ max 1 (‖S ^ k‖ / s ^ k)) hmem)
      exact (div_le_iff₀ (pow_pos hs_pos n)).mp hdiv
    · have hnM : M ≤ n := by omega
      have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hnM
      have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < M) hnM
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hlt_enn : (‖(toComplexMatrix S) ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) < ENNReal.ofReal s :=
        hN₀ n hnN₀
      have hle_real : ‖(toComplexMatrix S) ^ n‖ ^ (1 / (n : ℝ)) ≤ s := by
        rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.ofReal, ENNReal.coe_lt_coe]
          at hlt_enn
        exact le_of_lt (by
          simpa [Real.coe_toNNReal s hs_pos.le] using NNReal.coe_lt_coe.mpr hlt_enn)
      have hpow_le : ‖(toComplexMatrix S) ^ n‖ ≤ s ^ n := by
        have h1 := Real.rpow_le_rpow (by positivity) hle_real hn_real_pos.le
        rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_real_pos.ne',
          Real.rpow_one, Real.rpow_natCast] at h1
        exact h1
      calc ‖S ^ n‖ ≤ ‖toComplexMatrix (S ^ n)‖ := l2_opNorm_le_toComplexMatrix (S ^ n)
        _ = ‖(toComplexMatrix S) ^ n‖ := by rw [toComplexMatrix_pow]
        _ ≤ s ^ n := hpow_le
        _ = 1 * s ^ n := (one_mul _).symm
        _ ≤ c * s ^ n := mul_le_mul_of_nonneg_right hc_ge_one (pow_nonneg hs_pos.le n)

/-- For a stable drift matrix `S`, the stationary covariance series `∑_{k ≥ 0} S^k (Sᵀ)^k` is
summable. -/
theorem summable_pow_mul_transpose_pow_of_isStableDrift {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) :
    Summable (fun k : ℕ ↦ S ^ k * (Sᵀ) ^ k) := by
  obtain ⟨c, hc_pos, s, ⟨hs_pos, hs_lt⟩, hbound⟩ := exists_norm_pow_le_of_isStableDrift hS
  have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hs2_lt_one : s ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun k : ℕ ↦ c ^ 2 * (s ^ 2) ^ k) :=
    (summable_geometric_of_lt_one hs2_nonneg hs2_lt_one).mul_left (c ^ 2)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have htr : (Sᵀ) ^ k = (S ^ k)ᵀ := (Matrix.transpose_pow S k).symm
  have hnorm_tr : ‖(S ^ k)ᵀ‖ = ‖S ^ k‖ := by
    change ‖(S ^ k)ᴴ‖ = ‖S ^ k‖
    exact norm_star (S ^ k)
  calc ‖S ^ k * (Sᵀ) ^ k‖ ≤ ‖S ^ k‖ * ‖(Sᵀ) ^ k‖ := norm_mul_le _ _
    _ = ‖S ^ k‖ * ‖S ^ k‖ := by rw [htr, hnorm_tr]
    _ ≤ (c * s ^ k) * (c * s ^ k) :=
        mul_le_mul (hbound k) (hbound k) (norm_nonneg _) (by positivity)
    _ = c ^ 2 * (s ^ 2) ^ k := by ring

/-- The stationary covariance `stationaryCov S` is symmetric. -/
theorem isSymm_stationaryCov {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (stationaryCov S).IsSymm := by
  rw [Matrix.IsSymm, stationaryCov_def]
  by_cases hsum : Summable (fun k : ℕ ↦ S ^ k * (Sᵀ) ^ k)
  · let htr_clm : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toContinuousLinearMap
    have hmap := htr_clm.map_tsum hsum
    change (∑' k : ℕ, S ^ k * (Sᵀ) ^ k)ᵀ = ∑' k : ℕ, (S ^ k * (Sᵀ) ^ k)ᵀ at hmap
    rw [hmap]
    refine tsum_congr fun k ↦ ?_
    rw [Matrix.transpose_mul, ← Matrix.transpose_pow, Matrix.transpose_transpose]
  · rw [tsum_eq_zero_of_not_summable hsum, Matrix.transpose_zero]

/-- For a stable drift matrix `S`, the stationary covariance `stationaryCov S` is positive
definite. -/
theorem posDef_stationaryCov {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) :
    (stationaryCov S).PosDef := by
  have hsum := summable_pow_mul_transpose_pow_of_isStableDrift hS
  have hHerm : (stationaryCov S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_stationaryCov S
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  let φlin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ star x ⬝ᵥ M *ᵥ x
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
  let hlin : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := φlin.toContinuousLinearMap
  have htsum : star x ⬝ᵥ stationaryCov S *ᵥ x =
      ∑' k : ℕ, star x ⬝ᵥ (S ^ k * (Sᵀ) ^ k) *ᵥ x := by
    rw [stationaryCov_def]
    exact hlin.map_tsum hsum
  have hsum_real : Summable (fun k : ℕ ↦ star x ⬝ᵥ (S ^ k * (Sᵀ) ^ k) *ᵥ x) :=
    hlin.summable hsum
  have hnonneg : ∀ k : ℕ, 0 ≤ star x ⬝ᵥ (S ^ k * (Sᵀ) ^ k) *ᵥ x := fun k ↦ by
    have hpsd : (S ^ k * (S ^ k)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (S ^ k)
    rw [← Matrix.transpose_pow, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpsd.dotProduct_mulVec_nonneg x
  have h0_le : star x ⬝ᵥ (S ^ 0 * (Sᵀ) ^ 0) *ᵥ x ≤
      ∑' k : ℕ, star x ⬝ᵥ (S ^ k * (Sᵀ) ^ k) *ᵥ x :=
    hsum_real.le_tsum 0 fun k _ ↦ hnonneg k
  have h0_pos : 0 < star x ⬝ᵥ (S ^ 0 * (Sᵀ) ^ 0) *ᵥ x := by
    simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  linarith

/-- Discrete-time Lyapunov fixed-point equation `S Σ_s Sᵀ + I = Σ_s` for the stationary
covariance of a stable drift matrix `S`. -/
theorem mul_stationaryCov_mul_transpose_add_one {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) :
    S * stationaryCov S * Sᵀ + 1 = stationaryCov S := by
  have hsum := summable_pow_mul_transpose_pow_of_isStableDrift hS
  let φlin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ S * M * Sᵀ
      map_add' := fun M₁ M₂ ↦ by noncomm_ring
      map_smul' := fun c M ↦ by simp }
  let φ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ := φlin.toContinuousLinearMap
  have hmap : S * stationaryCov S * Sᵀ = ∑' k : ℕ, S * (S ^ k * (Sᵀ) ^ k) * Sᵀ := by
    rw [stationaryCov_def]
    exact φ.map_tsum hsum
  rw [hmap, stationaryCov_def, hsum.tsum_eq_zero_add, pow_zero, pow_zero, mul_one, add_comm]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ', pow_succ]
  simp [Matrix.mul_assoc]

private theorem one_sub_mul_transpose_mul_stationaryCov {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hnorm : Sᵀ * S = S * Sᵀ) :
    (1 - S * Sᵀ) * stationaryCov S = 1 := by
  have hsum := summable_pow_mul_transpose_pow_of_isStableDrift hS
  have hcomm : Commute S Sᵀ := hnorm.symm
  have hpow : ∀ k : ℕ, S ^ k * (Sᵀ) ^ k = (S * Sᵀ) ^ k := fun k ↦ (hcomm.mul_pow k).symm
  let ψlin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ S * Sᵀ * M
      map_add' := fun M₁ M₂ ↦ mul_add (S * Sᵀ) M₁ M₂
      map_smul' := fun c M ↦ by simp }
  let ψ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ := ψlin.toContinuousLinearMap
  have hmul_sum : S * Sᵀ * stationaryCov S = ∑' k : ℕ, (S * Sᵀ) ^ (k + 1) := by
    have hm : S * Sᵀ * stationaryCov S = ∑' k : ℕ, S * Sᵀ * (S ^ k * (Sᵀ) ^ k) := by
      rw [stationaryCov_def]
      exact ψ.map_tsum hsum
    rw [hm]
    exact tsum_congr fun k ↦ by rw [hpow k, pow_succ']
  rw [sub_mul, one_mul, hmul_sum, stationaryCov_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  have htail : (∑' k : ℕ, S ^ (k + 1) * (Sᵀ) ^ (k + 1)) = ∑' k : ℕ, (S * Sᵀ) ^ (k + 1) :=
    tsum_congr fun k ↦ hpow (k + 1)
  rw [htail, add_sub_cancel_right]

/-- When `S` is stable and normal (`Sᵀ * S = S * Sᵀ`), `1 - S * Sᵀ` is invertible as a unit. -/
theorem isUnit_one_sub_mul_transpose_of_isStableDrift {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hnorm : Sᵀ * S = S * Sᵀ) :
    IsUnit (1 - S * Sᵀ) := by
  have hleft := one_sub_mul_transpose_mul_stationaryCov hS hnorm
  have hright : stationaryCov S * (1 - S * Sᵀ) = 1 := mul_eq_one_comm.mp hleft
  exact ⟨⟨1 - S * Sᵀ, stationaryCov S, hleft, hright⟩, rfl⟩

/-- Closed-form stationary covariance `Σ_s = (I - S Sᵀ)⁻¹` for a stable normal drift matrix `S`. -/
theorem stationaryCov_eq_inv_one_sub_mul_transpose {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hnorm : Sᵀ * S = S * Sᵀ) :
    stationaryCov S = (1 - S * Sᵀ)⁻¹ :=
  (Matrix.inv_eq_right_inv (one_sub_mul_transpose_mul_stationaryCov hS hnorm)).symm

/-- When `S` is stable and symmetric, `1 - S ^ 2` is invertible as a unit. -/
theorem isUnit_one_sub_sq_of_isStableDrift {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) :
    IsUnit (1 - S ^ 2) := by
  have hnorm : Sᵀ * S = S * Sᵀ := by rw [hSymm.eq]
  simpa [hSymm.eq, sq] using isUnit_one_sub_mul_transpose_of_isStableDrift hS hnorm

/-- Closed-form stationary covariance `Σ_s = (I - S^2)⁻¹` for a stable symmetric drift matrix
`S`. -/
theorem stationaryCov_eq_inv_one_sub_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) :
    stationaryCov S = (1 - S ^ 2)⁻¹ := by
  have hnorm : Sᵀ * S = S * Sᵀ := by rw [hSymm.eq]
  simpa [hSymm.eq, sq] using stationaryCov_eq_inv_one_sub_mul_transpose hS hnorm

end StabilityAndStationaryCov

/-! ### 2B. Trajectory Propagation/Difference Matrices, Precision Matrix, and Rayleigh Bound -/

section TrajectoryMatricesAndSigma

/-- Lower-block-bidiagonal difference operator `D_N ∈ ℝ^{(N d) × (N d)}` mapping a trajectory
`(x_0, ..., x_{N-1})` to its innovations `(x_0, x_1 - S x_0, ..., x_{N-1} - S x_{N-2})`. -/
def trajDiffMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = j.1 then (if a = b then 1 else 0)
    else if j.1 + 1 = i.1 then -S a b
    else 0

@[simp]
theorem trajDiffMatrix_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (p q : Fin N × Fin d) :
    trajDiffMatrix S N p q =
      if p.1.1 = q.1.1 then (if p.2 = q.2 then 1 else 0)
      else if q.1.1 + 1 = p.1.1 then -S p.2 q.2
      else 0 := by rfl

/-- Lower-block-unitriangular propagation operator `L_N ∈ ℝ^{(N d) × (N d)}` with blocks
`(L_N)_{i, j} = S^{i - j} 1_{j ≤ i}` mapping innovations to states. -/
def trajPropMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if j.1 ≤ i.1 then (S ^ (i.1 - j.1)) a b else 0

@[simp]
theorem trajPropMatrix_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (p q : Fin N × Fin d) :
    trajPropMatrix S N p q =
      if q.1.1 ≤ p.1.1 then (S ^ (p.1.1 - q.1.1)) p.2 q.2 else 0 := by rfl

/-- Block-diagonal innovation covariance matrix `diag(A, I_d, ..., I_d) ∈ ℝ^{(N d) × (N d)}`. -/
def trajInnovCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = j.1 then (if i.1 = 0 then A a b else if a = b then 1 else 0) else 0

@[simp]
theorem trajInnovCov_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (p q : Fin N × Fin d) :
    trajInnovCov A N p q =
      if p.1.1 = q.1.1 then
        (if p.1.1 = 0 then A p.2 q.2 else if p.2 = q.2 then 1 else 0)
      else 0 := by rfl

/-- Covariance matrix `Σ_{N}` of the flattened `N`-step Gauss–Markov trajectory
`(X_0, ..., X_{N-1}) ∈ ℝ^{N d}`, constructed as `L_N diag(S₀, I_d, ..., I_d) L_Nᵀ` where `L_N` is
the lower-block-unitriangular propagation operator `(L_N)_{i, j} = S^{i - j} 1_{j ≤ i}`. -/
def trajectoryCovGen {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  trajPropMatrix S N * trajInnovCov S₀ N * (trajPropMatrix S N)ᵀ

theorem trajectoryCovGen_def {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    trajectoryCovGen S S₀ N =
      trajPropMatrix S N * trajInnovCov S₀ N * (trajPropMatrix S N)ᵀ := by rfl

/-- Left-inverse identity `trajDiffMatrix S N * trajPropMatrix S N = 1`. -/
theorem trajDiffMatrix_mul_trajPropMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    trajDiffMatrix S N * trajPropMatrix S N = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hsum_i :
        (∑ k : Fin N, ∑ c : Fin d,
          trajDiffMatrix S N (i, a) (k, c) * trajPropMatrix S N (k, c) (j, b)) =
        trajPropMatrix S N (i, a) (j, b) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca
          simp [hca.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro k _ hki
        have hik_val : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
        have hsucc : ¬ k.1 + 1 = i.1 := by omega
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [trajDiffMatrix_apply, hik_val, hsucc, ↓reduceIte, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_i]
    by_cases hij : j = i
    · subst hij
      simp [Matrix.one_apply]
    · have hj_gt : ¬ j.1 ≤ i.1 := by
        have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
        omega
      have hij_ne : (i, a) ≠ (j, b) := fun h ↦ hij (Prod.mk.inj h).1.symm
      simp only [trajPropMatrix_apply, hj_gt, ↓reduceIte, Matrix.one_apply_ne hij_ne]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
    let i' : Fin N := ⟨m, by omega⟩
    have hii' : i' ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [i'] at hv
      omega
    have hsplit :
        (∑ k : Fin N, ∑ c : Fin d,
          trajDiffMatrix S N (i, a) (k, c) * trajPropMatrix S N (k, c) (j, b)) =
        (∑ c : Fin d, trajDiffMatrix S N (i, a) (i, c) * trajPropMatrix S N (i, c) (j, b)) +
        (∑ c : Fin d, trajDiffMatrix S N (i, a) (i', c) * trajPropMatrix S N (i', c) (j, b)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii', Finset.mem_univ i'⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase i',
          ∑ c : Fin d, trajDiffMatrix S N (i, a) (k, c) * trajPropMatrix S N (k, c) (j, b) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        have hki' : k ≠ i' := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hik_val : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
        have hki'_val : k.1 ≠ m := fun h ↦ hki' (Fin.ext h)
        have hsucc : ¬ k.1 + 1 = i.1 := by omega
        simp only [trajDiffMatrix_apply, hik_val, hsucc, ↓reduceIte, zero_mul]
      rw [hrest, add_zero]
    rw [hsplit]
    have hterm1 : (∑ c : Fin d,
        trajDiffMatrix S N (i, a) (i, c) * trajPropMatrix S N (i, c) (j, b)) =
        trajPropMatrix S N (i, a) (j, b) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hterm2 : (∑ c : Fin d,
        trajDiffMatrix S N (i, a) (i', c) * trajPropMatrix S N (i', c) (j, b)) =
        - ∑ c : Fin d, S a c * trajPropMatrix S N (i', c) (j, b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hik_val : i.1 ≠ i'.1 := by dsimp [i']; omega
      have hsucc : i'.1 + 1 = i.1 := by dsimp [i']; omega
      simp only [trajDiffMatrix_apply, hik_val, hsucc, ↓reduceIte, neg_mul]
    rw [hterm1, hterm2]
    rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
    · have hjm : j.1 ≤ i'.1 := by dsimp [i']; omega
      have hji : j.1 ≤ i.1 := le_of_lt hlt
      have hij_ne : (i, a) ≠ (j, b) := fun h ↦ (ne_of_lt hlt) (congrArg (fun p ↦ p.1.1) h).symm
      have hsub : i.1 - j.1 = (i'.1 - j.1) + 1 := by dsimp [i']; omega
      have hmul_pow : ∑ c : Fin d, S a c * (S ^ (i'.1 - j.1)) c b =
          (S ^ (i.1 - j.1)) a b := by
        rw [hsub, pow_succ', Matrix.mul_apply]
      simp only [trajPropMatrix_apply, hjm, hji, ↓reduceIte, hmul_pow,
        Matrix.one_apply_ne hij_ne, add_neg_cancel]
    · have hij_fin : i = j := Fin.ext heq.symm
      subst hij_fin
      have hnot_le : ¬ i.1 ≤ i'.1 := by dsimp [i']; omega
      simp only [trajPropMatrix_apply, le_refl, Nat.sub_self, pow_zero, hnot_le,
        ↓reduceIte, mul_zero, Finset.sum_const_zero, neg_zero, add_zero]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    · have hnot1 : ¬ j.1 ≤ i.1 := by omega
      have hnot2 : ¬ j.1 ≤ i'.1 := by dsimp [i']; omega
      have hij_ne : (i, a) ≠ (j, b) := fun h ↦ (ne_of_gt hgt) (congrArg (fun p ↦ p.1.1) h).symm
      simp only [trajPropMatrix_apply, hnot1, hnot2, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, neg_zero, add_zero, Matrix.one_apply_ne hij_ne]

/-- Right-inverse identity `trajPropMatrix S N * trajDiffMatrix S N = 1`. -/
theorem trajPropMatrix_mul_trajDiffMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    trajPropMatrix S N * trajDiffMatrix S N = 1 :=
  mul_eq_one_comm.mp (trajDiffMatrix_mul_trajPropMatrix S N)

private theorem det_trajDiffMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (trajDiffMatrix S N).det = 1 := by
  let e : Fin N × Fin d ≃ Fin N ×ₗ Fin d := toLex
  rw [← Matrix.det_reindex_self e (trajDiffMatrix S N)]
  have hlow : ((trajDiffMatrix S N).reindex e e).IsLowerTriangular := by
    intro x y hxy
    have hxy' : x < y := OrderDual.toDual_lt_toDual.mp hxy
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    change trajDiffMatrix S N (ofLex x) (ofLex y) = 0
    have hcases : (ofLex x).1 < (ofLex y).1 ∨
        ((ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2) := by
      rw [Prod.Lex.lt_iff] at hxy'
      exact hxy'
    rcases hcases with hlt | ⟨heq, hlt⟩
    · have hne : (ofLex x).1.1 ≠ (ofLex y).1.1 := ne_of_lt hlt
      have hsucc : ¬ (ofLex y).1.1 + 1 = (ofLex x).1.1 := by omega
      simp only [trajDiffMatrix_apply, hne, hsucc, ↓reduceIte]
    · have hne_b : (ofLex x).2 ≠ (ofLex y).2 := ne_of_lt hlt
      have heqv : (ofLex x).1.1 = (ofLex y).1.1 := congrArg Fin.val heq
      simp only [trajDiffMatrix_apply, heqv, hne_b, ↓reduceIte]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem det_trajPropMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (trajPropMatrix S N).det = 1 := by
  have h := congrArg Matrix.det (trajDiffMatrix_mul_trajPropMatrix S N)
  rwa [Matrix.det_mul, det_trajDiffMatrix, one_mul, Matrix.det_one] at h

/-- Symmetry of `trajInnovCov A N` whenever `A` is symmetric. -/
theorem isSymm_trajInnovCov {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (N : ℕ) :
    (trajInnovCov A N).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, trajInnovCov_apply]
  by_cases hij : j.1 = i.1
  · rw [ite_eq_left hij, ite_eq_left hij.symm, hij]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0]
      exact congrFun (congrFun hA.eq a) b
    · rw [ite_eq_right hi0, ite_eq_right hi0]
      by_cases hab : b = a
      · rw [hab]
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

private theorem dotProduct_trajInnovCov_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (x : Fin N × Fin d → ℝ) :
    star x ⬝ᵥ trajInnovCov A N *ᵥ x =
      ∑ i : Fin N,
        if i.1 = 0 then star (fun a ↦ x (i, a)) ⬝ᵥ A *ᵥ (fun a ↦ x (i, a))
        else ∑ a : Fin d, (x (i, a)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp only [trajInnovCov_apply, hi0, ↓reduceIte]
    · intro j _ hji
      have hij_ne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp only [trajInnovCov_apply, hij_ne, ↓reduceIte, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hi0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hinner : (∑ x_1 : Fin N, ∑ x_2 : Fin d,
        trajInnovCov A N (i, a) (x_1, x_2) * x (x_1, x_2)) = x (i, a) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · simp only [trajInnovCov_apply, hi0, ↓reduceIte, one_mul]
        · intro b _ hba
          simp only [trajInnovCov_apply, hi0, hba.symm, ↓reduceIte, zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro j _ hji
        have hij_ne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
        exact Finset.sum_eq_zero fun b _ ↦ by
          simp only [trajInnovCov_apply, hij_ne, ↓reduceIte, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hinner, sq]

/-- Euclidean inner-product decomposition of `trajInnovCov A N` into block `0` and squared norms on
blocks `i ≠ 0`. -/
theorem inner_trajInnovCov_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    inner ℝ v ((trajInnovCov A N).toEuclideanLin v) =
      ∑ i : Fin N,
        if i.1 = 0 then
          inner ℝ (WithLp.toLp 2 fun a ↦ v.ofLp (i, a))
            (A.toEuclideanLin (WithLp.toLp 2 fun a ↦ v.ofLp (i, a)))
        else ‖(WithLp.toLp 2 fun a ↦ v.ofLp (i, a) : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  have heq : inner ℝ v ((trajInnovCov A N).toEuclideanLin v) =
      star v.ofLp ⬝ᵥ trajInnovCov A N *ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
      conj_trivial, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [heq, dotProduct_trajInnovCov_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0, ite_eq_left hi0]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
      conj_trivial, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [ite_eq_right hi0, ite_eq_right hi0, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Positive semidefiniteness of `trajInnovCov A N` whenever `A` is positive semidefinite. -/
theorem posSemidef_trajInnovCov {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (N : ℕ) :
    (trajInnovCov A N).PosSemidef := by
  have hSymmA : A.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian
  have hHerm : (trajInnovCov A N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_trajInnovCov hSymmA N
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  rw [dotProduct_trajInnovCov_mulVec]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with hi0
  · exact hA.dotProduct_mulVec_nonneg (fun a ↦ x (i, a))
  · exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _

/-- Positive definiteness of `trajInnovCov A N` whenever `A` is positive definite. -/
theorem posDef_trajInnovCov {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (N : ℕ) :
    (trajInnovCov A N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_trajInnovCov hA.posSemidef N).isHermitian, fun x hx ↦ ?_⟩
  rw [dotProduct_trajInnovCov_mulVec]
  obtain ⟨⟨i₀, a₀⟩, hx₀⟩ : ∃ p, x p ≠ 0 := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · split_ifs with hi0
    · exact hA.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ x (i, a))
    · exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  · split_ifs with hi0
    · refine hA.dotProduct_mulVec_pos fun hzero ↦ hx₀ ?_
      exact congrFun hzero a₀
    · exact Finset.sum_pos' (fun a _ ↦ sq_nonneg _)
        ⟨a₀, Finset.mem_univ a₀, sq_pos_of_ne_zero hx₀⟩

private theorem det_trajInnovCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (trajInnovCov A N).det = A.det := by
  rw [Matrix.twoBlockTriangular_det (trajInnovCov A N) (fun p : Fin N × Fin d ↦ p.1.1 = 0)]
  · have h1 : ((trajInnovCov A N).toSquareBlockProp (fun p : Fin N × Fin d ↦ p.1.1 = 0)).det =
        A.det := by
      let e0 : {p : Fin N × Fin d // p.1.1 = 0} ≃ Fin d :=
        { toFun := fun p ↦ p.1.2
          invFun := fun a ↦ ⟨(⟨0, hN⟩, a), rfl⟩
          left_inv := fun ⟨⟨⟨k, hk⟩, a⟩, hk0⟩ ↦ by dsimp at hk0; subst hk0; rfl
          right_inv := fun _ ↦ rfl }
      rw [← Matrix.det_reindex_self e0]
      have heq : ((trajInnovCov A N).toSquareBlockProp (fun p : Fin N × Fin d ↦ p.1.1 = 0)).reindex
          e0 e0 = A := by
        ext a b
        simp [e0, Matrix.toSquareBlockProp, Matrix.toBlock]
      rw [heq]
    have h2 : ((trajInnovCov A N).toSquareBlockProp
        (fun p : Fin N × Fin d ↦ ¬ p.1.1 = 0)).det = 1 := by
      have hid : (trajInnovCov A N).toSquareBlockProp
          (fun p : Fin N × Fin d ↦ ¬ p.1.1 = 0) = 1 := by
        ext ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩
        dsimp at hi hj
        simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply,
          Subtype.mk.injEq, Prod.mk.injEq]
        by_cases hij : i = j
        · subst hij
          by_cases hab : a = b
          · subst hab; simp only [trajInnovCov_apply, hi, ↓reduceIte, and_self]
          · simp only [trajInnovCov_apply, hi, hab, ↓reduceIte, and_false]
        · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simp only [trajInnovCov_apply, hij, hij_val, ↓reduceIte, false_and]
      rw [hid, Matrix.det_one]
    rw [h1, h2, mul_one]
  · intro ⟨i, a⟩ hi ⟨j, b⟩ hj
    dsimp at hi hj
    have hij_ne : i.1 ≠ j.1 := by omega
    simp only [trajInnovCov_apply, hij_ne, ↓reduceIte]

private theorem trajInnovCov_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (N : ℕ) :
    trajInnovCov A N * trajInnovCov A⁻¹ N = 1 := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · by_cases hi0 : i.1 = 0
      · have hsum : (∑ c : Fin d, trajInnovCov A N (i, a) (i, c) *
            trajInnovCov A⁻¹ N (i, c) (i, b)) = (A * A⁻¹) a b := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [trajInnovCov_apply, hi0, ↓reduceIte]
        rw [hsum, hAAinv]
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      · rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp only [trajInnovCov_apply, hi0, ↓reduceIte, mul_one,
              Matrix.one_apply_eq]
          · have hne : (i, a) ≠ (i, b) := fun h ↦ hab (Prod.mk.inj h).2
            simp only [trajInnovCov_apply, hi0, hab, ↓reduceIte, one_mul,
              Matrix.one_apply_ne hne]
        · intro c _ hca
          simp only [trajInnovCov_apply, hi0, hca.symm, ↓reduceIte, zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro k _ hki
      have hik_ne : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
      exact Finset.sum_eq_zero fun c _ ↦ by
        simp only [trajInnovCov_apply, hik_ne, ↓reduceIte, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hij_ne : (i, a) ≠ (j, b) := fun h ↦ hij (Prod.mk.inj h).1
    rw [Matrix.one_apply_ne hij_ne]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hik : i.1 = k.1
    · have hkj : k.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hik.trans h))
      simp only [trajInnovCov_apply, hkj, ↓reduceIte, mul_zero]
    · simp only [trajInnovCov_apply, hik, ↓reduceIte, zero_mul]

private theorem invTrajectoryCov_eq_factorization {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) :
    invTrajectoryCov S S₀ N =
      (trajDiffMatrix S (N + 2))ᵀ * trajInnovCov S₀⁻¹ (N + 2) * trajDiffMatrix S (N + 2) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hmid : ∀ (k : Fin (N + 2)) (c : Fin d),
      (trajInnovCov S₀⁻¹ (N + 2) * trajDiffMatrix S (N + 2)) (k, c) (j, b) =
        if k.1 = 0 then (if j.1 = 0 then S₀⁻¹ c b else 0)
        else trajDiffMatrix S (N + 2) (k, c) (j, b) := by
    intro k c
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceIte]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp only [trajInnovCov_apply, trajDiffMatrix_apply, hk0, hj0, ↓reduceIte, mul_one]
          · intro e _ heb
            simp only [trajInnovCov_apply, trajDiffMatrix_apply, hk0, hj0, heb, ↓reduceIte,
              mul_zero]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · simp only [hj0, ↓reduceIte]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have h0j : ¬ (0 : ℕ) = j.1 := fun h ↦ hj0 h.symm
          have hsucc : ¬ j.1 + 1 = 0 := by omega
          simp only [trajInnovCov_apply, trajDiffMatrix_apply, hk0, h0j, hsucc, ↓reduceIte,
            mul_zero]
      · simp only [hk0, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp only [trajInnovCov_apply, hk0, ↓reduceIte, one_mul]
        · intro e _ hec
          simp only [trajInnovCov_apply, hk0, hec.symm, ↓reduceIte, zero_mul]
        · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro m _ hmk
      have hkm : k.1 ≠ m.1 := fun h ↦ hmk (Fin.ext h.symm)
      exact Finset.sum_eq_zero fun e _ ↦ by
        simp only [trajInnovCov_apply, hkm, ↓reduceIte, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hmid, Matrix.transpose_apply]
  rw [Fin.sum_univ_succ]
  have hk0_term :
      (∑ c : Fin d, trajDiffMatrix S (N + 2) (0, c) (i, a) *
        if (0 : Fin (N + 2)).1 = 0 then (if j.1 = 0 then S₀⁻¹ c b else 0)
        else trajDiffMatrix S (N + 2) (0, c) (j, b)) =
      if i.1 = 0 ∧ j.1 = 0 then S₀⁻¹ a b else 0 := by
    simp only [Fin.val_zero, ↓reduceIte]
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · simp only [hi0, hj0, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp only [trajDiffMatrix_apply, Fin.val_zero, hi0, ↓reduceIte, one_mul]
        · intro c _ hca
          simp only [trajDiffMatrix_apply, Fin.val_zero, hi0, hca, ↓reduceIte, zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hi0, hj0, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [hi0, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have h0i : (0 : ℕ) ≠ i.1 := Ne.symm hi0
      have hsucc : ¬ i.1 + 1 = 0 := by omega
      simp only [trajDiffMatrix_apply, Fin.val_zero, h0i, hsucc, ↓reduceIte, zero_mul]
  rw [hk0_term]
  have hterm_m : ∀ (m : Fin (N + 1)),
      (∑ c : Fin d,
        trajDiffMatrix S (N + 2) (m.succ, c) (i, a) *
          (if (m.succ).1 = 0 then (if j.1 = 0 then S₀⁻¹ c b else 0)
           else trajDiffMatrix S (N + 2) (m.succ, c) (j, b))) =
      (if m.1 = i.1 ∧ m.1 = j.1 then (Sᵀ * S) a b else 0) +
      (if m.1 + 1 = i.1 ∧ m.1 + 1 = j.1 then (1 : Matrix (Fin d) (Fin d) ℝ) a b else 0) +
      (if m.1 = i.1 ∧ m.1 + 1 = j.1 then (-Sᵀ) a b else 0) +
      (if m.1 + 1 = i.1 ∧ m.1 = j.1 then (-S) a b else 0) := fun m ↦ by
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    have hdiff_eval : ∀ (k : Fin (N + 2)) (c e : Fin d),
        trajDiffMatrix S (N + 2) (m.succ, c) (k, e) =
          if m.1 + 1 = k.1 then (if c = e then 1 else 0)
          else if m.1 = k.1 then -S c e
          else 0 := fun k c e ↦ by
      simp only [trajDiffMatrix_apply, Fin.val_succ]
      by_cases h1 : m.1 + 1 = k.1
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        have heq : (k.1 + 1 = m.1 + 1) ↔ (m.1 = k.1) := by omega
        simp only [heq]
    simp_rw [hdiff_eval]
    by_cases hmi1 : m.1 + 1 = i.1
    · have hmi0 : ¬ m.1 = i.1 := by omega
      simp_rw [ite_eq_left hmi1]
      rw [Finset.sum_eq_single a
        (fun c _ hca ↦ by rw [ite_eq_right hca, zero_mul])
        (fun ha ↦ absurd (Finset.mem_univ a) ha),
        ite_eq_left rfl, one_mul,
        ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmi0 h.1),
        ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 + 1 = j.1) from fun h ↦ hmi0 h.1)]
      by_cases hmj1 : m.1 + 1 = j.1
      · have hmj0 : ¬ m.1 = j.1 := by omega
        rw [ite_eq_left hmj1,
          ite_eq_left (c := m.1 + 1 = i.1 ∧ m.1 + 1 = j.1) ⟨hmi1, hmj1⟩,
          ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmj0 h.2),
          Matrix.one_apply]
        ring
      · rw [ite_eq_right hmj1,
          ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 + 1 = j.1) from fun h ↦ hmj1 h.2)]
        by_cases hmj0 : m.1 = j.1
        · rw [ite_eq_left hmj0, ite_eq_left ⟨hmi1, hmj0⟩, Matrix.neg_apply]; ring
        · rw [ite_eq_right hmj0,
            ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmj0 h.2)]; ring
    · simp_rw [ite_eq_right hmi1]
      by_cases hmi0 : m.1 = i.1
      · simp_rw [ite_eq_left hmi0]
        rw [ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 + 1 = j.1) from fun h ↦ hmi1 h.1),
          ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmi1 h.1)]
        by_cases hmj1 : m.1 + 1 = j.1
        · have hmj0 : ¬ m.1 = j.1 := by omega
          simp_rw [ite_eq_left hmj1]
          rw [Finset.sum_eq_single b
            (fun c _ hcb ↦ by rw [ite_eq_right hcb, mul_zero])
            (fun hb ↦ absurd (Finset.mem_univ b) hb),
            ite_eq_left rfl, mul_one,
            ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmj0 h.2),
            ite_eq_left ⟨hmi0, hmj1⟩, Matrix.neg_apply, Matrix.transpose_apply]
          ring
        · simp_rw [ite_eq_right hmj1]
          rw [ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 + 1 = j.1) from fun h ↦ hmj1 h.2)]
          by_cases hmj0 : m.1 = j.1
          · simp_rw [ite_eq_left hmj0]
            rw [ite_eq_left ⟨hmi0, hmj0⟩, add_zero, add_zero, add_zero, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp only [Matrix.transpose_apply, neg_mul_neg]
          · simp_rw [ite_eq_right hmj0, mul_zero]
            rw [Finset.sum_const_zero,
              ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmj0 h.2)]
            ring
      · simp_rw [ite_eq_right hmi0, zero_mul]
        rw [Finset.sum_const_zero,
          ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmi0 h.1),
          ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 + 1 = j.1) from fun h ↦ hmi1 h.1),
          ite_eq_right (show ¬ (m.1 = i.1 ∧ m.1 + 1 = j.1) from fun h ↦ hmi0 h.1),
          ite_eq_right (show ¬ (m.1 + 1 = i.1 ∧ m.1 = j.1) from fun h ↦ hmi1 h.1)]
        ring
  simp_rw [hterm_m]
  simp only [Finset.sum_add_distrib]
  have hs1 : (∑ m : Fin (N + 1), if m.1 = i.1 ∧ m.1 = j.1 then (Sᵀ * S) a b else 0) =
      if i.1 < N + 1 ∧ i.1 = j.1 then (Sᵀ * S) a b else 0 := by
    by_cases h : i.1 < N + 1 ∧ i.1 = j.1
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨i.1, h.1⟩
        (fun m _ hm ↦ ite_eq_right fun hp ↦ hm (Fin.ext hp.1))
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      exact ite_eq_left ⟨rfl, h.2⟩
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hp ↦ h ⟨by omega, hp.1.symm.trans hp.2⟩
  have hs2 : (∑ m : Fin (N + 1),
      if m.1 + 1 = i.1 ∧ m.1 + 1 = j.1 then (1 : Matrix (Fin d) (Fin d) ℝ) a b else 0) =
      if 0 < i.1 ∧ i.1 = j.1 then (1 : Matrix (Fin d) (Fin d) ℝ) a b else 0 := by
    by_cases h : 0 < i.1 ∧ i.1 = j.1
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
        (fun m _ hm ↦ ite_eq_right fun hp ↦ hm (Fin.ext (by dsimp; omega)))
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      exact ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hp ↦ h ⟨by omega, hp.1.symm.trans hp.2⟩
  have hs3 : (∑ m : Fin (N + 1), if m.1 = i.1 ∧ m.1 + 1 = j.1 then (-Sᵀ) a b else 0) =
      if i.1 + 1 = j.1 then (-Sᵀ) a b else 0 := by
    by_cases h : i.1 + 1 = j.1
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨i.1, by omega⟩
        (fun m _ hm ↦ ite_eq_right fun hp ↦ hm (Fin.ext hp.1))
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      exact ite_eq_left ⟨rfl, h⟩
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hp ↦ h (by omega)
  have hs4 : (∑ m : Fin (N + 1), if m.1 + 1 = i.1 ∧ m.1 = j.1 then (-S) a b else 0) =
      if j.1 + 1 = i.1 then (-S) a b else 0 := by
    by_cases h : j.1 + 1 = i.1
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨j.1, by omega⟩
        (fun m _ hm ↦ ite_eq_right fun hp ↦ hm (Fin.ext hp.2))
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      exact ite_eq_left ⟨h, rfl⟩
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hp ↦ h (by omega)
  rw [hs1, hs2, hs3, hs4, invTrajectoryCov_apply]
  by_cases hi0 : i.1 = 0 ∧ j.1 = 0
  · rcases hi0 with ⟨hi0, hj0⟩
    rw [ite_eq_left ⟨hi0, hj0⟩, ite_eq_left ⟨hi0, hj0⟩, ite_eq_left ⟨by omega, by omega⟩,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Matrix.add_apply]; ring
  · rw [ite_eq_right hi0, ite_eq_right hi0, zero_add]
    by_cases hiN : i.1 = N + 1 ∧ j.1 = N + 1
    · rcases hiN with ⟨hiN, hjN⟩
      rw [ite_eq_left ⟨hiN, hjN⟩, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    · rw [ite_eq_right hiN]
      by_cases hij : i.1 = j.1
      · rw [ite_eq_left hij, ite_eq_left ⟨by omega, hij⟩, ite_eq_left ⟨by omega, hij⟩,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [Matrix.add_apply]; ring
      · rw [ite_eq_right hij,
          ite_eq_right (show ¬ (i.1 < N + 1 ∧ i.1 = j.1) from fun h ↦ hij h.2),
          ite_eq_right (show ¬ (0 < i.1 ∧ i.1 = j.1) from fun h ↦ hij h.2), zero_add]
        by_cases hij1 : i.1 + 1 = j.1
        · rw [ite_eq_left hij1, ite_eq_left hij1, ite_eq_right (by omega)]; ring
        · rw [ite_eq_right hij1, ite_eq_right hij1]; ring

/-- Symmetry of the trajectory covariance matrix `trajectoryCovGen S S₀ N` whenever `S₀` is
symmetric. -/
theorem isSymm_trajectoryCovGen {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀.IsSymm) (N : ℕ) :
    (trajectoryCovGen S S₀ N).IsSymm := by
  rw [Matrix.IsSymm, trajectoryCovGen, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_trajInnovCov hS₀ N).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of the trajectory covariance matrix `trajectoryCovGen S S₀ N` for
positive-semidefinite initial covariance `S₀`. -/
theorem posSemidef_trajectoryCovGen {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀.PosSemidef) (N : ℕ) :
    (trajectoryCovGen S S₀ N).PosSemidef := by
  have hSymmS₀ : S₀.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS₀.isHermitian
  have hHerm : (trajectoryCovGen S S₀ N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_trajectoryCovGen S hSymmS₀ N
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  let y := (trajPropMatrix S N)ᵀ *ᵥ x
  have hquad : star x ⬝ᵥ trajectoryCovGen S S₀ N *ᵥ x =
      star y ⬝ᵥ trajInnovCov S₀ N *ᵥ y := by
    rw [trajectoryCovGen, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    simp only [star_trivial, ← Matrix.mulVec_transpose, y]
  rw [hquad]
  exact (posSemidef_trajInnovCov hS₀ N).dotProduct_mulVec_nonneg y

/-- Positive definiteness of the trajectory covariance matrix `trajectoryCovGen S S₀ N` for
positive-definite initial covariance `S₀`. -/
theorem posDef_trajectoryCovGen {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀.PosDef) (N : ℕ) :
    (trajectoryCovGen S S₀ N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_trajectoryCovGen S hS₀.posSemidef N).isHermitian, fun x hx ↦ ?_⟩
  let y := (trajPropMatrix S N)ᵀ *ᵥ x
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    have hinv : (trajDiffMatrix S N)ᵀ * (trajPropMatrix S N)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, trajPropMatrix_mul_trajDiffMatrix, Matrix.transpose_one]
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((trajDiffMatrix S N)ᵀ * (trajPropMatrix S N)ᵀ) *ᵥ x := by rw [hinv]
      _ = (trajDiffMatrix S N)ᵀ *ᵥ y := (Matrix.mulVec_mulVec x _ _).symm
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ trajectoryCovGen S S₀ N *ᵥ x =
      star y ⬝ᵥ trajInnovCov S₀ N *ᵥ y := by
    rw [trajectoryCovGen, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    simp only [star_trivial, ← Matrix.mulVec_transpose, y]
  rw [hquad]
  exact (posDef_trajInnovCov hS₀ N).dotProduct_mulVec_pos hy

/-- Determinant identity `det(trajectoryCovGen S S₀ N) = det(S₀)` for all horizons `N ≥ 1`. -/
theorem det_trajectoryCovGen {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (trajectoryCovGen S S₀ N).det = S₀.det := by
  rw [trajectoryCovGen, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_trajPropMatrix, det_trajInnovCov S₀ hN]
  ring

/-- Block Cholesky/innovation factorization of `(trajectoryCovGen S S₀ N)⁻¹` for every horizon `N`
when `S₀` is positive definite. -/
theorem inv_trajectoryCovGen_eq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (N : ℕ) :
    (trajectoryCovGen S S₀ N)⁻¹ =
      (trajDiffMatrix S N)ᵀ * trajInnovCov S₀⁻¹ N * trajDiffMatrix S N := by
  apply Matrix.inv_eq_left_inv
  calc ((trajDiffMatrix S N)ᵀ * trajInnovCov S₀⁻¹ N * trajDiffMatrix S N) *
          (trajPropMatrix S N * trajInnovCov S₀ N * (trajPropMatrix S N)ᵀ)
      = (trajDiffMatrix S N)ᵀ * trajInnovCov S₀⁻¹ N *
          (trajDiffMatrix S N * trajPropMatrix S N) *
          trajInnovCov S₀ N * (trajPropMatrix S N)ᵀ := by simp [Matrix.mul_assoc]
    _ = (trajDiffMatrix S N)ᵀ *
          (trajInnovCov S₀⁻¹ N * trajInnovCov S₀ N) * (trajPropMatrix S N)ᵀ := by
          rw [trajDiffMatrix_mul_trajPropMatrix, mul_one]; simp [Matrix.mul_assoc]
    _ = (trajDiffMatrix S N)ᵀ * (trajPropMatrix S N)ᵀ := by
          have hinv : trajInnovCov S₀⁻¹ N * trajInnovCov S₀ N = 1 :=
            mul_eq_one_comm.mp (trajInnovCov_mul_inv hS₀ N)
          rw [hinv, mul_one]
    _ = (trajPropMatrix S N * trajDiffMatrix S N)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [trajPropMatrix_mul_trajDiffMatrix, Matrix.transpose_one]

/-- Inverse of `trajectoryCovGen S S₀ (N + 2)` equals `invTrajectoryCov S S₀ N`. -/
theorem inv_trajectoryCovGen_add_two {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (N : ℕ) :
    (trajectoryCovGen S S₀ (N + 2))⁻¹ = invTrajectoryCov S S₀ N := by
  rw [inv_trajectoryCovGen_eq S hS₀ (N + 2), invTrajectoryCov_eq_factorization]

/-- Inverse of the precision matrix `invTrajectoryCov S S₀ N` equals
`trajectoryCovGen S S₀ (N + 2)`. -/
theorem inv_invTrajectoryCov {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (N : ℕ) :
    (invTrajectoryCov S S₀ N)⁻¹ = trajectoryCovGen S S₀ (N + 2) := by
  apply Matrix.inv_eq_right_inv
  rw [← inv_trajectoryCovGen_add_two S hS₀ N]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (posDef_trajectoryCovGen S hS₀ (N + 2)).det_pos.ne')

/-- Symmetry of `invTrajectoryCov S S₀ N` when `S₀` is symmetric. -/
theorem isSymm_invTrajectoryCov {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.IsSymm) (N : ℕ) :
    (invTrajectoryCov S S₀ N).IsSymm := by
  have hS₀inv : (S₀⁻¹).IsSymm := hS₀.inv
  rw [Matrix.IsSymm, invTrajectoryCov_eq_factorization, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_trajInnovCov hS₀inv (N + 2)).eq, Matrix.mul_assoc]

/-- Positive definiteness of the precision matrix `invTrajectoryCov S S₀ N` when `S₀` is positive
definite. -/
theorem posDef_invTrajectoryCov {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (N : ℕ) :
    (invTrajectoryCov S S₀ N).PosDef := by
  rw [← inv_trajectoryCovGen_add_two S hS₀ N]
  exact (posDef_trajectoryCovGen S hS₀ (N + 2)).inv

/-- Determinant identity `det((invTrajectoryCov S S₀ N)⁻¹) = det(S₀)` for positive-definite `S₀`.
-/
theorem det_inv_invTrajectoryCov {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (N : ℕ) :
    ((invTrajectoryCov S S₀ N)⁻¹).det = S₀.det := by
  rw [inv_invTrajectoryCov S hS₀ N, det_trajectoryCovGen S S₀ (by omega)]

private theorem re_inner_complex_ofReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : EuclideanSpace ℂ ι) :
    (inner ℂ z ((A.map Complex.ofRealHom).toEuclideanLin z)).re =
      inner ℝ (WithLp.toLp 2 fun i ↦ (z.ofLp i).re)
        (A.toEuclideanLin (WithLp.toLp 2 fun i ↦ (z.ofLp i).re)) +
      inner ℝ (WithLp.toLp 2 fun i ↦ (z.ofLp i).im)
        (A.toEuclideanLin (WithLp.toLp 2 fun i ↦ (z.ofLp i).im)) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_sq_complex_eq_re_add_im {ι : Type*} [Fintype ι] (z : EuclideanSpace ℂ ι) :
    ‖z‖ ^ 2 =
      ‖(WithLp.toLp 2 fun i ↦ (z.ofLp i).re : EuclideanSpace ℝ ι)‖ ^ 2 +
      ‖(WithLp.toLp 2 fun i ↦ (z.ofLp i).im : EuclideanSpace ℝ ι)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hns := Complex.normSq_eq_norm_sq (z.ofLp i)
  rw [Complex.normSq_apply] at hns
  linarith [sq (z.ofLp i).re, sq (z.ofLp i).im]

private theorem eigenvalues_min_le_inner_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues * ‖x‖ ^ 2 ≤
      inner ℝ x (A.toEuclideanLin x) := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ j : ι, (b.repr x).ofLp j • b j := (b.sum_repr x).symm
  have hnorm : ‖x‖ ^ 2 = ∑ j : ι, ((b.repr x).ofLp j) ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  conv_rhs => rw [hx]
  have hquad := hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ (b.repr x).ofLp j)
  simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] at hquad
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

/-- Uniform positive lower bound on the minimum complex Rayleigh quotient
`r((invTrajectoryCov S S₀ N).map Complex.ofRealHom)` across all horizons `N ≥ 1` for a stable
drift matrix `S` and positive-definite initial covariance `S₀`. -/
theorem lem_sigma {d : ℕ} [NeZero d] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ N : ℕ, 1 ≤ N → σ ≤ rayleighMin ((invTrajectoryCov S S₀ N).map Complex.ofRealHom) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨c, hc_pos, s, ⟨hs_pos, hs_lt_one⟩, hpow⟩ := exists_norm_pow_le_of_isStableDrift hS
  have hInv : (S₀⁻¹).PosDef := hS₀.inv
  let hHermInv : (S₀⁻¹).IsHermitian := hInv.isHermitian
  let μ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hHermInv.eigenvalues
  have hμ₀_pos : 0 < μ₀ :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hInv.eigenvalues_pos j
  let α : ℝ := min 1 μ₀
  have hα_pos : 0 < α := lt_min zero_lt_one hμ₀_pos
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
  let σ : ℝ := α * (1 - s) ^ 2 / c ^ 2
  have hσ_pos : 0 < σ := by positivity
  refine ⟨σ, hσ_pos, fun N _ ↦ ?_⟩
  have hreal_bound : ∀ x : EuclideanSpace ℝ (Fin (N + 2) × Fin d),
      σ * ‖x‖ ^ 2 ≤ inner ℝ x ((invTrajectoryCov S S₀ N).toEuclideanLin x) := by
    intro x
    let ζ : EuclideanSpace ℝ (Fin (N + 2) × Fin d) :=
      (trajDiffMatrix S (N + 2)).toEuclideanLin x
    let slice : EuclideanSpace ℝ (Fin (N + 2) × Fin d) → Fin (N + 2) → EuclideanSpace ℝ (Fin d) :=
      fun v n ↦ WithLp.toLp 2 (fun a ↦ v.ofLp (n, a))
    have hnorm_slice : ∀ v : EuclideanSpace ℝ (Fin (N + 2) × Fin d),
        ‖v‖ ^ 2 = ∑ n : Fin (N + 2), ‖slice v n‖ ^ 2 := fun v ↦ by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
    have hnum_ge : α * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 ≤
        inner ℝ x ((invTrajectoryCov S S₀ N).toEuclideanLin x) := by
      have hfac : inner ℝ x ((invTrajectoryCov S S₀ N).toEuclideanLin x) =
          inner ℝ ζ ((trajInnovCov S₀⁻¹ (N + 2)).toEuclideanLin ζ) := by
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin (trajDiffMatrix S (N + 2))
          (trajInnovCov S₀⁻¹ (N + 2)) x
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← invTrajectoryCov_eq_factorization] at h
        exact h.symm
      rw [hfac]
      have hexpand : inner ℝ ζ ((trajInnovCov S₀⁻¹ (N + 2)).toEuclideanLin ζ) =
          inner ℝ (slice ζ 0) (S₀⁻¹.toEuclideanLin (slice ζ 0)) +
            ∑ m : Fin (N + 1), ‖slice ζ m.succ‖ ^ 2 := by
        rw [inner_trajInnovCov_toEuclideanLin, Fin.sum_univ_succ,
          ite_eq_left (Fin.val_zero (N + 2))]
        congr 1
      rw [hexpand, Fin.sum_univ_succ, mul_add]
      have h0 : α * ‖slice ζ 0‖ ^ 2 ≤
          inner ℝ (slice ζ 0) (S₀⁻¹.toEuclideanLin (slice ζ 0)) :=
        (mul_le_mul_of_nonneg_right (min_le_right 1 μ₀) (sq_nonneg _)).trans
          (eigenvalues_min_le_inner_of_isHermitian hHermInv (slice ζ 0))
      have h1 : α * ∑ m : Fin (N + 1), ‖slice ζ m.succ‖ ^ 2 ≤
          ∑ m : Fin (N + 1), ‖slice ζ m.succ‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left 1 μ₀)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _)
      exact add_le_add h0 h1
    have hx_eq : x = (trajPropMatrix S (N + 2)).toEuclideanLin ζ := by
      ext p
      simp only [ζ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        trajPropMatrix_mul_trajDiffMatrix, Matrix.one_mulVec]
    let w : Fin (N + 2) → Fin (N + 2) → ℝ := fun n k ↦
      if k.1 ≤ n.1 then s ^ (n.1 - k.1) else 0
    have hw_nonneg : ∀ n k, 0 ≤ w n k := fun n k ↦ by
      dsimp [w]
      split_ifs
      · exact pow_nonneg hs_pos.le _
      · exact le_refl 0
    have hgeom_sum : Summable (fun j : ℕ ↦ s ^ j) :=
      summable_geometric_of_lt_one hs_pos.le hs_lt_one
    have hgeom_tsum : (∑' j : ℕ, s ^ j) = (1 - s)⁻¹ :=
      tsum_geometric_of_lt_one hs_pos.le hs_lt_one
    have hw_row : ∀ n : Fin (N + 2), ∑ h : Fin (N + 2), w n h ≤ (1 - s)⁻¹ := fun n ↦ by
      let Sset := Finset.univ.filter (fun h : Fin (N + 2) ↦ h.1 ≤ n.1)
      have hsum_eq : (∑ h : Fin (N + 2), w n h) = ∑ h ∈ Sset, s ^ (n.1 - h.1) := by
        dsimp [w, Sset]
        rw [Finset.sum_filter]
      rw [hsum_eq]
      have hinj : Set.InjOn (fun h : Fin (N + 2) ↦ n.1 - h.1) Sset := by
        intro h₁ hh₁ h₂ hh₂ heq
        simp only [Sset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
        dsimp at heq
        exact Fin.ext (by omega)
      rw [← Finset.sum_image hinj, ← hgeom_tsum]
      exact hgeom_sum.sum_le_tsum _ fun j _ ↦ pow_nonneg hs_pos.le j
    have hw_col : ∀ k : Fin (N + 2), ∑ n : Fin (N + 2), w n k ≤ (1 - s)⁻¹ := fun k ↦ by
      let Tset := Finset.univ.filter (fun n : Fin (N + 2) ↦ k.1 ≤ n.1)
      have hsum_eq : (∑ n : Fin (N + 2), w n k) = ∑ n ∈ Tset, s ^ (n.1 - k.1) := by
        dsimp [w, Tset]
        rw [Finset.sum_filter]
      rw [hsum_eq]
      have hinj : Set.InjOn (fun n : Fin (N + 2) ↦ n.1 - k.1) Tset := by
        intro n₁ hn₁ n₂ hn₂ heq
        simp only [Tset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
        dsimp at heq
        exact Fin.ext (by omega)
      rw [← Finset.sum_image hinj, ← hgeom_tsum]
      exact hgeom_sum.sum_le_tsum _ fun j _ ↦ pow_nonneg hs_pos.le j
    have hslice_bound : ∀ n : Fin (N + 2),
        ‖slice x n‖ ≤ c * ∑ k : Fin (N + 2), w n k * ‖slice ζ k‖ := fun n ↦ by
      have hslice_eq : slice x n = ∑ k : Fin (N + 2),
          if k.1 ≤ n.1 then (S ^ (n.1 - k.1)).toEuclideanLin (slice ζ k) else 0 := by
        ext a
        rw [hx_eq]
        simp only [slice, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        change (∑ k : Fin (N + 2), ∑ b : Fin d,
            trajPropMatrix S (N + 2) (n, a) (k, b) * ζ.ofLp (k, b)) =
          (∑ k : Fin (N + 2), if k.1 ≤ n.1 then
            (S ^ (n.1 - k.1)).toEuclideanLin (WithLp.toLp 2 fun a_1 ↦ ζ.ofLp (k, a_1))
            else 0).ofLp a
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkn : k.1 ≤ n.1
        · simp only [trajPropMatrix, Matrix.of_apply, hkn, ↓reduceIte, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct]
        · simp only [trajPropMatrix, Matrix.of_apply, hkn, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, PiLp.zero_apply]
      rw [hslice_eq, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      by_cases hkn : k.1 ≤ n.1
      · simp only [w, hkn, ↓reduceIte]
        open scoped Matrix.Norms.L2Operator in
        have hop := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (S ^ (n.1 - k.1))) (slice ζ k)
        open scoped Matrix.Norms.L2Operator in
        rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
        calc ‖(S ^ (n.1 - k.1)).toEuclideanLin (slice ζ k)‖
            ≤ ‖S ^ (n.1 - k.1)‖ * ‖slice ζ k‖ := hop
          _ ≤ (c * s ^ (n.1 - k.1)) * ‖slice ζ k‖ :=
              mul_le_mul_of_nonneg_right (hpow (n.1 - k.1)) (norm_nonneg _)
          _ = c * (s ^ (n.1 - k.1) * ‖slice ζ k‖) := by ring
      · simp only [w, hkn, ↓reduceIte, norm_zero, zero_mul, mul_zero, le_refl]
    have hx_norm_le : ‖x‖ ^ 2 ≤
        (c ^ 2 / (1 - s) ^ 2) * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 := by
      rw [hnorm_slice x]
      have hsq_n : ∀ n : Fin (N + 2),
          ‖slice x n‖ ^ 2 ≤
            c ^ 2 * (1 - s)⁻¹ * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k := fun n ↦ by
        have h1 : ‖slice x n‖ ^ 2 ≤
            (c * ∑ k : Fin (N + 2), w n k * ‖slice ζ k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hslice_bound n) 2
        have h2 : (∑ k : Fin (N + 2), w n k * ‖slice ζ k‖) ^ 2 ≤
            (1 - s)⁻¹ * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k := by
          rw [sq, Finset.sum_mul_sum]
          have hamgm :
              (∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                (w n h * ‖slice ζ h‖) * (w n k * ‖slice ζ k‖)) ≤
              ∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                w n h * w n k * ((‖slice ζ h‖ ^ 2 + ‖slice ζ k‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have hwhk : 0 ≤ w n h * w n k := mul_nonneg (hw_nonneg n h) (hw_nonneg n k)
            have hsq_diff : 0 ≤ (‖slice ζ h‖ - ‖slice ζ k‖) ^ 2 := sq_nonneg _
            have huv : ‖slice ζ h‖ * ‖slice ζ k‖ ≤
                (‖slice ζ h‖ ^ 2 + ‖slice ζ k‖ ^ 2) / 2 := by linarith
            calc (w n h * ‖slice ζ h‖) * (w n k * ‖slice ζ k‖)
                = (w n h * w n k) * (‖slice ζ h‖ * ‖slice ζ k‖) := by ring
              _ ≤ (w n h * w n k) * ((‖slice ζ h‖ ^ 2 + ‖slice ζ k‖ ^ 2) / 2) :=
                  mul_le_mul_of_nonneg_left huv hwhk
          have hsym_sum :
              (∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                w n h * w n k * ((‖slice ζ h‖ ^ 2 + ‖slice ζ k‖ ^ 2) / 2)) =
              (∑ h : Fin (N + 2), w n h) *
                ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k := by
            have hsplit_add :
                (∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                  w n h * w n k * ((‖slice ζ h‖ ^ 2 + ‖slice ζ k‖ ^ 2) / 2)) =
                (1 / 2 : ℝ) * (∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                  (w n h * ‖slice ζ h‖ ^ 2) * w n k) +
                (1 / 2 : ℝ) * (∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                  w n h * (‖slice ζ k‖ ^ 2 * w n k)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsplit_add, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
            have hcomm : (∑ h : Fin (N + 2), w n h * ‖slice ζ h‖ ^ 2) =
                ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k :=
              Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
            rw [hcomm]
            ring
          calc (∑ h : Fin (N + 2), ∑ k : Fin (N + 2),
                (w n h * ‖slice ζ h‖) * (w n k * ‖slice ζ k‖))
              ≤ (∑ h : Fin (N + 2), w n h) *
                  ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k := hamgm.trans_eq hsym_sum
            _ ≤ (1 - s)⁻¹ * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k :=
                mul_le_mul_of_nonneg_right (hw_row n)
                  (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hw_nonneg n k))
        calc ‖slice x n‖ ^ 2
            ≤ c ^ 2 * (∑ k : Fin (N + 2), w n k * ‖slice ζ k‖) ^ 2 := by
                simpa [mul_pow] using h1
          _ ≤ c ^ 2 * ((1 - s)⁻¹ * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
          _ = c ^ 2 * (1 - s)⁻¹ * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k := by ring
      calc (∑ n : Fin (N + 2), ‖slice x n‖ ^ 2)
          ≤ ∑ n : Fin (N + 2),
              c ^ 2 * (1 - s)⁻¹ * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * w n k :=
              Finset.sum_le_sum fun n _ ↦ hsq_n n
        _ = c ^ 2 * (1 - s)⁻¹ *
              ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * (∑ n : Fin (N + 2), w n k) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ c ^ 2 * (1 - s)⁻¹ *
              ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 * (1 - s)⁻¹ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (hw_col k) (sq_nonneg _)
        _ = (c ^ 2 / (1 - s) ^ 2) * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 := by
              rw [← Finset.sum_mul]
              field_simp [h1s_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hx_norm_le hσ_pos.le
    have hcancel : σ * (c ^ 2 / (1 - s) ^ 2) = α := by
      dsimp [σ]
      field_simp [hc_pos.ne', h1s_pos.ne']
    calc σ * ‖x‖ ^ 2
        ≤ σ * ((c ^ 2 / (1 - s) ^ 2) * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2) := hmul
      _ = α * ∑ k : Fin (N + 2), ‖slice ζ k‖ ^ 2 := by rw [← mul_assoc, hcancel]
      _ ≤ inner ℝ x ((invTrajectoryCov S S₀ N).toEuclideanLin x) := hnum_ge
  rw [rayleighMin_def]
  have hne : ((fun z : EuclideanSpace ℂ (Fin (N + 2) × Fin d) ↦
      (inner ℂ z (((invTrajectoryCov S S₀ N).map Complex.ofRealHom).toEuclideanLin z)).re /
        ‖z‖ ^ 2) '' {z | z ≠ 0}).Nonempty := by
    let p₀ : Fin (N + 2) × Fin d := (0, ⟨0, NeZero.pos d⟩)
    let z₀ : EuclideanSpace ℂ (Fin (N + 2) × Fin d) := PiLp.single 2 p₀ 1
    have hz₀ : z₀ ≠ 0 := by
      intro h0
      have h1 : z₀.ofLp p₀ = 0 := by simp [h0]
      simp [z₀] at h1
    exact ⟨_, ⟨z₀, hz₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [le_div_iff₀ hz_pos, re_inner_complex_ofReal_eq, norm_sq_complex_eq_re_add_im, mul_add]
  exact add_le_add (hreal_bound _) (hreal_bound _)

end TrajectoryMatricesAndSigma

end Papers.arxiv_2204_08059

