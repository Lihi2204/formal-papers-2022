module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Xie, Yongpeng Wu, Jianping An,
   Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, Chengshan Xiao, "Massive Unsourced
   Random Access: Exploiting Angular Domain Sparsity", arXiv:2202.08096 (v1),
   https://arxiv.org/abs/2202.08096. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_08096.BayesianMRF
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import PaperLib.Probability.Distributions.ChiSquaredLimit
import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# EM Parameter Updates, State Evolution, and Asymptotic Analysis

Formalization of Sections IV.D–E and Appendix C of Xie, Wu, An, Gao, Zhang, Xing, Wong, and Xiao,
*Massive Unsourced Random Access: Exploiting Angular Domain Sparsity* (`arXiv:2202.08096v1`),
under standard Lean axioms.

## Main declarations

- **EM noise-variance M-step (§IV.D)**: `emNoiseVarUpdate`, `emNoiseVarTermQ`, `emNoiseVarQ`,
  `emInitNoiseVar`, `integral_log_gaussianPDFReal_eq_emNoiseVarTermQ`, `hasDerivAt_emNoiseVarTermQ`,
  `hasDerivAt_emNoiseVarQ`, `deriv_emNoiseVarQ_at_emNoiseVarUpdate`,
  `emNoiseVarQ_le_emNoiseVarUpdate`, `emNoiseVarQ_eq_iff_eq_emNoiseVarUpdate`, `emInitNoiseVar_pos`.
- **EM Laplace-rate M-step (§IV.D)**: `postActiveProb`, `postAbsMean`, `emLambdaTermQ`,
  `emLambdaQ`, `emLambdaRepaired`, `emLambdaPaper`,
  `measureReal_compl_zero_bernoulliLaplacePosterior`, `integral_abs_bernoulliLaplacePosterior`,
  `integral_compl_zero_log_laplacePDFReal_bernoulliLaplacePosterior`, `emLambdaRepaired_pos`,
  `hasDerivAt_emLambdaTermQ`, `hasDerivAt_emLambdaQ`, `deriv_emLambdaQ_at_emLambdaRepaired`,
  `emLambdaQ_le_emLambdaRepaired`, `emLambdaQ_eq_iff_eq_emLambdaRepaired`,
  `postActiveProb_lt_rho_at_zero`, `emLambdaPaper_ne_emLambdaRepaired_at_zero`.
- **State evolution and Proposition 1 (§IV.E)**: `stateEvolutionStep`, `stateEvolutionIter`,
  `seDenoiserMSE`, `prop1_conditional_likelihood`.
- **Corollary 1, Appendix C, and asymptotic tails (§IV.E, App. C)**:
  `inactive_tail_eq_regularizedUpperGamma`, `inactive_pdf_integral_eq_regularizedUpperGamma`,
  `tendsto_regularizedUpperGamma_mul_atTop`, `tendsto_inactive_tail_atTop`,
  `expected_sq_norm_stdComplexGaussian`, `expected_sq_norm_scaledComplexGaussian`,
  `cor1_threshold_expectation_ne`, `cor1_unscaled_threshold_not_tendsto_zero`, `pupe`,
  `pupe_ne_inactive_false_alarm_witness`.
- **Intended-domain witness**: `intended_domain_witness_em_se_asymptotics`.

## Source correspondence

From `arXiv:2202.08096v1` (`text.tex`):
- Section IV.D, eqs. (34), (36)–(38) (`\eqref{EMsigma}`, `\eqref{deri_sigma1}`,
  `\eqref{deri_sigma2}`, `\eqref{sigma}`) and Algorithm 1 line 2 / eq. on line 412:
  `emNoiseVarUpdate`, `emNoiseVarTermQ`, `emNoiseVarQ`, `emInitNoiseVar`,
  `emNoiseVarQ_le_emNoiseVarUpdate`, `emNoiseVarQ_eq_iff_eq_emNoiseVarUpdate`.
- Section IV.D, eqs. (35), (39)–(41) (`\eqref{EMlambda}`, `\eqref{deri_lambda}`, `\eqref{lambda}`):
  `postActiveProb`, `postAbsMean`, `emLambdaTermQ`, `emLambdaQ`, `emLambdaRepaired`,
  `emLambdaPaper`, `emLambdaQ_le_emLambdaRepaired`.
- Section IV.E, eq. (42) (state evolution) and Proposition 1 (eq. (43), `\eqref{pro1}`):
  `stateEvolutionStep`, `stateEvolutionIter`, `seDenoiserMSE`, `prop1_conditional_likelihood`.
- Section IV.E, Corollary 1 (eqs. (44)–(45)) and Appendix C (eqs. (74)–(77)):
  `inactive_tail_eq_regularizedUpperGamma`, `inactive_pdf_integral_eq_regularizedUpperGamma`,
  `tendsto_regularizedUpperGamma_mul_atTop`, `tendsto_inactive_tail_atTop`, `pupe`.

## Formalization Notes

4. **EM update for the Laplace rate `\lambda`** (`arXiv:2202.08096v1`, Section IV.D, eqs.
   (40)–(41), `\eqref{deri_lambda}`–`\eqref{lambda}`): integrating `(1 / \lambda - |x_{jm}|)`
   against the Bernoulli–Laplace posterior over `x_{jm} \neq 0` yields a numerator summing the
   posterior activity probabilities `postActiveProb r_{jm} \mu^r_{jm} \rho_{jm} \lambda` rather
   than the MRF prior weights `\rho_{jm}` (`emLambdaRepaired` vs. `emLambdaPaper`). Whenever
   `r = 0`, `\mu_r > 0`, `\lambda > 0`, and `\rho \in (0, 1)`, `postActiveProb 0 \mu_r \rho \lambda
   < \rho` (`postActiveProb_lt_rho_at_zero`), and on the 1×1 witness `(r = 0, \mu_r = 1,
   \rho = 1/2, \lambda = 1)`, `emLambdaRepaired < emLambdaPaper` and the M-step derivative does not
   vanish at `emLambdaPaper` (`emLambdaPaper_ne_emLambdaRepaired_at_zero`).
5. **Corollary 1 threshold expectation and PUPE identification** (`arXiv:2202.08096v1`, Section
   IV.E, Corollary 1 eqs. (44)–(45), and Appendix C eq. (74)):
   (a) Corollary 1 writes `\upsilon = c \mathbb{E}\{\|v\|^2\} = c M \varrho^2` for `v \sim
   \mathcal{CN}(0, I_M)`. Actually `\mathbb{E}\{\|v\|^2\} = M`
   (`expected_sq_norm_stdComplexGaussian`) while `\mathbb{E}\{\|\varrho v\|^2\} = M \varrho^2`
   (`expected_sq_norm_scaledComplexGaussian`). For `M \ge 1`, `c \neq 0`, and `\varrho^2 \neq 1`,
   `c M \neq c M \varrho^2` (`cor1_threshold_expectation_ne`), and with `\upsilon_M = c M` and
   `\varrho = \sqrt{2 c}` the tail `Q(M, \upsilon_M \varrho^{-2}) = Q(M, M/2)` converges to `1`
   rather than `0` (`cor1_unscaled_threshold_not_tendsto_zero`).
   (b) Corollary 1 equates `PUPE = \mathbb{E}\{|\mathcal{A}_a \setminus \mathcal{X}| /
   |\mathcal{A}_a|\}` with `Q(M, \upsilon \varrho^{-2})`. The integral `\int_{\|\hat{x}\|^2 >
   \upsilon} p(\hat{x} \mid x = 0) d\hat{x} = Q(M, \upsilon \varrho^{-2})` is the per-inactive
   false-alarm probability (`inactive_tail_eq_regularizedUpperGamma`), whereas `PUPE` measures
   active-codeword misdetections (`pupe_ne_inactive_false_alarm_witness`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2202_08096

/-! ### 1. EM M-Step Optimality for Noise Variance `σ²` (§IV.D) -/

section NoiseVarEM

/-- EM M-step update for the noise variance `σ²` (`\eqref{sigma}`). -/
def emNoiseVarUpdate {N M : ℕ} (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ) : ℝ :=
  (∑ n, ∑ m, ((Y n m - zHat n m) ^ 2 + muZ n m)) / ((2 * N * M : ℕ) : ℝ)

/-- Unfolding lemma for `emNoiseVarUpdate`. -/
lemma emNoiseVarUpdate_def {N M : ℕ} (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ) :
    emNoiseVarUpdate Y zHat muZ =
      (∑ n, ∑ m, ((Y n m - zHat n m) ^ 2 + muZ n m)) / ((2 * N * M : ℕ) : ℝ) := rfl

/-- Single-entry EM Q-function `E_{z ~ N(zHat, muZ)}[ln N(y; z, v)]` for noise variance `v`. -/
def emNoiseVarTermQ (y zHat muZ v : ℝ) : ℝ :=
  -(Real.log (2 * Real.pi * v) + ((y - zHat) ^ 2 + muZ) / v) / 2

/-- Unfolding lemma for `emNoiseVarTermQ`. -/
lemma emNoiseVarTermQ_def (y zHat muZ v : ℝ) :
    emNoiseVarTermQ y zHat muZ v =
      -(Real.log (2 * Real.pi * v) + ((y - zHat) ^ 2 + muZ) / v) / 2 := rfl

/-- Full-matrix EM Q-objective `\sum_{n,m} E[ln p(y_{nm} | z_{nm}; v)]` (`\eqref{EMsigma}`). -/
def emNoiseVarQ {N M : ℕ} (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ) (v : ℝ) : ℝ :=
  ∑ n : Fin (2 * N), ∑ m : Fin M, emNoiseVarTermQ (Y n m) (zHat n m) (muZ n m) v

/-- Unfolding lemma for `emNoiseVarQ`. -/
lemma emNoiseVarQ_def {N M : ℕ} (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ) (v : ℝ) :
    emNoiseVarQ Y zHat muZ v =
      ∑ n : Fin (2 * N), ∑ m : Fin M, emNoiseVarTermQ (Y n m) (zHat n m) (muZ n m) v := rfl

/-- Positivity of `emNoiseVarUpdate` when `N, M > 0`, posterior variances `muZ` are nonnegative,
and at least one entry has positive residual energy `(Y n m - zHat n m)^2 + muZ n m`. -/
lemma emNoiseVarUpdate_pos {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ) (hmu : ∀ n m, 0 ≤ muZ n m)
    (hne : ∃ n m, 0 < (Y n m - zHat n m) ^ 2 + muZ n m) :
    0 < emNoiseVarUpdate Y zHat muZ := by
  rw [emNoiseVarUpdate_def]
  have hden : (0 : ℝ) < ((2 * N * M : ℕ) : ℝ) := by positivity
  obtain ⟨n₀, m₀, hpos₀⟩ := hne
  have hsum : 0 < ∑ n : Fin (2 * N), ∑ m : Fin M, ((Y n m - zHat n m) ^ 2 + muZ n m) :=
    Finset.sum_pos'
      (fun n _ ↦ Finset.sum_nonneg fun m _ ↦ by linarith [sq_nonneg (Y n m - zHat n m), hmu n m])
      ⟨n₀, Finset.mem_univ n₀, Finset.sum_pos'
        (fun m _ ↦ by linarith [sq_nonneg (Y n₀ m - zHat n₀ m), hmu n₀ m])
        ⟨m₀, Finset.mem_univ m₀, hpos₀⟩⟩
  exact div_pos hsum hden

/-- Positivity of `emNoiseVarUpdate` when `N, M > 0` and all posterior variances are positive. -/
lemma emNoiseVarUpdate_pos_of_pos {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ) (hmu : ∀ n m, 0 < muZ n m) :
    0 < emNoiseVarUpdate Y zHat muZ := by
  refine emNoiseVarUpdate_pos hN hM Y zHat muZ (fun n m ↦ (hmu n m).le) ?_
  let n0 : Fin (2 * N) := ⟨0, by omega⟩
  let m0 : Fin M := ⟨0, hM⟩
  exact ⟨n0, m0, by linarith [sq_nonneg (Y n0 m0 - zHat n0 m0), hmu n0 m0]⟩

/-- Exact Gaussian E-step expectation for a single observation coordinate:
`∫ z, ln N(y; z, v) dN(z; zHat, muZ) = emNoiseVarTermQ y zHat muZ v`. -/
theorem integral_log_gaussianPDFReal_eq_emNoiseVarTermQ (y zHat : ℝ) {muZ v : ℝ}
    (hmu : 0 ≤ muZ) (hv : 0 < v) :
    ∫ z : ℝ, Real.log (gaussianPDFReal z v.toNNReal y) ∂gaussianReal zHat muZ.toNNReal =
      emNoiseVarTermQ y zHat muZ v := by
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have hmu_coe : (muZ.toNNReal : ℝ) = muZ := Real.coe_toNNReal muZ hmu
  have hlog : ∀ z : ℝ, Real.log (gaussianPDFReal z v.toNNReal y) =
      -(Real.log (2 * Real.pi * v) / 2) - (y ^ 2 - 2 * y * z + z ^ 2) / (2 * v) := by
    intro z
    rw [gaussianPDFReal_def]; dsimp only; rw [hv_coe]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    ring
  simp_rw [hlog]
  let ν := gaussianReal zHat muZ.toNNReal
  have h1 : Integrable (fun _ : ℝ ↦ -(Real.log (2 * Real.pi * v) / 2)) ν := integrable_const _
  have hid : Integrable (fun z : ℝ ↦ z) ν :=
    (memLp_id_gaussianReal' (μ := zHat) (v := muZ.toNNReal) 2 ENNReal.ofNat_ne_top).integrable
      (by norm_num)
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) ν :=
    (memLp_id_gaussianReal' (μ := zHat) (v := muZ.toNNReal) 2 ENNReal.ofNat_ne_top).integrable_sq
  have hlin : Integrable (fun z : ℝ ↦ y ^ 2 - 2 * y * z) ν :=
    (integrable_const (y ^ 2)).sub (hid.const_mul (2 * y))
  have hquad : Integrable (fun z : ℝ ↦ (y ^ 2 - 2 * y * z + z ^ 2) / (2 * v)) ν :=
    (hlin.add hsq).div_const (2 * v)
  have hsum_int : ∫ z : ℝ, (y ^ 2 - 2 * y * z + z ^ 2) ∂ν =
      (y ^ 2 - 2 * y * zHat) + (muZ + zHat ^ 2) := by
    rw [integral_add hlin hsq,
      integral_sub (f := fun _ ↦ y ^ 2) (g := fun z ↦ 2 * y * z)
        (integrable_const (y ^ 2)) (hid.const_mul (2 * y)),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal, hmu_coe]
  rw [integral_sub h1 hquad, integral_const, probReal_univ, one_smul, integral_div,
    hsum_int, emNoiseVarTermQ_def]
  field_simp; ring

/-- Derivative of the single-entry EM noise-variance Q-term w.r.t. `v > 0`
(`\eqref{deri_sigma2}`). -/
theorem hasDerivAt_emNoiseVarTermQ (y zHat muZ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (emNoiseVarTermQ y zHat muZ)
      ((1 / (2 * v)) * (((y - zHat) ^ 2 + muZ) / v - 1)) v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (2 * Real.pi * t)) (v⁻¹) v := by
    have hm : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) v := by
      simpa using (hasDerivAt_id' v).const_mul (2 * Real.pi)
    convert hm.log (by positivity : 2 * Real.pi * v ≠ 0) using 1; field_simp
  have h2 : HasDerivAt (fun t : ℝ ↦ ((y - zHat) ^ 2 + muZ) / t)
      (-((y - zHat) ^ 2 + muZ) / v ^ 2) v := by
    convert (hasDerivAt_inv hv.ne').const_mul ((y - zHat) ^ 2 + muZ) using 1
    · ext t; ring
    · ring
  convert (h1.add h2).neg.div_const 2 using 1
  · ext t; exact emNoiseVarTermQ_def y zHat muZ t
  · field_simp; ring

/-- Derivative of the full EM noise-variance Q-objective w.r.t. `v > 0` (`\eqref{deri_sigma1}`). -/
theorem hasDerivAt_emNoiseVarQ {N M : ℕ} (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (emNoiseVarQ Y zHat muZ)
      (∑ n : Fin (2 * N), ∑ m : Fin M,
        (1 / (2 * v)) * (((Y n m - zHat n m) ^ 2 + muZ n m) / v - 1)) v := by
  have hfn : emNoiseVarQ Y zHat muZ =
      fun t ↦ ∑ n : Fin (2 * N), ∑ m : Fin M, emNoiseVarTermQ (Y n m) (zHat n m) (muZ n m) t := by
    ext t; exact emNoiseVarQ_def Y zHat muZ t
  rw [hfn]
  exact HasDerivAt.fun_sum fun n _ ↦
    HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_emNoiseVarTermQ (Y n m) (zHat n m) (muZ n m) hv

/-- First-order optimality condition: `deriv (emNoiseVarQ Y zHat muZ)` vanishes at
`emNoiseVarUpdate Y zHat muZ` (`\eqref{deri_sigma1}`). -/
theorem deriv_emNoiseVarQ_at_emNoiseVarUpdate {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ)
    (hvStar : 0 < emNoiseVarUpdate Y zHat muZ) :
    deriv (emNoiseVarQ Y zHat muZ) (emNoiseVarUpdate Y zHat muZ) = 0 := by
  rw [(hasDerivAt_emNoiseVarQ Y zHat muZ hvStar).deriv]
  have hD : (0 : ℝ) < ((2 * N * M : ℕ) : ℝ) := by positivity
  have hS : ∑ n : Fin (2 * N), ∑ m : Fin M, ((Y n m - zHat n m) ^ 2 + muZ n m) =
      ((2 * N * M : ℕ) : ℝ) * emNoiseVarUpdate Y zHat muZ := by
    rw [emNoiseVarUpdate_def, mul_div_cancel₀ _ hD.ne']
  have hinner : ∀ n : Fin (2 * N),
      ∑ m : Fin M, (1 / (2 * emNoiseVarUpdate Y zHat muZ)) *
          (((Y n m - zHat n m) ^ 2 + muZ n m) / emNoiseVarUpdate Y zHat muZ - 1) =
        (1 / (2 * emNoiseVarUpdate Y zHat muZ)) *
          ((∑ m : Fin M, ((Y n m - zHat n m) ^ 2 + muZ n m)) /
            emNoiseVarUpdate Y zHat muZ - (M : ℝ)) := fun n ↦ by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS]
  push_cast
  field_simp [hvStar.ne']
  ring

private lemma emNoiseVarQ_sub_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ)
    (hvStar : 0 < emNoiseVarUpdate Y zHat muZ) {v : ℝ} (hv : 0 < v) :
    emNoiseVarQ Y zHat muZ (emNoiseVarUpdate Y zHat muZ) - emNoiseVarQ Y zHat muZ v =
      (((2 * N * M : ℕ) : ℝ) / 2) *
        (emNoiseVarUpdate Y zHat muZ / v - 1 - Real.log (emNoiseVarUpdate Y zHat muZ / v)) := by
  let vStar := emNoiseVarUpdate Y zHat muZ
  let D : ℝ := ((2 * N * M : ℕ) : ℝ)
  let S : ℝ := ∑ n : Fin (2 * N), ∑ m : Fin M, ((Y n m - zHat n m) ^ 2 + muZ n m)
  have hD : 0 < D := by positivity
  have hS : S = D * vStar := by
    dsimp only [vStar, S, D]
    rw [emNoiseVarUpdate_def, mul_div_cancel₀ _ hD.ne']
  have hQ : ∀ t > 0, emNoiseVarQ Y zHat muZ t = -(D * Real.log (2 * Real.pi * t) + S / t) / 2 :=
    fun t _ ↦ by
      rw [emNoiseVarQ_def]
      simp_rw [emNoiseVarTermQ_def, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div]
      simp only [Nat.cast_mul, Nat.cast_ofNat, D, S]
      field_simp [hD.ne']
  have hlog : Real.log (2 * Real.pi * vStar) - Real.log (2 * Real.pi * v) =
      Real.log (vStar / v) := by
    rw [Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hvStar.ne',
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hv.ne',
      Real.log_div hvStar.ne' hv.ne']
    ring
  calc emNoiseVarQ Y zHat muZ vStar - emNoiseVarQ Y zHat muZ v
      = -(D * Real.log (2 * Real.pi * vStar) + (D * vStar) / vStar) / 2 -
          (-(D * Real.log (2 * Real.pi * v) + (D * vStar) / v) / 2) := by
        rw [hQ vStar hvStar, hQ v hv, hS]
    _ = (D / 2) * (vStar / v - 1 - (Real.log (2 * Real.pi * vStar) -
          Real.log (2 * Real.pi * v))) := by
        rw [mul_div_cancel_right₀ D hvStar.ne']
        ring
    _ = (D / 2) * (vStar / v - 1 - Real.log (vStar / v)) := by rw [hlog]

/-- Global optimality of `emNoiseVarUpdate`: for all `v > 0`,
`emNoiseVarQ Y zHat muZ v ≤ emNoiseVarQ Y zHat muZ (emNoiseVarUpdate Y zHat muZ)`. -/
theorem emNoiseVarQ_le_emNoiseVarUpdate {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ)
    (hvStar : 0 < emNoiseVarUpdate Y zHat muZ) {v : ℝ} (hv : 0 < v) :
    emNoiseVarQ Y zHat muZ v ≤ emNoiseVarQ Y zHat muZ (emNoiseVarUpdate Y zHat muZ) := by
  have hdiff := emNoiseVarQ_sub_eq hN hM Y zHat muZ hvStar hv
  have hD : (0 : ℝ) < ((2 * N * M : ℕ) : ℝ) / 2 := by positivity
  have hlog : Real.log (emNoiseVarUpdate Y zHat muZ / v) ≤ emNoiseVarUpdate Y zHat muZ / v - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hvStar hv)
  linarith [mul_nonneg hD.le (sub_nonneg.mpr hlog)]

/-- Uniqueness of the global EM maximizer `emNoiseVarUpdate` over `v > 0`. -/
theorem emNoiseVarQ_eq_iff_eq_emNoiseVarUpdate {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (Y zHat muZ : Matrix (Fin (2 * N)) (Fin M) ℝ)
    (hvStar : 0 < emNoiseVarUpdate Y zHat muZ) {v : ℝ} (hv : 0 < v) :
    emNoiseVarQ Y zHat muZ v = emNoiseVarQ Y zHat muZ (emNoiseVarUpdate Y zHat muZ) ↔
      v = emNoiseVarUpdate Y zHat muZ := by
  constructor
  · intro heq
    have hdiff := emNoiseVarQ_sub_eq hN hM Y zHat muZ hvStar hv
    rw [heq, sub_self] at hdiff
    have hD : (0 : ℝ) < ((2 * N * M : ℕ) : ℝ) / 2 := by positivity
    have hzero :
        emNoiseVarUpdate Y zHat muZ / v - 1 - Real.log (emNoiseVarUpdate Y zHat muZ / v) = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hD.ne'
    by_contra hne
    have hratio_ne : emNoiseVarUpdate Y zHat muZ / v ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hv.ne']
      exact fun h ↦ hne h.symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hvStar hv) hratio_ne
    linarith
  · rintro rfl; rfl

/-- Initial noise variance estimate `‖Y‖_F² / (2 M N (R + 1))` (Algorithm 1 line 2 & line 412). -/
def emInitNoiseVar {N M : ℕ} (Y : Matrix (Fin (2 * N)) (Fin M) ℝ) (R : ℝ) : ℝ :=
  ‖Y‖ ^ 2 / (2 * (M : ℝ) * (N : ℝ) * (R + 1))

/-- Explicit entrywise sum-of-squares formula for `emInitNoiseVar`. -/
lemma emInitNoiseVar_eq_sum_sq {N M : ℕ} (Y : Matrix (Fin (2 * N)) (Fin M) ℝ) (R : ℝ) :
    emInitNoiseVar Y R = (∑ n, ∑ m, (Y n m) ^ 2) / (2 * (M : ℝ) * (N : ℝ) * (R + 1)) := by
  rw [emInitNoiseVar, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Positivity of `emInitNoiseVar` when `0 < N`, `0 < M`, `0 ≤ R`, and `Y ≠ 0`. -/
lemma emInitNoiseVar_pos {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {Y : Matrix (Fin (2 * N)) (Fin M) ℝ} (hY : Y ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    0 < emInitNoiseVar Y R := by
  rw [emInitNoiseVar_eq_sum_sq]
  have hne : ∃ n m, Y n m ≠ 0 := by
    by_contra h
    push Not at h
    exact hY (Matrix.ext h)
  obtain ⟨n₀, m₀, h0⟩ := hne
  have hnum : 0 < ∑ n : Fin (2 * N), ∑ m : Fin M, (Y n m) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨n₀, Finset.mem_univ n₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero h0⟩⟩
  have hden : 0 < 2 * (M : ℝ) * (N : ℝ) * (R + 1) := by positivity
  exact div_pos hnum hden

end NoiseVarEM

/-! ### 2. EM M-Step Optimality for Laplace Rate `λ` & Erratum #4 (§IV.D) -/

section LaplaceRateEM

/-- Exact posterior activity probability `P(x ≠ 0 | Y; r, μ_r, ρ, λ)` under the Bernoulli–Laplace
posterior `bernoulliLaplacePosterior r μ_r ρ lam`. -/
def postActiveProb (r μ_r ρ lam : ℝ) : ℝ :=
  ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) / normConstIx r μ_r ρ lam

/-- Unfolding lemma for `postActiveProb`. -/
lemma postActiveProb_def (r μ_r ρ lam : ℝ) :
    postActiveProb r μ_r ρ lam =
      ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) / normConstIx r μ_r ρ lam := rfl

/-- `postActiveProb` lies strictly inside `(0, 1)` for `0 < μ_r`, `0 < lam`, and `ρ ∈ (0, 1)`. -/
lemma postActiveProb_mem_Ioo (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) : postActiveProb r μ_r ρ lam ∈ Set.Ioo 0 1 := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hg : 0 < gaussianPDFReal r μ_r.toNNReal 0 := gaussianPDFReal_pos r μ_r.toNNReal 0 hv
  have hIx : normConstIx r μ_r ρ lam =
      (1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 + ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) :=
    rfl
  have hnum : 0 < ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) :=
    mul_pos hρ.1 (add_pos (ixMinus_pos r hlam) (ixPlus_pos r hlam))
  have hden : 0 < normConstIx r μ_r ρ lam := normConstIx_pos r hμ hlam hρ
  have hrem : 0 < (1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 := mul_pos (sub_pos.mpr hρ.2) hg
  rw [postActiveProb_def, Set.mem_Ioo]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Strict positivity of `postActiveProb` for `0 < μ_r`, `0 < lam`, and `ρ ∈ (0, 1)`. -/
lemma postActiveProb_pos (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) : 0 < postActiveProb r μ_r ρ lam :=
  (postActiveProb_mem_Ioo r hμ hlam hρ).1

private lemma integrable_laplace_mul_gaussian (r : ℝ) {μ_r lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦
      TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) :=
  (integrable_gaussianPDFReal r μ_r.toNNReal).bdd_mul
    (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x),
        TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hlam)]
      have h2 : (2 * lam⁻¹)⁻¹ = lam / 2 := by field_simp
      rw [h2]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (abs_nonneg _)) (inv_nonneg.mpr hlam.le))))

/-- Exact nonzero mass `(bernoulliLaplacePosterior r μ_r ρ lam).real ({0}ᶜ) = postActiveProb`. -/
theorem measureReal_compl_zero_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ}
    (hμ : 0 < μ_r) (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    (bernoulliLaplacePosterior r μ_r ρ lam).real ({0}ᶜ) = postActiveProb r μ_r ρ lam := by
  have hIx_pos := normConstIx_pos r hμ hlam hρ
  have hbl : bernoulliLaplacePosterior r μ_r ρ lam =
      ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
          Measure.dirac 0 +
        volume.withDensity (fun x ↦
          ENNReal.ofReal (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam)) := rfl
  let f : ℝ → ℝ := fun x ↦
    ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ div_nonneg (mul_nonneg (mul_nonneg hρ.1.le
    (TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x))
    (gaussianPDFReal_nonneg r μ_r.toNNReal x)) hIx_pos.le
  have hf_int : Integrable f :=
    ((integrable_laplace_mul_gaussian r hlam).const_mul (ρ / normConstIx r μ_r ρ lam)).congr
      (ae_of_all _ fun x ↦ by simp only [f]; ring)
  have hf_eq : ∫ x, f x = postActiveProb r μ_r ρ lam := by
    rw [show f = fun x ↦ (ρ / normConstIx r μ_r ρ lam) *
        (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) by
        ext x; simp only [f]; ring,
      integral_const_mul, integral_laplacePDFReal_mul_gaussianPDFReal hμ hlam r, postActiveProb_def]
    ring
  have hset : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ({0}ᶜ) =
      ENNReal.ofReal (postActiveProb r μ_r ρ lam) := by
    rw [withDensity_apply _ (measurableSet_singleton 0).compl,
      Measure.restrict_eq_self_of_ae_mem ((volume : Measure ℝ).ae_ne 0),
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_eq]
  rw [measureReal_def, hbl, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton 0).compl, Set.indicator_of_notMem (by simp),
    mul_zero, zero_add]
  change (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ({0}ᶜ)).toReal = _
  rw [hset, ENNReal.toReal_ofReal (postActiveProb_pos r hμ hlam hρ).le]

/-- Closed-form posterior absolute first moment `E[|x| | Y; r, μ_r, ρ, λ]` (`\eqref{lambda}`
denominator term). -/
def postAbsMean (r μ_r ρ lam : ℝ) : ℝ :=
  let rM := rHatMinus r μ_r lam
  let rP := rHatPlus r μ_r lam
  let Ix := normConstIx r μ_r ρ lam
  (ρ / Ix) *
    (ixPlus r μ_r lam *
        (rP + μ_r * gaussianPDFReal rP μ_r.toNNReal 0 /
          cdf (gaussianReal 0 1) (rP / Real.sqrt μ_r)) -
      ixMinus r μ_r lam *
        (rM - μ_r * gaussianPDFReal rM μ_r.toNNReal 0 /
          cdf (gaussianReal 0 1) (-rM / Real.sqrt μ_r)))

/-- Unfolding lemma for `postAbsMean`. -/
lemma postAbsMean_def (r μ_r ρ lam : ℝ) :
    postAbsMean r μ_r ρ lam =
      (ρ / normConstIx r μ_r ρ lam) *
        (ixPlus r μ_r lam *
            (rHatPlus r μ_r lam + μ_r * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal 0 /
              cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r)) -
          ixMinus r μ_r lam *
            (rHatMinus r μ_r lam - μ_r * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal 0 /
              cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r))) := rfl

private lemma integrable_abs_mul_laplace_mul_gaussian (r μ_r lam : ℝ) (hlam : 0 < lam) :
    Integrable (fun x : ℝ ↦
      |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x)) := by
  have h1 : Integrable (fun x : ℝ ↦ x * gaussianPDFReal r μ_r.toNNReal x) := by
    by_cases hv : μ_r.toNNReal = 0
    · simp [hv]
    · have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal r μ_r.toNNReal) :=
        (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hid
      exact hid.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
  have h2 : Integrable (fun x : ℝ ↦ |x| * gaussianPDFReal r μ_r.toNNReal x) :=
    h1.norm.congr (ae_of_all _ fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)])
  exact (h2.bdd_mul (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x),
        TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hlam)]
      have hhalf : (2 * lam⁻¹)⁻¹ = lam / 2 := by field_simp
      rw [hhalf]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (abs_nonneg _)) (inv_nonneg.mpr hlam.le))))).congr
    (ae_of_all _ fun x ↦ by ring)

private lemma integral_abs_bernoulliLaplacePosterior_eq_split (r : ℝ) {μ_r ρ lam : ℝ}
    (hμ : 0 < μ_r) (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    ∫ x : ℝ, |x| ∂bernoulliLaplacePosterior r μ_r ρ lam =
      (ρ / normConstIx r μ_r ρ lam) *
        ((∫ x in Set.Iic 0, |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x)) +
          (∫ x in Set.Ioi 0, |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x))) := by
  have hIx := normConstIx_pos r hμ hlam hρ
  have hbl : bernoulliLaplacePosterior r μ_r ρ lam =
      ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
          Measure.dirac 0 +
        volume.withDensity (fun x ↦
          ENNReal.ofReal (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam)) := rfl
  let g : ℝ → ℝ := fun x ↦
    ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam
  have hmeas : AEMeasurable g volume :=
    (((measurable_const.mul (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹)).mul
      (measurable_gaussianPDFReal r μ_r.toNNReal)).div_const _).aemeasurable
  have hnn : 0 ≤ᵐ[volume] g := ae_of_all volume fun x ↦ div_nonneg (mul_nonneg
    (mul_nonneg hρ.1.le (TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x))
    (gaussianPDFReal_nonneg r μ_r.toNNReal x)) hIx.le
  have hint := integrable_abs_mul_laplace_mul_gaussian r μ_r lam hlam
  have hint_dirac : Integrable (fun x : ℝ ↦ |x|)
      (ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
        Measure.dirac 0) :=
    (integrable_dirac (by simp : ‖|(0 : ℝ)|‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
  have hint_cont : Integrable (fun x : ℝ ↦ |x|)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn]
    exact (hint.const_mul (ρ / normConstIx r μ_r ρ lam)).congr
      (ae_of_all _ fun x ↦ by simp only [g, smul_eq_mul]; ring)
  rw [hbl, integral_add_measure hint_dirac hint_cont, integral_smul_measure, integral_dirac,
    smul_eq_mul, abs_zero, mul_zero, zero_add,
    TauCeti.Probability.integral_withDensity_ofReal hmeas hnn]
  have hrw : (fun x : ℝ ↦ g x • |x|) = fun x : ℝ ↦ (ρ / normConstIx r μ_r ρ lam) *
      (|x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
        gaussianPDFReal r μ_r.toNNReal x)) := by
    ext x; simp only [g, smul_eq_mul]; ring
  rw [hrw, integral_const_mul, ← integral_add_compl (s := Set.Iic 0) measurableSet_Iic hint,
    Set.compl_Iic]

/-- Exact posterior absolute first moment:
`∫ x, |x| ∂bernoulliLaplacePosterior r μ_r ρ lam = postAbsMean r μ_r ρ lam`. -/
theorem integral_abs_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    ∫ x : ℝ, |x| ∂bernoulliLaplacePosterior r μ_r ρ lam = postAbsMean r μ_r ρ lam := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  rw [integral_abs_bernoulliLaplacePosterior_eq_split r hμ hlam hρ]
  let CM := lam / 2 * Real.exp (lam ^ 2 * μ_r / 2 + lam * r)
  let CP := lam / 2 * Real.exp (lam ^ 2 * μ_r / 2 - lam * r)
  have hM : ∫ x in Set.Iic 0,
      |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) =
      -(CM * (rHatMinus r μ_r lam * cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) -
        μ_r * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal 0)) := by
    rw [setIntegral_congr_fun measurableSet_Iic
        (g := fun x ↦ (-CM) * (x * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal x))
        (fun x hx ↦ by
          rw [abs_of_nonpos hx,
            laplacePDFReal_mul_gaussianPDFReal_of_nonpos hlam hx r μ_r.toNNReal, hcoe]
          dsimp only [CM]; ring),
      integral_const_mul, integral_Iic_zero_mul_gaussianPDFReal _ hv, hcoe]
    ring
  have hP : ∫ x in Set.Ioi 0,
      |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) =
      CP * (rHatPlus r μ_r lam * cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) +
        μ_r * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal 0) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun x ↦ CP * (x * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal x))
        (fun x (hx : 0 < x) ↦ by
          rw [abs_of_pos hx,
            laplacePDFReal_mul_gaussianPDFReal_of_nonneg hlam hx.le r μ_r.toNNReal, hcoe]
          dsimp only [CP]; ring),
      integral_const_mul, integral_Ioi_zero_mul_gaussianPDFReal _ hv, hcoe]
  have hPhiM : cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hPhiP : cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hIxM : ixMinus r μ_r lam =
      CM * cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) := rfl
  have hIxP : ixPlus r μ_r lam =
      CP * cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) := rfl
  rw [hM, hP, postAbsMean_def, hIxM, hIxP]
  dsimp only [CM, CP]
  simp only [neg_div] at hPhiM ⊢
  field_simp [hPhiM, hPhiP]
  ring

/-- Strict positivity of `postAbsMean` for `0 < μ_r`, `0 < lam`, and `ρ ∈ (0, 1)`. -/
lemma postAbsMean_pos (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) : 0 < postAbsMean r μ_r ρ lam := by
  rw [← integral_abs_bernoulliLaplacePosterior r hμ hlam hρ,
    integral_abs_bernoulliLaplacePosterior_eq_split r hμ hlam hρ]
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hIx := normConstIx_pos r hμ hlam hρ
  have hfac : 0 < ρ / normConstIx r μ_r ρ lam := div_pos hρ.1 hIx
  have hleft : 0 ≤ ∫ x in Set.Iic 0,
      |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) :=
    setIntegral_nonneg measurableSet_Iic fun x _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg _ _ _)
        (gaussianPDFReal_nonneg _ _ _))
  let f : ℝ → ℝ := fun x ↦
    |x| * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x)
  have hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x := fun x hx ↦
    mul_pos (abs_pos.mpr (ne_of_gt hx))
      (mul_pos (TauCeti.Probability.laplacePDFReal_pos (inv_pos.mpr hlam) 0 x)
        (gaussianPDFReal_pos r μ_r.toNNReal x hv))
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    (integrable_abs_mul_laplace_mul_gaussian r μ_r lam hlam).integrableOn
  have hright : 0 < ∫ x in Set.Ioi 0, f x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf_int).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hf_pos x hx).le
    · have hsup : Function.support f ∩ Set.Ioi 0 = Set.Ioi 0 :=
        Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos x h).ne', h⟩⟩
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  exact mul_pos hfac (add_pos_of_nonneg_of_pos hleft hright)

/-- Single-entry EM Q-term for the Laplace rate `η > 0` on the nonzero support `{0}ᶜ`:
`∫_{x ≠ 0} ln(laplacePDFReal 0 η⁻¹ x) dP(x | Y) = postActiveProb * ln(η / 2) - η * postAbsMean`. -/
def emLambdaTermQ (r μ_r ρ lam η : ℝ) : ℝ :=
  postActiveProb r μ_r ρ lam * Real.log (η / 2) - η * postAbsMean r μ_r ρ lam

/-- Unfolding lemma for `emLambdaTermQ`. -/
lemma emLambdaTermQ_def (r μ_r ρ lam η : ℝ) :
    emLambdaTermQ r μ_r ρ lam η =
      postActiveProb r μ_r ρ lam * Real.log (η / 2) - η * postAbsMean r μ_r ρ lam := rfl

/-- Full-matrix EM Q-objective for the Laplace rate `η > 0`. -/
def emLambdaQ {K M : ℕ} (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) (lam η : ℝ) : ℝ :=
  ∑ j : Fin K, ∑ m : Fin M, emLambdaTermQ (r j m) (μ_r j m) (ρ j m) lam η

/-- Unfolding lemma for `emLambdaQ`. -/
lemma emLambdaQ_def {K M : ℕ} (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) (lam η : ℝ) :
    emLambdaQ r μ_r ρ lam η =
      ∑ j : Fin K, ∑ m : Fin M, emLambdaTermQ (r j m) (μ_r j m) (ρ j m) lam η := rfl

/-- Exact posterior expectation on `{0}ᶜ` of `ln(laplacePDFReal 0 η⁻¹ x)` equals
`emLambdaTermQ r μ_r ρ lam η`. -/
theorem integral_compl_zero_log_laplacePDFReal_bernoulliLaplacePosterior (r : ℝ)
    {μ_r ρ lam η : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) (hη : 0 < η) :
    ∫ x in ({0}ᶜ : Set ℝ), Real.log (TauCeti.Probability.laplacePDFReal 0 η⁻¹ x)
        ∂bernoulliLaplacePosterior r μ_r ρ lam =
      emLambdaTermQ r μ_r ρ lam η := by
  let ν := bernoulliLaplacePosterior r μ_r ρ lam
  have hprob := isProbabilityMeasure_bernoulliLaplacePosterior r hμ hlam hρ
  have hlog : ∀ x : ℝ,
      Real.log (TauCeti.Probability.laplacePDFReal 0 η⁻¹ x) = Real.log (η / 2) - η * |x| := by
    intro x
    rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hη), sub_zero]
    have h2 : (2 * η⁻¹)⁻¹ = η / 2 := by field_simp
    have hexp : -|x| / η⁻¹ = -(η * |x|) := by field_simp
    rw [h2, hexp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [hlog]
  have hint_c : IntegrableOn (fun _ : ℝ ↦ Real.log (η / 2)) ({0}ᶜ : Set ℝ) ν :=
    (integrable_const _).integrableOn
  have hint_abs_full : Integrable (fun x : ℝ ↦ |x|) ν := by
    have hbl : ν = ENNReal.ofReal
        ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
          Measure.dirac 0 +
        volume.withDensity (fun x ↦ ENNReal.ofReal (ρ *
          TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x /
            normConstIx r μ_r ρ lam)) := rfl
    have hint_dirac : Integrable (fun x : ℝ ↦ |x|)
        (ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
          Measure.dirac 0) :=
      (integrable_dirac (by simp : ‖|(0 : ℝ)|‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
    have hIx := normConstIx_pos r hμ hlam hρ
    have hmeas : AEMeasurable (fun x : ℝ ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
        gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) volume :=
      (((measurable_const.mul (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹)).mul
        (measurable_gaussianPDFReal r μ_r.toNNReal)).div_const _).aemeasurable
    have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
        gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam :=
      ae_of_all _ fun x ↦ div_nonneg (mul_nonneg (mul_nonneg hρ.1.le
        (TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x))
        (gaussianPDFReal_nonneg r μ_r.toNNReal x)) hIx.le
    have hint_cont : Integrable (fun x : ℝ ↦ |x|)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ *
          TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x /
            normConstIx r μ_r ρ lam))) := by
      rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn]
      exact ((integrable_abs_mul_laplace_mul_gaussian r μ_r lam hlam).const_mul
        (ρ / normConstIx r μ_r ρ lam)).congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul]; ring)
    rw [hbl]
    exact hint_dirac.add_measure hint_cont
  have hint_abs : IntegrableOn (fun x : ℝ ↦ η * |x|) ({0}ᶜ : Set ℝ) ν :=
    (hint_abs_full.const_mul η).integrableOn
  have habs_compl : ∫ x in ({0}ᶜ : Set ℝ), |x| ∂ν = ∫ x : ℝ, |x| ∂ν := by
    have hs := integral_add_compl (s := ({0} : Set ℝ)) (measurableSet_singleton 0) hint_abs_full
    have h0 : ∫ x in ({0} : Set ℝ), |x| ∂ν = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) (measurableSet_singleton 0)
        (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]), integral_zero]
    linarith
  rw [integral_sub hint_c hint_abs, setIntegral_const, smul_eq_mul,
    measureReal_compl_zero_bernoulliLaplacePosterior r hμ hlam hρ,
    integral_const_mul, habs_compl, integral_abs_bernoulliLaplacePosterior r hμ hlam hρ,
    emLambdaTermQ_def, mul_comm (postActiveProb r μ_r ρ lam)]

/-- Repaired EM M-step update for the Laplace rate `\lambda`, using posterior activity
probabilities `postActiveProb` in the numerator (`Erratum #4`). -/
def emLambdaRepaired {K M : ℕ} (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) (lam : ℝ) : ℝ :=
  (∑ j : Fin K, ∑ m : Fin M, postActiveProb (r j m) (μ_r j m) (ρ j m) lam) /
    (∑ j : Fin K, ∑ m : Fin M, postAbsMean (r j m) (μ_r j m) (ρ j m) lam)

/-- Paper's stated EM M-step update (`\eqref{lambda}`), using prior weights `ρ` in the numerator. -/
def emLambdaPaper {K M : ℕ} (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) (lam : ℝ) : ℝ :=
  (∑ j : Fin K, ∑ m : Fin M, ρ j m) /
    (∑ j : Fin K, ∑ m : Fin M, postAbsMean (r j m) (μ_r j m) (ρ j m) lam)

private lemma sum_pos_of_pos_entries {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (f : Fin K → Fin M → ℝ) (hf : ∀ j m, 0 < f j m) :
    0 < ∑ j : Fin K, ∑ m : Fin M, f j m :=
  Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ (hf j m).le)
    ⟨⟨0, hK⟩, Finset.mem_univ _, Finset.sum_pos' (fun m _ ↦ (hf ⟨0, hK⟩ m).le)
      ⟨⟨0, hM⟩, Finset.mem_univ _, hf ⟨0, hK⟩ ⟨0, hM⟩⟩⟩

private lemma sum_postActiveProb_pos {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam : ℝ} (hμ : ∀ j m, 0 < μ_r j m)
    (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) :
    0 < ∑ j : Fin K, ∑ m : Fin M, postActiveProb (r j m) (μ_r j m) (ρ j m) lam :=
  sum_pos_of_pos_entries hK hM _ fun j m ↦ postActiveProb_pos (r j m) (hμ j m) hlam (hρ j m)

private lemma sum_postAbsMean_pos {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam : ℝ} (hμ : ∀ j m, 0 < μ_r j m)
    (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) :
    0 < ∑ j : Fin K, ∑ m : Fin M, postAbsMean (r j m) (μ_r j m) (ρ j m) lam :=
  sum_pos_of_pos_entries hK hM _ fun j m ↦ postAbsMean_pos (r j m) (hμ j m) hlam (hρ j m)

/-- Positivity of `emLambdaRepaired` for nonempty grids under `0 < μ_r`, `0 < lam`, `ρ ∈ (0, 1)`. -/
lemma emLambdaRepaired_pos {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam : ℝ} (hμ : ∀ j m, 0 < μ_r j m)
    (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) :
    0 < emLambdaRepaired r μ_r ρ lam :=
  div_pos (sum_postActiveProb_pos hK hM r μ_r ρ hμ hlam hρ)
    (sum_postAbsMean_pos hK hM r μ_r ρ hμ hlam hρ)

/-- Derivative of `emLambdaTermQ` w.r.t. `η > 0`. -/
theorem hasDerivAt_emLambdaTermQ (r μ_r ρ lam : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (emLambdaTermQ r μ_r ρ lam)
      (postActiveProb r μ_r ρ lam / η - postAbsMean r μ_r ρ lam) η := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / 2)) (η⁻¹) η := by
    have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) η :=
      (hasDerivAt_id' η).div_const 2
    convert hd.log (by positivity : η / 2 ≠ 0) using 1
    field_simp
  have h := (hlog.const_mul (postActiveProb r μ_r ρ lam)).sub
    ((hasDerivAt_id' η).mul_const (postAbsMean r μ_r ρ lam))
  convert h using 1
  · ext t; exact emLambdaTermQ_def r μ_r ρ lam t
  · ring

/-- Derivative of `emLambdaQ` w.r.t. `η > 0`. -/
theorem hasDerivAt_emLambdaQ {K M : ℕ} (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) (lam : ℝ)
    {η : ℝ} (hη : 0 < η) :
    HasDerivAt (emLambdaQ r μ_r ρ lam)
      ((∑ j : Fin K, ∑ m : Fin M, postActiveProb (r j m) (μ_r j m) (ρ j m) lam) / η -
        ∑ j : Fin K, ∑ m : Fin M, postAbsMean (r j m) (μ_r j m) (ρ j m) lam) η := by
  have hfn : emLambdaQ r μ_r ρ lam =
      fun t ↦ ∑ j : Fin K, ∑ m : Fin M, emLambdaTermQ (r j m) (μ_r j m) (ρ j m) lam t := by
    ext t; exact emLambdaQ_def r μ_r ρ lam t
  rw [hfn]
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
      hasDerivAt_emLambdaTermQ (r j m) (μ_r j m) (ρ j m) lam hη
  convert hsum using 1
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]

/-- First-order optimality condition: `deriv (emLambdaQ r μ_r ρ lam)` vanishes at
`emLambdaRepaired r μ_r ρ lam`. -/
theorem deriv_emLambdaQ_at_emLambdaRepaired {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam : ℝ} (hμ : ∀ j m, 0 < μ_r j m)
    (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) :
    deriv (emLambdaQ r μ_r ρ lam) (emLambdaRepaired r μ_r ρ lam) = 0 := by
  have hηStar := emLambdaRepaired_pos hK hM r μ_r ρ hμ hlam hρ
  have hA := sum_postActiveProb_pos hK hM r μ_r ρ hμ hlam hρ
  rw [(hasDerivAt_emLambdaQ r μ_r ρ lam hηStar).deriv, emLambdaRepaired,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne', sub_self]

private lemma emLambdaQ_sub_eq {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam η : ℝ}
    (hμ : ∀ j m, 0 < μ_r j m) (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) (hη : 0 < η) :
    let A := ∑ j : Fin K, ∑ m : Fin M, postActiveProb (r j m) (μ_r j m) (ρ j m) lam
    let ηStar := emLambdaRepaired r μ_r ρ lam
    emLambdaQ r μ_r ρ lam ηStar - emLambdaQ r μ_r ρ lam η =
      A * (η / ηStar - 1 - Real.log (η / ηStar)) := by
  intro A ηStar
  let B := ∑ j : Fin K, ∑ m : Fin M, postAbsMean (r j m) (μ_r j m) (ρ j m) lam
  have hηStar : 0 < ηStar := emLambdaRepaired_pos hK hM r μ_r ρ hμ hlam hρ
  have hB : 0 < B := sum_postAbsMean_pos hK hM r μ_r ρ hμ hlam hρ
  have hAB : A = ηStar * B := by
    dsimp only [ηStar, emLambdaRepaired, A, B]
    rw [div_mul_cancel₀ _ hB.ne']
  have hQ : ∀ t > 0, emLambdaQ r μ_r ρ lam t = A * Real.log (t / 2) - t * B := fun t _ ↦ by
    rw [emLambdaQ_def]
    simp_rw [emLambdaTermQ_def, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [A, B]
  have hlog : Real.log (ηStar / 2) - Real.log (η / 2) = -Real.log (η / ηStar) := by
    rw [Real.log_div hηStar.ne' two_ne_zero, Real.log_div hη.ne' two_ne_zero,
      Real.log_div hη.ne' hηStar.ne']
    ring
  calc emLambdaQ r μ_r ρ lam ηStar - emLambdaQ r μ_r ρ lam η
      = (ηStar * B * Real.log (ηStar / 2) - ηStar * B) -
          (ηStar * B * Real.log (η / 2) - η * B) := by
        rw [hQ ηStar hηStar, hQ η hη, hAB]
    _ = ηStar * B * (η / ηStar - 1 + (Real.log (ηStar / 2) - Real.log (η / 2))) := by
        field_simp [hηStar.ne']
        ring
    _ = A * (η / ηStar - 1 - Real.log (η / ηStar)) := by
        rw [hlog, ← hAB]
        ring

/-- Global optimality of `emLambdaRepaired` for `emLambdaQ` over all `η > 0`. -/
theorem emLambdaQ_le_emLambdaRepaired {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam η : ℝ}
    (hμ : ∀ j m, 0 < μ_r j m) (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) (hη : 0 < η) :
    emLambdaQ r μ_r ρ lam η ≤ emLambdaQ r μ_r ρ lam (emLambdaRepaired r μ_r ρ lam) := by
  have hdiff := emLambdaQ_sub_eq hK hM r μ_r ρ hμ hlam hρ hη
  have hηStar : 0 < emLambdaRepaired r μ_r ρ lam := emLambdaRepaired_pos hK hM r μ_r ρ hμ hlam hρ
  have hA := sum_postActiveProb_pos hK hM r μ_r ρ hμ hlam hρ
  have hlog := Real.log_le_sub_one_of_pos (div_pos hη hηStar)
  linarith [mul_nonneg hA.le (sub_nonneg.mpr hlog)]

/-- Uniqueness of the global EM maximizer `emLambdaRepaired` over `η > 0`. -/
theorem emLambdaQ_eq_iff_eq_emLambdaRepaired {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (r μ_r ρ : Matrix (Fin K) (Fin M) ℝ) {lam η : ℝ}
    (hμ : ∀ j m, 0 < μ_r j m) (hlam : 0 < lam) (hρ : ∀ j m, ρ j m ∈ Set.Ioo 0 1) (hη : 0 < η) :
    emLambdaQ r μ_r ρ lam η = emLambdaQ r μ_r ρ lam (emLambdaRepaired r μ_r ρ lam) ↔
      η = emLambdaRepaired r μ_r ρ lam := by
  constructor
  · intro heq
    have hdiff := emLambdaQ_sub_eq hK hM r μ_r ρ hμ hlam hρ hη
    dsimp only at hdiff
    rw [heq, sub_self] at hdiff
    have hηStar := emLambdaRepaired_pos hK hM r μ_r ρ hμ hlam hρ
    have hA := sum_postActiveProb_pos hK hM r μ_r ρ hμ hlam hρ
    have hzero :
        η / emLambdaRepaired r μ_r ρ lam - 1 - Real.log (η / emLambdaRepaired r μ_r ρ lam) = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hA.ne'
    by_contra hne
    have hratio_ne : η / emLambdaRepaired r μ_r ρ lam ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hηStar.ne']
      exact hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hη hηStar) hratio_ne
    linarith
  · rintro rfl; rfl

/-- Erratum #4 core inequality: at `r = 0`, for every `μ_r > 0`, `lam > 0`, and `ρ ∈ (0, 1)`,
the posterior activity probability satisfies `postActiveProb 0 μ_r ρ lam < ρ` strictly. -/
theorem postActiveProb_lt_rho_at_zero {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) : postActiveProb 0 μ_r ρ lam < ρ := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  let g0 := gaussianPDFReal 0 μ_r.toNNReal 0
  have hg0 : g0 = (Real.sqrt (2 * Real.pi * (μ_r.toNNReal : ℝ)))⁻¹ := by
    simp [g0]
  let f : ℝ → ℝ := fun x ↦
    TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * (g0 - gaussianPDFReal 0 μ_r.toNNReal x)
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    have hl := TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x
    have hg : gaussianPDFReal 0 μ_r.toNNReal x ≤ g0 := by
      rw [hg0]
      simp only [gaussianPDFReal_def, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
          (by positivity)))
    exact mul_nonneg hl (sub_nonneg.mpr hg)
  have hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x := fun x hx ↦ by
    have hl := TauCeti.Probability.laplacePDFReal_pos (inv_pos.mpr hlam) 0 x
    have hg : gaussianPDFReal 0 μ_r.toNNReal x < g0 := by
      rw [hg0]
      simp only [gaussianPDFReal_def, sub_zero]
      have hsqrt_inv : 0 < (Real.sqrt (2 * Real.pi * (μ_r.toNNReal : ℝ)))⁻¹ := by
        rw [hcoe]; positivity
      have hexp : Real.exp (-x ^ 2 / (2 * (μ_r.toNNReal : ℝ))) < 1 := by
        rw [Real.exp_lt_one_iff, hcoe]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hx)) (by positivity)
      exact mul_lt_of_lt_one_right hsqrt_inv hexp
    exact mul_pos hl (sub_pos.mpr hg)
  have hint1 : Integrable (fun x ↦ TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * g0) :=
    (TauCeti.Probability.integrable_laplacePDFReal 0).mul_const g0
  have hint2 := integrable_laplace_mul_gaussian (μ_r := μ_r) 0 hlam
  have hf_int : Integrable f :=
    (hint1.sub hint2).congr (ae_of_all _ fun x ↦ by simp only [f, Pi.sub_apply]; ring)
  have hIoi_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), f x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf_int.integrableOn).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hf_nn x).trans_eq rfl
    · have hsup : Function.support f ∩ Set.Ioi 0 = Set.Ioi 0 :=
        Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos x h).ne', h⟩⟩
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  have hfull_pos : 0 < ∫ x : ℝ, f x :=
    lt_of_lt_of_le hIoi_pos (setIntegral_le_integral hf_int (ae_of_all _ hf_nn))
  have hfull_eq : ∫ x : ℝ, f x = g0 - (ixMinus 0 μ_r lam + ixPlus 0 μ_r lam) := by
    have hrw : f = fun x ↦
        TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * g0 -
          TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal 0 μ_r.toNNReal x := by
      ext x; simp only [f]
      ring
    rw [hrw, integral_sub hint1 hint2, integral_mul_const,
      TauCeti.Probability.integral_laplacePDFReal (inv_pos.mpr hlam) 0, one_mul,
      integral_laplacePDFReal_mul_gaussianPDFReal hμ hlam 0]
  have hlt_g0 : ixMinus 0 μ_r lam + ixPlus 0 μ_r lam < g0 := by linarith
  have hIx_def : normConstIx 0 μ_r ρ lam =
      (1 - ρ) * g0 + ρ * (ixMinus 0 μ_r lam + ixPlus 0 μ_r lam) := rfl
  have hIx_gt : ixMinus 0 μ_r lam + ixPlus 0 μ_r lam < normConstIx 0 μ_r ρ lam := by
    rw [hIx_def]
    nlinarith [sub_pos.mpr hρ.2, hlt_g0]
  have hIx_pos := normConstIx_pos 0 hμ hlam hρ
  rw [postActiveProb_def, div_lt_iff₀ hIx_pos]
  exact mul_lt_mul_of_pos_left hIx_gt hρ.1

/-- Erratum #4 1×1 counterexample: at `r = 0`, `μ_r = 1`, `ρ = 1 / 2`, `lam = 1`,
`emLambdaRepaired < emLambdaPaper` and `deriv (emLambdaQ r μ_r ρ lam) (emLambdaPaper ...) ≠ 0`. -/
theorem emLambdaPaper_ne_emLambdaRepaired_at_zero :
    let r : Matrix (Fin 1) (Fin 1) ℝ := 0
    let μ_r : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let ρ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1 / 2
    let lam : ℝ := 1
    emLambdaRepaired r μ_r ρ lam < emLambdaPaper r μ_r ρ lam ∧
      deriv (emLambdaQ r μ_r ρ lam) (emLambdaPaper r μ_r ρ lam) ≠ 0 := by
  intro r μ_r ρ lam
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hlt : postActiveProb 0 1 (1 / 2) 1 < 1 / 2 :=
    postActiveProb_lt_rho_at_zero zero_lt_one zero_lt_one hρ
  have hMpos : 0 < postAbsMean 0 1 (1 / 2) 1 := postAbsMean_pos 0 zero_lt_one zero_lt_one hρ
  have hrep : emLambdaRepaired r μ_r ρ lam =
      postActiveProb 0 1 (1 / 2) 1 / postAbsMean 0 1 (1 / 2) 1 := by
    simp [emLambdaRepaired, r, μ_r, ρ, lam]
  have hpap : emLambdaPaper r μ_r ρ lam = (1 / 2) / postAbsMean 0 1 (1 / 2) 1 := by
    simp [emLambdaPaper, r, μ_r, ρ, lam]
  have hpap_pos : 0 < emLambdaPaper r μ_r ρ lam := hpap ▸ div_pos (by norm_num) hMpos
  refine ⟨by rw [hrep, hpap]; exact div_lt_div_of_pos_right hlt hMpos, ?_⟩
  rw [(hasDerivAt_emLambdaQ r μ_r ρ lam hpap_pos).deriv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, r, μ_r, ρ, lam,
    Matrix.zero_apply]
  rw [hpap, show postActiveProb 0 1 (1 / 2) 1 / ((1 / 2) / postAbsMean 0 1 (1 / 2) 1) -
      postAbsMean 0 1 (1 / 2) 1 =
      postAbsMean 0 1 (1 / 2) 1 * (2 * postActiveProb 0 1 (1 / 2) 1 - 1) by
    field_simp [hMpos.ne']]
  exact ne_of_lt (mul_neg_of_pos_of_neg hMpos (by linarith))

end LaplaceRateEM

/-! ### 3. State Evolution and Proposition 1 (§IV.E) -/

section StateEvolutionAndProp1

/-- Single State Evolution step `\varrho^2(t + 1) = 2 \sigma^2 + \delta \cdot MSE(\varrho^2(t))`
(eq. (42)). -/
def stateEvolutionStep (σSq δ : ℝ) (denoiserMSE : ℝ → ℝ) (ϱSq : ℝ) : ℝ :=
  2 * σSq + δ * denoiserMSE ϱSq

/-- Unfolding lemma for `stateEvolutionStep`. -/
lemma stateEvolutionStep_def (σSq δ : ℝ) (denoiserMSE : ℝ → ℝ) (ϱSq : ℝ) :
    stateEvolutionStep σSq δ denoiserMSE ϱSq = 2 * σSq + δ * denoiserMSE ϱSq := rfl

/-- Iterated State Evolution trajectory `t ↦ \varrho^2(t)` starting at `ϱSq0`. -/
def stateEvolutionIter (σSq δ : ℝ) (denoiserMSE : ℝ → ℝ) (ϱSq0 : ℝ) : ℕ → ℝ
  | 0 => ϱSq0
  | t + 1 => stateEvolutionStep σSq δ denoiserMSE (stateEvolutionIter σSq δ denoiserMSE ϱSq0 t)

/-- Base step of `stateEvolutionIter`. -/
@[simp]
lemma stateEvolutionIter_zero (σSq δ : ℝ) (denoiserMSE : ℝ → ℝ) (ϱSq0 : ℝ) :
    stateEvolutionIter σSq δ denoiserMSE ϱSq0 0 = ϱSq0 := rfl

/-- Inductive step of `stateEvolutionIter`. -/
@[simp]
lemma stateEvolutionIter_succ (σSq δ : ℝ) (denoiserMSE : ℝ → ℝ) (ϱSq0 : ℝ) (t : ℕ) :
    stateEvolutionIter σSq δ denoiserMSE ϱSq0 (t + 1) =
      stateEvolutionStep σSq δ denoiserMSE (stateEvolutionIter σSq δ denoiserMSE ϱSq0 t) := rfl

/-- Empirical MSE functional `\mathbb{E}\{\|\eta_{de}(x + \varrho v) - x\|^2\}` for a vector
denoiser `\eta_{de} : (Fin M → ℂ) → (Fin M → ℂ)`. -/
def seDenoiserMSE {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} (P : Measure Ω)
    (x v : Ω → Fin M → ℂ) (η_de : (Fin M → ℂ) → (Fin M → ℂ)) (ϱSq : ℝ) : ℝ :=
  ∫ ω, ∑ m : Fin M, ‖η_de (x ω + (Real.sqrt ϱSq : ℂ) • v ω) m - x ω m‖ ^ 2 ∂P

/-- `seDenoiserMSE` is nonnegative. -/
lemma seDenoiserMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} (P : Measure Ω)
    (x v : Ω → Fin M → ℂ) (η_de : (Fin M → ℂ) → (Fin M → ℂ)) (ϱSq : ℝ) :
    0 ≤ seDenoiserMSE P x v η_de ϱSq :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positivity of `stateEvolutionStep` when `0 < σSq`, `0 ≤ δ`, and `0 ≤ denoiserMSE ϱSq`. -/
lemma stateEvolutionStep_pos {σSq δ : ℝ} (hσ : 0 < σSq) (hδ : 0 ≤ δ) {denoiserMSE : ℝ → ℝ}
    {ϱSq : ℝ} (hmse : 0 ≤ denoiserMSE ϱSq) :
    0 < stateEvolutionStep σSq δ denoiserMSE ϱSq := by
  rw [stateEvolutionStep_def]
  linarith [mul_nonneg hδ hmse]

/-- Positivity of `stateEvolutionIter` along every iteration `t : ℕ`. -/
lemma stateEvolutionIter_pos {σSq δ ϱSq0 : ℝ} (hσ : 0 < σSq) (hδ : 0 ≤ δ) (h0 : 0 < ϱSq0)
    {denoiserMSE : ℝ → ℝ} (hmse : ∀ s, 0 < s → 0 ≤ denoiserMSE s) (t : ℕ) :
    0 < stateEvolutionIter σSq δ denoiserMSE ϱSq0 t := by
  induction t with
  | zero => simpa using h0
  | succ k ih => exact stateEvolutionStep_pos hσ hδ (hmse _ ih)

/-- **Proposition 1 (`\eqref{pro1}`)**: For `v ~ CN(0, I_M)` and `ϱ ≠ 0`, the scaled inactive
vector `(ϱ : ℂ) • v` has law `CN(0, ϱ^2 I_M)` and closed-form Hermitian density
`exp(-‖z‖^2 ϱ^{-2}) / (π^M ϱ^{2M})`. -/
theorem prop1_conditional_likelihood {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin M → ℂ}
    (hv : HasLaw v
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (1 : Matrix (Fin M) (Fin M) ℂ)) P)
    {ϱ : ℝ} (hϱ : ϱ ≠ 0) :
    HasLaw (fun ω ↦ (ϱ : ℂ) • v ω)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P ∧
    ∀ z : Fin M → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal (0 : Fin M → ℂ)
          (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) z =
        Real.exp (-(∑ m : Fin M, ‖z m‖ ^ 2) * ϱ ^ (-2 : ℤ)) /
          (Real.pi ^ M * ϱ ^ (2 * M)) := by
  let L : Matrix (Fin M) (Fin M) ℂ := (ϱ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have h1_psd : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hL_vec : ∀ z : Fin M → ℂ, L *ᵥ z + 0 = (ϱ : ℂ) • z := fun z ↦ by
    ext m; simp [L, Matrix.smul_mulVec]
  have hL_mean : L *ᵥ (0 : Fin M → ℂ) + 0 = 0 := by simp [Matrix.mulVec_zero]
  have hL_cov : L * (1 : Matrix (Fin M) (Fin M) ℂ) * Lᴴ =
      ((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    dsimp only [L]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, ← sq, ← Complex.ofReal_pow]
  have hlaw : HasLaw (fun ω ↦ (ϱ : ℂ) • v ω)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    have haff := hv.affine_properComplexGaussianMeasure h1_psd L 0
    simpa only [hL_vec, hL_mean, smul_zero, hL_cov] using haff
  refine ⟨hlaw, fun z ↦ ?_⟩
  let C : Matrix (Fin M) (Fin M) ℂ := ((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hC_diag : C = Matrix.diagonal (fun _ : Fin M ↦ ((ϱ ^ 2 : ℝ) : ℂ)) := by
    ext i j; simp [C, Matrix.diagonal, Matrix.one_apply]
  have hC_pd : C.PosDef := by
    rw [hC_diag]
    exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨sq_pos_of_ne_zero hϱ, rfl⟩
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hC_pd,
    Fintype.card_fin, sub_zero]
  have hC_inv : C⁻¹ = (((ϱ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    apply Matrix.inv_eq_left_inv
    dsimp only [C]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 hϱ), Complex.ofReal_one, one_smul]
  have hquad : (star z ⬝ᵥ C⁻¹ *ᵥ z).re = (∑ m : Fin M, ‖z m‖ ^ 2) * ϱ ^ (-2 : ℤ) := by
    rw [hC_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hre : ∀ w : ℂ, (((((ϱ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * w)).re = (ϱ ^ 2)⁻¹ * w.re := fun w ↦ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre, dotProduct]
    simp only [Complex.re_sum, Pi.star_apply, Complex.star_def]
    have hterm : ∀ m : Fin M, (starRingEnd ℂ (z m) * z m).re = ‖z m‖ ^ 2 := fun m ↦ by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hterm, zpow_neg, show (ϱ : ℝ) ^ (2 : ℤ) = ϱ ^ 2 by norm_cast]
    ring
  have hdet : C.det.re = ϱ ^ (2 * M) := by
    dsimp only [C]
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hcast : (((ϱ ^ 2 : ℝ) : ℂ) ^ M) = ((ϱ ^ (2 * M) : ℝ) : ℂ) := by
      push_cast; rw [pow_mul]
    rw [hcast, Complex.ofReal_re]
  rw [hquad, hdet]
  simp only [neg_mul]

end StateEvolutionAndProp1

/-! ### 4. Corollary 1, Appendix C, and Erratum #5 (§IV.E, App. C) -/

section Corollary1AndErrata5

/-- Exact inactive false-alarm tail probability (Corollary 1, eq. (44)): for `0 < M`, `0 < ϱ`,
and `v ~ CN(0, I_M)`, `P{‖ϱ v‖^2 > υ} = Q(M, υ ϱ^{-2})`. -/
theorem inactive_tail_eq_regularizedUpperGamma {M : ℕ} (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → Fin M → ℂ}
    (hv : HasLaw v
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (1 : Matrix (Fin M) (Fin M) ℂ)) P)
    {ϱ : ℝ} (hϱ : 0 < ϱ) (υ : ℝ) :
    P.real {ω | υ < ∑ m : Fin M, ‖(ϱ : ℂ) • v ω m‖ ^ 2} =
      Real.regularizedUpperGamma M (υ * ϱ ^ (-2 : ℤ)) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hϱ2 : 0 < ϱ ^ 2 := sq_pos_of_pos hϱ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlaw := hasLaw_mul_sum_norm_sq_properComplexGaussianMeasure hv hϱ2
  simp only [Fintype.card_fin] at hlaw
  have hset : {ω | υ < ∑ m : Fin M, ‖(ϱ : ℂ) • v ω m‖ ^ 2} =
      {ω | υ < ϱ ^ 2 * ∑ m : Fin M, ‖v ω m‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hϱ.le, mul_pow, ← Finset.mul_sum]
  have hIoi : {x : ℝ | υ < x} = Set.Ioi υ := rfl
  rw [hset, hlaw.measureReal_eq (p := fun t : ℝ ↦ υ < t) measurableSet_Ioi, hIoi,
    TauCeti.Probability.measureReal_Ioi_gammaMeasure hM_pos (inv_pos.mpr hϱ2) υ,
    Real.regularizedUpperGamma_eq_one_sub hM_pos]
  have harg : (ϱ ^ 2)⁻¹ * υ = υ * ϱ ^ (-2 : ℤ) := by
    rw [zpow_neg, show (ϱ : ℝ) ^ (2 : ℤ) = ϱ ^ 2 by norm_cast, mul_comm]
  rw [harg]

/-- Exact PDF integral form of Corollary 1 (eq. (44) and Appendix C, eq. (74)):
`∫_{‖z‖^2 > υ} p(z | x = 0) dz = Γ(M, υ ϱ^{-2}) / Γ(M)`. -/
theorem inactive_pdf_integral_eq_regularizedUpperGamma {M : ℕ} (hM : 0 < M)
    {ϱ υ : ℝ} (hϱ : 0 < ϱ) :
    ∫ z in {z : Fin M → ℂ | υ < ∑ m : Fin M, ‖z m‖ ^ 2},
        TauCeti.Probability.properComplexGaussianPDFReal (0 : Fin M → ℂ)
          (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) z =
      Real.upperIncompleteGamma M (υ * ϱ ^ (-2 : ℤ)) / Real.Gamma M := by
  let C : Matrix (Fin M) (Fin M) ℂ := ((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hC_diag : C = Matrix.diagonal (fun _ : Fin M ↦ ((ϱ ^ 2 : ℝ) : ℂ)) := by
    ext i j; simp [C, Matrix.diagonal, Matrix.one_apply]
  have hC_pd : C.PosDef := by
    rw [hC_diag]
    exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨sq_pos_of_pos hϱ, rfl⟩
  let s : Set (Fin M → ℂ) := {z : Fin M → ℂ | υ < ∑ m : Fin M, ‖z m‖ ^ 2}
  have hs_meas : MeasurableSet s :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun m _ ↦
        ((continuous_norm.comp (continuous_apply m)).pow 2).measurable)
  let μ₀ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
    (1 : Matrix (Fin M) (Fin M) ℂ)
  have hv_id : HasLaw (id : (Fin M → ℂ) → Fin M → ℂ) μ₀ μ₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hprop := prop1_conditional_likelihood hv_id hϱ.ne'
  have htail := inactive_tail_eq_regularizedUpperGamma hM hv_id hϱ υ
  have hlaw_eq : μ₀.map (fun z : Fin M → ℂ ↦ (ϱ : ℂ) • z) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) C := hprop.1.map_eq
  have hmeas_eq : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) C).real s =
      Real.regularizedUpperGamma M (υ * ϱ ^ (-2 : ℤ)) := by
    rw [← hlaw_eq, map_measureReal_apply (by fun_prop) hs_meas]
    exact htail
  have hint_s : IntegrableOn (TauCeti.Probability.properComplexGaussianPDFReal 0 C) s :=
    (TauCeti.Probability.integrable_properComplexGaussianPDFReal 0 C).integrableOn
  have hnn : ∀ z, 0 ≤ TauCeti.Probability.properComplexGaussianPDFReal 0 C z :=
    TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 C
  have hwith : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) C).real s =
      ∫ z in s, TauCeti.Probability.properComplexGaussianPDFReal 0 C z := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hC_pd, measureReal_def,
      withDensity_apply _ hs_meas]
    simp_rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs_meas fun z _ ↦ hnn z)]
  rw [← hwith, hmeas_eq, Real.regularizedUpperGamma_of_pos_left (Nat.cast_pos.mpr hM)]

/-- Asymptotic decay of the regularized upper incomplete Gamma function along `M ↦ Q(M, c M)` for
every `c > 1` (Appendix C). -/
theorem tendsto_regularizedUpperGamma_mul_atTop {c : ℝ} (hc : 1 < c) :
    Tendsto (fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (c * (M : ℝ))) atTop (𝓝 0) := by
  let κ : ℝ := c - 1 - Real.log c
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    linarith [Real.log_lt_sub_one_of_pos hc_pos hc.ne']
  have hexp_tend : Tendsto (fun M : ℕ ↦ Real.exp (-κ * (M : ℝ))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun M : ℕ ↦ -κ * (M : ℝ)) atTop atBot := by
      have : (fun M : ℕ ↦ -κ * (M : ℝ)) = fun M : ℕ ↦ -(κ * (M : ℝ)) := by ext M; ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hκ_pos tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp hbot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun M ↦ Real.regularizedUpperGamma_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hbridge : Real.regularizedUpperGamma (M : ℝ) (c * (M : ℝ)) =
      (TauCeti.Probability.chiSquaredMeasure (2 * (M : ℝ))).real
        (Set.Ioi ((1 + (c - 1)) * (2 * (M : ℝ)))) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure h2M_pos,
      show (2 * (M : ℝ)) / 2 = (M : ℝ) by ring,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure hM_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.regularizedUpperGamma_eq_one_sub hM_pos]
    congr 2
    ring
  rw [hbridge]
  have hch := measureReal_chiSquaredMeasure_Ioi_le_exp h2M_pos (sub_pos.mpr hc)
  refine hch.trans_eq ?_
  congr 1
  dsimp only [κ]
  rw [add_sub_cancel]
  ring

/-- Asymptotic vanishing of the inactive false-alarm probability under the variance-scaled
threshold `υ_M = c M ϱ^2` with `c > 1` (Corollary 1, eq. (45)). -/
theorem tendsto_inactive_tail_atTop {c ϱ : ℝ} (hc : 1 < c) (hϱ : 0 < ϱ) :
    let υ : ℕ → ℝ := fun M ↦ c * (M : ℝ) * ϱ ^ 2
    Tendsto (fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (υ M * ϱ ^ (-2 : ℤ)))
      atTop (𝓝 0) := by
  intro υ
  have hsimp : (fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (υ M * ϱ ^ (-2 : ℤ))) =
      fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (c * (M : ℝ)) := by
    ext M
    dsimp only [υ]
    rw [zpow_neg, show (ϱ : ℝ) ^ (2 : ℤ) = ϱ ^ 2 by norm_cast]
    have hϱ2 : ϱ ^ 2 ≠ 0 := (sq_pos_of_pos hϱ).ne'
    congr 1
    field_simp [hϱ2]
  rw [hsimp]
  exact tendsto_regularizedUpperGamma_mul_atTop hc

/-- Expected squared norm of `v ~ CN(0, I_M)` equals `M` (not `M ϱ^2`). -/
theorem expected_sq_norm_stdComplexGaussian (M : ℕ) :
    ∫ z : Fin M → ℂ, ∑ m : Fin M, ‖z m‖ ^ 2 ∂
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (1 : Matrix (Fin M) (Fin M) ℂ) = (M : ℝ) := by
  rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin M)]
  let πμ := Measure.pi (fun _ : Fin M ↦ stdComplexGaussianMeasure)
  have hint_std : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) stdComplexGaussianMeasure := by
    have hgamma : Integrable (id : ℝ → ℝ) (gammaMeasure 1 1) :=
      ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff one_pos one_pos 1).mpr
        (by norm_num : (-1 : ℝ) < 1)).congr (ae_of_all _ fun x ↦ by simp)
    have hmap : Integrable (id : ℝ → ℝ) (stdComplexGaussianMeasure.map (fun w : ℂ ↦ ‖w‖ ^ 2)) :=
      by rw [map_norm_sq_stdComplexGaussianMeasure]; exact hgamma
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hmap
  have hint_coord : ∀ m : Fin M, Integrable (fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) πμ := fun m ↦
    ((MeasureTheory.measurePreserving_eval
      (fun _ : Fin M ↦ stdComplexGaussianMeasure) m).integrable_comp (by fun_prop)).mpr hint_std
  rw [integral_finsetSum Finset.univ (fun m _ ↦ hint_coord m)]
  have heach : ∀ m : Fin M, ∫ z : Fin M → ℂ, ‖z m‖ ^ 2 ∂πμ = 1 := fun m ↦ by
    have hcomp : ∫ w : ℂ, ‖w‖ ^ 2 ∂(πμ.map (Function.eval m)) = ∫ z : Fin M → ℂ, ‖z m‖ ^ 2 ∂πμ :=
      integral_map (measurable_pi_apply m).aemeasurable (by fun_prop)
    rw [← hcomp, (MeasureTheory.measurePreserving_eval _ m).map_eq]
    exact integral_norm_sq_stdComplexGaussianMeasure
  simp [heach]

/-- Expected squared norm of `ϱ v` for `v ~ CN(0, I_M)` equals `M ϱ^2`. -/
theorem expected_sq_norm_scaledComplexGaussian (M : ℕ) (ϱ : ℝ) :
    ∫ z : Fin M → ℂ, ∑ m : Fin M, ‖(ϱ : ℂ) • z m‖ ^ 2 ∂
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (1 : Matrix (Fin M) (Fin M) ℂ) = (M : ℝ) * ϱ ^ 2 := by
  have hrw : (fun z : Fin M → ℂ ↦ ∑ m : Fin M, ‖(ϱ : ℂ) • z m‖ ^ 2) =
      fun z : Fin M → ℂ ↦ ϱ ^ 2 * ∑ m : Fin M, ‖z m‖ ^ 2 := by
    ext z
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [hrw, integral_const_mul, expected_sq_norm_stdComplexGaussian, mul_comm]

/-- Erratum #5(a) threshold inequality: `c M ≠ c M ϱ^2` whenever `M ≥ 1`, `c ≠ 0`, `ϱ^2 ≠ 1`. -/
theorem cor1_threshold_expectation_ne {M : ℕ} (hM : 1 ≤ M) {c ϱ : ℝ} (hc : c ≠ 0)
    (hϱ : ϱ ^ 2 ≠ 1) : c * (M : ℝ) ≠ c * (M : ℝ) * ϱ ^ 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  intro heq
  apply hϱ
  have hcm : c * (M : ℝ) ≠ 0 := mul_ne_zero hc hM_ne
  have hmul : c * (M : ℝ) * ϱ ^ 2 = c * (M : ℝ) * 1 := by linarith
  exact mul_left_cancel₀ hcm hmul

/-- Erratum #5(a) asymptotic counterexample: using the literal unscaled `υ_M = c M`
with `ϱ = √(2 c)` sends `Q(M, υ_M ϱ^{-2}) = Q(M, M / 2)` to `1`, not `0`. -/
theorem cor1_unscaled_threshold_not_tendsto_zero {c : ℝ} (hc : 0 < c) :
    let ϱ : ℝ := Real.sqrt (2 * c)
    let υ : ℕ → ℝ := fun M ↦ c * (M : ℝ)
    0 < ϱ ∧
      Tendsto (fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (υ M * ϱ ^ (-2 : ℤ)))
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (υ M * ϱ ^ (-2 : ℤ)))
        atTop (𝓝 0) := by
  intro ϱ υ
  have hϱ_pos : 0 < ϱ := Real.sqrt_pos.mpr (by positivity)
  have hϱ_sq : ϱ ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  have harg : ∀ M : ℕ, υ M * ϱ ^ (-2 : ℤ) = (M : ℝ) / 2 := fun M ↦ by
    dsimp only [υ]
    rw [zpow_neg, show (ϱ : ℝ) ^ (2 : ℤ) = ϱ ^ 2 by norm_cast, hϱ_sq]
    field_simp [hc.ne']
  have hκ_pos : 0 < Real.log 2 - 1 / 2 := by linarith [Real.log_two_gt_d9]
  have hexp_tend : Tendsto (fun M : ℕ ↦ 1 - Real.exp (-(Real.log 2 - 1 / 2) * (M : ℝ)))
      atTop (𝓝 1) := by
    have hbot : Tendsto (fun M : ℕ ↦ -((Real.log 2 - 1 / 2) * (M : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hκ_pos tendsto_natCast_atTop_atTop)
    simpa only [sub_zero, neg_mul, Function.comp_def] using
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hbot)
  have htend1 :
      Tendsto (fun M : ℕ ↦ Real.regularizedUpperGamma (M : ℝ) (υ M * ϱ ^ (-2 : ℤ)))
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_tend tendsto_const_nhds ?_
      (Eventually.of_forall fun M ↦ Real.regularizedUpperGamma_le_one _ _)
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [harg M]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have hlow : 1 - Real.regularizedUpperGamma (M : ℝ) ((M : ℝ) / 2) =
        (TauCeti.Probability.chiSquaredMeasure (2 * (M : ℝ))).real
          (Set.Iic ((1 - 1 / 2 : ℝ) * (2 * (M : ℝ)))) := by
      rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure h2M_pos,
        show (2 * (M : ℝ)) / 2 = (M : ℝ) by ring,
        TauCeti.Probability.measureReal_Iic_gammaMeasure hM_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.regularizedUpperGamma_eq_one_sub hM_pos]
      ring_nf
    have hch := measureReal_chiSquaredMeasure_Iic_le_exp h2M_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show -(2 * (M : ℝ)) * (-(1 / 2 : ℝ) - Real.log (1 - 1 / 2)) / 2 =
        -(Real.log 2 - 1 / 2) * (M : ℝ) by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]; ring] at hch
    linarith [hlow, hch]
  refine ⟨hϱ_pos, htend1, fun htend0 ↦ ?_⟩
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 htend0
  norm_num at h01

/-- Per-user probability of error `PUPE = E[|A_a \ X| / |A_a|]` (Corollary 1, eq. (44)). -/
def pupe {Ω : Type*} [MeasurableSpace Ω] {C M : ℕ} (P : Measure Ω)
    (A_a : Finset (Fin C)) (XHat : Ω → Matrix (Fin C) (Fin M) ℂ) (υ : ℝ) : ℝ :=
  ∫ ω, (((A_a \ activeSupport (XHat ω) υ).card : ℝ) / (A_a.card : ℝ)) ∂P

/-- Unfolding lemma for `pupe`. -/
lemma pupe_def {Ω : Type*} [MeasurableSpace Ω] {C M : ℕ} (P : Measure Ω)
    (A_a : Finset (Fin C)) (XHat : Ω → Matrix (Fin C) (Fin M) ℂ) (υ : ℝ) :
    pupe P A_a XHat υ =
      ∫ ω, (((A_a \ activeSupport (XHat ω) υ).card : ℝ) / (A_a.card : ℝ)) ∂P := rfl

/-- Erratum #5(b) Gaussian State Evolution witness: with `C = 2` codewords, `M = 1` antenna,
`A_a = {0}`, active `x_0 = 1/10 ≠ 0`, inactive `x_1 = 0`, `ϱ = 1`, `υ = 2`, and
`v_i ~ CN(0, I_1)`, the inactive tail is `Q(1, 2) = exp (-2)` whereas `pupe ≥ 1 - exp (-1)`. -/
theorem pupe_ne_inactive_false_alarm_witness :
    let P := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let A_a : Finset (Fin 2) := {0}
    let xTrue : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 / 10 : ℂ) else 0
    let ϱ : ℝ := 1
    let υ : ℝ := 2
    let XHat : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 1) ℂ :=
      fun v ↦ Matrix.of fun i m ↦ xTrue i m + (ϱ : ℂ) * v i
    IsProbabilityMeasure P ∧
      (∀ i : Fin 2, HasLaw (fun v _ ↦ v i)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) P) ∧
      xTrue 0 ≠ 0 ∧ xTrue 1 = 0 ∧
      P.real {v | υ < ∑ m : Fin 1, ‖XHat v 1 m‖ ^ 2} =
        Real.regularizedUpperGamma 1 (υ * ϱ ^ (-2 : ℤ)) ∧
      1 - Real.exp (-1) ≤ pupe P A_a XHat υ ∧
      Real.regularizedUpperGamma 1 (υ * ϱ ^ (-2 : ℤ)) = Real.exp (-2) ∧
      pupe P A_a XHat υ ≠ Real.regularizedUpperGamma 1 (υ * ϱ ^ (-2 : ℤ)) := by
  intro P A_a xTrue ϱ υ XHat
  have hP_eq : P = Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) :=
    properComplexGaussianMeasure_zero_one_eq_pi (Fin 2)
  have hP : IsProbabilityMeasure P := by rw [hP_eq]; infer_instance
  have hlaw : ∀ i : Fin 2, HasLaw (fun v _ ↦ v i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) P := fun i ↦ by
    have hm : Measurable (fun w : ℂ ↦ fun _ : Fin 1 ↦ w) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    refine ⟨(hm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin 1), hP_eq]
    change (Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure)).map
      ((fun w : ℂ ↦ fun _ : Fin 1 ↦ w) ∘ Function.eval i) = _
    rw [← Measure.map_map hm (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) i).map_eq]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), Fintype.prod_unique]
    congr 1; ext w; simp [Set.mem_pi]
  have h1_tail : P.real {v | υ < ∑ m : Fin 1, ‖XHat v 1 m‖ ^ 2} =
      Real.regularizedUpperGamma 1 (υ * ϱ ^ (-2 : ℤ)) := by
    have hset : {v : Fin 2 → ℂ | υ < ∑ m : Fin 1, ‖XHat v 1 m‖ ^ 2} =
        {v : Fin 2 → ℂ | υ < ∑ m : Fin 1, ‖(ϱ : ℂ) • (fun _ : Fin 1 ↦ v 1) m‖ ^ 2} := by
      ext v; simp [XHat, xTrue]
    rw [hset]
    simpa using inactive_tail_eq_regularizedUpperGamma one_pos (hlaw 1) (show 0 < ϱ by norm_num) υ
  let s1 : Set (Fin 2 → ℂ) := {v | ‖v 0‖ ^ 2 ≤ 1}
  let s2 : Set (Fin 2 → ℂ) := {v | ‖(1 / 10 : ℂ) + v 0‖ ^ 2 ≤ 2}
  have hs2_meas : MeasurableSet s2 :=
    measurableSet_le (((continuous_const.add (continuous_apply 0)).norm).pow 2).measurable
      measurable_const
  have hs12 : s1 ⊆ s2 := fun v hv ↦ by
    simp only [s1, s2, Set.mem_ofPred_eq] at hv ⊢
    have hv1 : ‖v 0‖ ≤ 1 := by nlinarith [norm_nonneg (v 0)]
    have htri : ‖(1 / 10 : ℂ) + v 0‖ ≤ 11 / 10 :=
      (norm_add_le _ _).trans (by norm_num; linarith)
    nlinarith [norm_nonneg ((1 / 10 : ℂ) + v 0)]
  have hs1_val : P.real s1 = 1 - Real.exp (-1) := by
    have hm0 : Measurable (fun w : ℂ ↦ ‖w‖ ^ 2) := (continuous_norm.pow 2).measurable
    have hm : Measurable (fun v : Fin 2 → ℂ ↦ ‖v 0‖ ^ 2) := hm0.comp (measurable_pi_apply 0)
    have hcomp : P.map (fun v : Fin 2 → ℂ ↦ ‖v 0‖ ^ 2) = gammaMeasure 1 1 := by
      rw [hP_eq, show (fun v : Fin 2 → ℂ ↦ ‖v 0‖ ^ 2) =
          (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ Function.eval 0 from rfl,
        ← Measure.map_map hm0 (measurable_pi_apply 0),
        (measurePreserving_eval _ 0).map_eq, map_norm_sq_stdComplexGaussianMeasure]; rfl
    rw [show s1 = (fun v : Fin 2 → ℂ ↦ ‖v 0‖ ^ 2) ⁻¹' Set.Iic 1 from rfl,
      ← map_measureReal_apply hm measurableSet_Iic, hcomp,
      TauCeti.Probability.measureReal_Iic_gammaMeasure one_pos one_pos, mul_one]
    linarith [Real.regularizedUpperGamma_eq_one_sub one_pos 1,
      Real.regularizedUpperGamma_one_left zero_le_one]
  have hpupe : 1 - Real.exp (-1) ≤ pupe P A_a XHat υ := by
    have hfun : (fun v : Fin 2 → ℂ ↦
        (((A_a \ activeSupport (XHat v) υ).card : ℝ) / (A_a.card : ℝ))) =
        s2.indicator (1 : (Fin 2 → ℂ) → ℝ) := by
      ext v
      have hiff : (0 : Fin 2) ∉ activeSupport (XHat v) υ ↔ v ∈ s2 := by
        rw [mem_activeSupport_iff]; simp [s2, XHat, xTrue, ϱ, υ]
      by_cases hv : v ∈ s2
      · have hd : A_a \ activeSupport (XHat v) υ = {0} := by
          ext i; simp only [A_a, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hiff.mpr hv⟩⟩
        simp [hv, hd, A_a]
      · have hmem : (0 : Fin 2) ∈ activeSupport (XHat v) υ := not_not.mp (mt hiff.mp hv)
        simp [hv, A_a, Finset.sdiff_eq_empty_iff_subset, hmem]
    rw [pupe_def, hfun, integral_indicator_one hs2_meas]
    exact hs1_val.symm.le.trans (measureReal_mono hs12)
  have hQ : Real.regularizedUpperGamma 1 (υ * ϱ ^ (-2 : ℤ)) = Real.exp (-2) := by
    rw [show υ * ϱ ^ (-2 : ℤ) = 2 by simp [υ, ϱ],
      Real.regularizedUpperGamma_one_left (by norm_num)]
  refine ⟨hP, hlaw, fun h0 ↦ ?_, funext_iff.mpr fun _ ↦ by simp [xTrue],
    h1_tail, hpupe, hQ, ?_⟩
  · have h := congrFun h0 0; norm_num [xTrue] at h
  · rw [hQ]
    linarith [Real.exp_strictMono (by norm_num : (-2 : ℝ) < -1), Real.exp_neg_one_lt_half]

end Corollary1AndErrata5

/-! ### 5. Non-Degenerate Intended-Domain Witness (`N = 1, M = 2, ϱ = 2, c = 2`) -/

section Witness

/-- Concrete `2 × 2` (`N = 1, M = 2, ϱ = 2, c = 2`) witness connecting EM noise-variance and
Laplace-rate global optimality, State Evolution positivity, Proposition 1 density, and Corollary 1
exact tail probability and exponential Chernoff decay. -/
theorem intended_domain_witness_em_se_asymptotics :
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i : ℝ) + (j : ℝ) + 1
    let zHat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i : ℝ) + (j : ℝ) / 2
    let muZ : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let r : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i : ℝ) - (j : ℝ)
    let μ_r : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2
    let lam : ℝ := 1
    let P := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ϱ : ℝ := 2
    let c : ℝ := 2
    let υ : ℝ := c * (2 : ℝ) * ϱ ^ 2
    0 < emInitNoiseVar (N := 1) (M := 2) Y 100 ∧
      0 < emNoiseVarUpdate (N := 1) (M := 2) Y zHat muZ ∧
      (∀ v > 0, emNoiseVarQ (N := 1) (M := 2) Y zHat muZ v ≤
        emNoiseVarQ (N := 1) (M := 2) Y zHat muZ
          (emNoiseVarUpdate (N := 1) (M := 2) Y zHat muZ)) ∧
      0 < emLambdaRepaired r μ_r ρ lam ∧
      (∀ η > 0, emLambdaQ r μ_r ρ lam η ≤ emLambdaQ r μ_r ρ lam (emLambdaRepaired r μ_r ρ lam)) ∧
      0 < stateEvolutionStep 1 (1 / 2) (fun s ↦ s / (s + 1)) (ϱ ^ 2) ∧
      HasLaw (fun ω : Fin 2 → ℂ ↦ (ϱ : ℂ) • ω)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
          (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) P ∧
      TauCeti.Probability.properComplexGaussianPDFReal (0 : Fin 2 → ℂ)
          (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ ↦ 1) =
        Real.exp (-1 / 2) / (16 * Real.pi ^ 2) ∧
      P.real {ω | υ < ∑ m : Fin 2, ‖(ϱ : ℂ) • ω m‖ ^ 2} = 5 * Real.exp (-4) := by
  intro Y zHat muZ r μ_r ρ lam P ϱ c υ
  have hY : Y ≠ 0 := fun h0 ↦ by simpa [Y] using congrFun (congrFun h0 0) 0
  have hinit : 0 < emInitNoiseVar (N := 1) (M := 2) Y 100 :=
    emInitNoiseVar_pos (N := 1) (M := 2) zero_lt_one two_pos hY (by norm_num)
  have hvStar : 0 < emNoiseVarUpdate (N := 1) (M := 2) Y zHat muZ :=
    emNoiseVarUpdate_pos_of_pos (N := 1) (M := 2) zero_lt_one two_pos Y zHat muZ fun _ _ ↦
      zero_lt_one
  have hQ_v : ∀ v > 0, emNoiseVarQ (N := 1) (M := 2) Y zHat muZ v ≤
      emNoiseVarQ (N := 1) (M := 2) Y zHat muZ
        (emNoiseVarUpdate (N := 1) (M := 2) Y zHat muZ) :=
    fun _ hv ↦
      emNoiseVarQ_le_emNoiseVarUpdate (N := 1) (M := 2) zero_lt_one two_pos Y zHat muZ hvStar hv
  have hlamStar : 0 < emLambdaRepaired r μ_r ρ lam :=
    emLambdaRepaired_pos two_pos two_pos r μ_r ρ (fun _ _ ↦ zero_lt_one) zero_lt_one
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hQ_lam : ∀ η > 0, emLambdaQ r μ_r ρ lam η ≤
      emLambdaQ r μ_r ρ lam (emLambdaRepaired r μ_r ρ lam) := fun _ hη ↦
    emLambdaQ_le_emLambdaRepaired two_pos two_pos r μ_r ρ (fun _ _ ↦ zero_lt_one) zero_lt_one
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) hη
  have hSE : 0 < stateEvolutionStep 1 (1 / 2) (fun s ↦ s / (s + 1)) (ϱ ^ 2) :=
    stateEvolutionStep_pos zero_lt_one (by norm_num) (by dsimp [ϱ]; norm_num)
  have hv_id : HasLaw (id : (Fin 2 → ℂ) → Fin 2 → ℂ) P P := ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨hlaw, hpdf⟩ := prop1_conditional_likelihood (ϱ := ϱ) hv_id (by dsimp [ϱ]; norm_num)
  have hpdf_val :
      TauCeti.Probability.properComplexGaussianPDFReal (0 : Fin 2 → ℂ)
          (((ϱ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ ↦ 1) =
        Real.exp (-1 / 2) / (16 * Real.pi ^ 2) := by
    rw [hpdf]
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat, ϱ]
    norm_num [mul_comm]
  have htail_val : P.real {ω | υ < ∑ m : Fin 2, ‖(ϱ : ℂ) • ω m‖ ^ 2} = 5 * Real.exp (-4) := by
    have htail := inactive_tail_eq_regularizedUpperGamma (M := 2) (ϱ := ϱ) two_pos hv_id
      (by dsimp [ϱ]; norm_num) υ
    dsimp only [id] at htail
    rw [htail, show υ * ϱ ^ (-2 : ℤ) = 4 by dsimp [υ, c, ϱ]; norm_num,
      Real.regularizedUpperGamma_natCast (by norm_num) (by norm_num)]
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  exact ⟨hinit, hvStar, hQ_v, hlamStar, hQ_lam, hSE, by simpa using hlaw, hpdf_val, htail_val⟩

end Witness

end Papers.arxiv_2202_08096
