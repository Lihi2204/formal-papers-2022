module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.CDF
public import Papers.arxiv_2209_14768.ChannelModel
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Hypoexponential.Support
import TauCeti.Probability.Distributions.Hypoexponential.Transforms
import TauCeti.Probability.Distributions.NoncentralChi.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# HARQ-CC Combined SNR Law and Moment Generating Function

This module formalizes the combined-SNR random variable
$$Y_l = \sum_{\iota = 1}^l P_\iota |h_\iota|^2$$
and its spectral/MGF characterization from Section 2.2 (Eq. (10)) and Appendix A
(Eq. (27)–(29)) of `arXiv:2209.14768v1`
(`power_allocation.tex`):

- `Papers.«arxiv-2209.14768».ccSum`: combined SNR $Y_l = \sum_{\iota=1}^l P_\iota z_\iota^2$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccLaw`: pushforward probability distribution of $Y_l$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccOutage`: HARQ-CC outage probability $p_{out,l}^{CC}$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccCovMatrix`: symmetric positive-definite matrix
  ${\bf F}^{1/2} {\bf E} {\bf F}^{1/2}$, its determinant, eigenvalues, and distinct reciprocal
  poles $\lambda_1, \dots, \lambda_{\mathcal K}$ with multiplicities $q_1, \dots, q_{\mathcal K}$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.mgf_ccSum`: MGF formula
  $\mathbb{E}[e^{s Y_l}] = \det({\bf I} - s {\bf F}^{1/2} {\bf E} {\bf F}^{1/2})^{-m}$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccLaw_eq_map_sum_gamma`: identification of `ccLaw`
  as a weighted sum of independent $\mathrm{Gamma}(m, 1)$ variables for all real $m > 0$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccLaw_eq_hypoexponential`: identification of `ccLaw`
  as a hypoexponential distribution for integer fading order $m \in \mathbb{N}_+$.

## Source correspondence

* Section 2.2 (Eq. (10)) and Appendix A (Eq. (27)–(29)) in `power_allocation.tex`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Matrix Finset

namespace Papers.arxiv_2209_14768

/-- Combined post-MRC SNR $Y_l = \sum_{\iota=1}^l P_\iota |h_\iota|^2$ after $l$ HARQ-CC
rounds (Eq. (10)). -/
def ccSum (l : ℕ) (P : Fin l → ℝ) (z : Fin l → ℝ) : ℝ :=
  ∑ ι : Fin l, P ι * z ι ^ 2

/-- Definitional equality for `ccSum`. -/
lemma ccSum_def (l : ℕ) (P : Fin l → ℝ) (z : Fin l → ℝ) :
    ccSum l P z = ∑ ι : Fin l, P ι * z ι ^ 2 := rfl

/-- Measurability of `ccSum`. -/
@[fun_prop]
lemma measurable_ccSum (l : ℕ) (P : Fin l → ℝ) : Measurable (ccSum l P) := by
  change Measurable fun z : Fin l → ℝ ↦ ∑ ι : Fin l, P ι * z ι ^ 2
  fun_prop

/-- Nonnegativity of `ccSum` for nonnegative round powers. -/
lemma ccSum_nonneg {l : ℕ} {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι) (z : Fin l → ℝ) :
    0 ≤ ccSum l P z :=
  Finset.sum_nonneg fun ι _ ↦ mul_nonneg (hP ι) (sq_nonneg _)

/-! ### Laplace transform uniqueness on `[0, ∞)` -/

private lemma eq_of_laplace_eq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : ∀ᵐ x ∂μ₁, 0 ≤ x) (h2 : ∀ᵐ x ∂μ₂, 0 ≤ x)
    (hlap : ∀ n : ℕ, ∫ x, Real.exp (-((n : ℝ) * x)) ∂μ₁ =
      ∫ x, Real.exp (-((n : ℝ) * x)) ∂μ₂) :
    μ₁ = μ₂ := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-max x 0)
  have hg_cont : Continuous g := by fun_prop
  have hg_mem : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩
  have hg_pow : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → g x ^ n = Real.exp (-((n : ℝ) * x)) := by
    intro n x hx
    simp only [g, max_eq_left hx, ← Real.exp_nat_mul]
    ring_nf
  have hpow_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ),
      Integrable (fun x ↦ g x ^ n) ν := fun ν _ n ↦ by
    refine Integrable.of_mem_Icc 0 1 (hg_cont.pow n).aemeasurable (ae_of_all _ fun x ↦ ?_)
    exact ⟨pow_nonneg (hg_mem x).1 n, pow_le_one₀ (hg_mem x).1 (hg_mem x).2⟩
  have hpow_eq : ∀ n : ℕ, ∫ x, g x ^ n ∂μ₁ = ∫ x, g x ^ n ∂μ₂ := by
    intro n
    have hi1 : (∫ x, g x ^ n ∂μ₁) = ∫ x, Real.exp (-((n : ℝ) * x)) ∂μ₁ :=
      integral_congr_ae (h1.mono fun x hx ↦ hg_pow n hx)
    have hi2 : (∫ x, g x ^ n ∂μ₂) = ∫ x, Real.exp (-((n : ℝ) * x)) ∂μ₂ :=
      integral_congr_ae (h2.mono fun x hx ↦ hg_pow n hx)
    rw [hi1, hi2, hlap n]
  have hpoly_eq : ∀ Q : Polynomial ℝ, ∫ x, Q.eval (g x) ∂μ₁ = ∫ x, Q.eval (g x) ∂μ₂ := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      have hint_poly : ∀ (R : Polynomial ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν],
          Integrable (fun x ↦ R.eval (g x)) ν := fun R ν _ ↦ by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn R.continuous.continuousOn
        exact Integrable.of_bound (R.continuous.comp hg_cont).aestronglyMeasurable C
          (ae_of_all _ fun x ↦ hC (g x) (hg_mem x))
      simp only [Polynomial.eval_add, integral_add (hint_poly P₁ μ₁) (hint_poly P₂ μ₁),
        integral_add (hint_poly P₁ μ₂) (hint_poly P₂ μ₂), ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, integral_const_mul, hpow_eq n]
  have hcont_eq : ∀ ψ : ℝ → ℝ, Continuous ψ →
      ∫ x, ψ (g x) ∂μ₁ = ∫ x, ψ (g x) ∂μ₂ := by
    intro ψ hψ
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn
      (ε / 4) (by positivity)
    have hψ_int1 : Integrable (fun x ↦ ψ (g x)) μ₁ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
      exact Integrable.of_bound (hψ.comp hg_cont).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC (g x) (hg_mem x))
    have hψ_int2 : Integrable (fun x ↦ ψ (g x)) μ₂ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
      exact Integrable.of_bound (hψ.comp hg_cont).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC (g x) (hg_mem x))
    have hQ_int1 : Integrable (fun x ↦ Q.eval (g x)) μ₁ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn Q.continuous.continuousOn
      exact Integrable.of_bound (Q.continuous.comp hg_cont).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC (g x) (hg_mem x))
    have hQ_int2 : Integrable (fun x ↦ Q.eval (g x)) μ₂ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn Q.continuous.continuousOn
      exact Integrable.of_bound (Q.continuous.comp hg_cont).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC (g x) (hg_mem x))
    have h1_le : ‖∫ x, ψ (g x) ∂μ₁ - ∫ x, Q.eval (g x) ∂μ₁‖ ≤ ε / 4 := by
      rw [← integral_sub hψ_int1 hQ_int1]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ x, ‖ψ (g x) - Q.eval (g x)‖ ∂μ₁ ≤ ∫ _ : ℝ, ε / 4 ∂μ₁ :=
        integral_mono_ae (hψ_int1.sub hQ_int1).norm (integrable_const _)
          (ae_of_all _ fun x ↦ by
            dsimp only
            rw [norm_sub_rev]
            exact (hQ (g x) (hg_mem x)).le)
      simpa using hle
    have h2_le : ‖∫ x, ψ (g x) ∂μ₂ - ∫ x, Q.eval (g x) ∂μ₂‖ ≤ ε / 4 := by
      rw [← integral_sub hψ_int2 hQ_int2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ x, ‖ψ (g x) - Q.eval (g x)‖ ∂μ₂ ≤ ∫ _ : ℝ, ε / 4 ∂μ₂ :=
        integral_mono_ae (hψ_int2.sub hQ_int2).norm (integrable_const _)
          (ae_of_all _ fun x ↦ by
            dsimp only
            rw [norm_sub_rev]
            exact (hQ (g x) (hg_mem x)).le)
      simpa using hle
    calc ‖(∫ x, ψ (g x) ∂μ₁) - ∫ x, ψ (g x) ∂μ₂‖
        = ‖((∫ x, ψ (g x) ∂μ₁) - ∫ x, Q.eval (g x) ∂μ₁) -
            ((∫ x, ψ (g x) ∂μ₂) - ∫ x, Q.eval (g x) ∂μ₂)‖ := by
          rw [hpoly_eq Q]
          ring_nf
      _ ≤ ‖(∫ x, ψ (g x) ∂μ₁) - ∫ x, Q.eval (g x) ∂μ₁‖ +
            ‖(∫ x, ψ (g x) ∂μ₂) - ∫ x, Q.eval (g x) ∂μ₂‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add h1_le h2_le
      _ ≤ ε := by linarith
  refine Measure.eq_of_cdf μ₁ μ₂ (StieltjesFunction.ext fun y ↦ ?_)
  by_cases hy : y < 0
  · have hzero : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ᵐ x ∂ν, 0 ≤ x) → cdf ν y = 0 := fun ν _ hν ↦ by
      rw [cdf_eq_real, measureReal_def,
        measure_mono_null (fun x hx ↦ not_le.mpr (lt_of_le_of_lt hx hy)) (ae_iff.mp hν),
        ENNReal.toReal_zero]
    rw [hzero μ₁ h1, hzero μ₂ h2]
  · push Not at hy
    let ψ : ℕ → ℝ → ℝ := fun k u ↦ min 1 (max 0 (1 + ((k : ℝ) + 1) * (u - Real.exp (-y))))
    have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦ by fun_prop
    have hψ_bound : ∀ k x, ‖ψ k (g x)‖ ≤ (1 : ℝ) := fun k x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by simp [ψ], min_le_left _ _⟩
    have hψ_lim : ∀ x, 0 ≤ x → Filter.Tendsto (fun k ↦ ψ k (g x)) Filter.atTop
        (nhds ((Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x hx
      by_cases hxy : x ≤ y
      · rw [Set.indicator_of_mem hxy]
        have hconst : ∀ k, ψ k (g x) = 1 := fun k ↦ by
          have hexp : Real.exp (-y) ≤ g x := by
            simp only [g, max_eq_left hx, Real.exp_le_exp]
            linarith
          have hge1 : 1 ≤ 1 + ((k : ℝ) + 1) * (g x - Real.exp (-y)) := by
            have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
            nlinarith
          simp [ψ, min_eq_left (le_max_of_le_right hge1)]
        simp_rw [hconst]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hxy]
        have hyx : y < x := lt_of_not_ge hxy
        have hexp : g x < Real.exp (-y) := by
          simp only [g, max_eq_left hx, Real.exp_lt_exp]
          linarith
        have hten : Filter.Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1) * (g x - Real.exp (-y)))
            Filter.atTop Filter.atBot := by
          have hsub : g x - Real.exp (-y) < 0 := sub_neg.mpr hexp
          have hk : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.add_atBot (hk.atTop_mul_const_of_neg hsub)
        have hev : ∀ᶠ k in Filter.atTop, ψ k (g x) = 0 := by
          filter_upwards [Filter.Tendsto.eventually_le_atBot hten 0] with k hk
          simp [ψ, max_eq_left hk]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hind_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ∫ x, (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) x ∂ν = cdf ν y := fun ν _ ↦ by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      exact (cdf_eq_real ν y).symm
    have ht1 : Filter.Tendsto (fun k ↦ ∫ x, ψ k (g x) ∂μ₁) Filter.atTop (nhds (cdf μ₁ y)) := by
      rw [← hind_int μ₁]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ ((hψ_cont k).comp hg_cont).aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ ae_of_all _ (hψ_bound k)) (h1.mono fun x hx ↦ hψ_lim x hx)
    have ht2 : Filter.Tendsto (fun k ↦ ∫ x, ψ k (g x) ∂μ₂) Filter.atTop (nhds (cdf μ₂ y)) := by
      rw [← hind_int μ₂]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ ((hψ_cont k).comp hg_cont).aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ ae_of_all _ (hψ_bound k)) (h2.mono fun x hx ↦ hψ_lim x hx)
    have heq_seq : (fun k ↦ ∫ x, ψ k (g x) ∂μ₁) = fun k ↦ ∫ x, ψ k (g x) ∂μ₂ :=
      funext fun k ↦ hcont_eq (ψ k) (hψ_cont k)
    rw [heq_seq] at ht1
    exact tendsto_nhds_unique ht1 ht2

namespace NakagamiChannel

/-! ### HARQ-CC combined-SNR distribution and covariance spectrum -/

section CCLaw

variable (ch : NakagamiChannel)

/-- Probability distribution of the combined post-MRC SNR
$Y_l = \sum_{\iota=1}^l P_\iota |h_\iota|^2$ after $l$ HARQ-CC transmission rounds. -/
def ccLaw (l : ℕ) (P : Fin l → ℝ) : Measure ℝ :=
  (ch.jointMeasure l).map (ccSum l P)

/-- Definitional equality for `NakagamiChannel.ccLaw`. -/
lemma ccLaw_def (l : ℕ) (P : Fin l → ℝ) :
    ch.ccLaw l P = (ch.jointMeasure l).map (ccSum l P) := rfl

/-- `NakagamiChannel.ccLaw` is a probability measure for all `l` and `P`. -/
instance instIsProbabilityMeasureCCLaw (l : ℕ) (P : Fin l → ℝ) :
    IsProbabilityMeasure (ch.ccLaw l P) := by
  have _ : AEMeasurable (ccSum l P) (ch.jointMeasure l) := (measurable_ccSum l P).aemeasurable
  rw [ccLaw_def]
  infer_instance

/-- Almost sure nonnegativity of `ccLaw` when all round powers are nonnegative. -/
lemma ae_nonneg_ccLaw (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι) :
    ∀ᵐ y ∂ch.ccLaw l P, 0 ≤ y := by
  rw [ccLaw_def, ae_map_iff (measurable_ccSum l P).aemeasurable measurableSet_Ici]
  exact ae_of_all _ fun z ↦ ccSum_nonneg hP z

/-- Almost sure strict positivity of `ccLaw` for $l > 0$ and strictly positive round powers. -/
lemma ae_pos_ccLaw {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) :
    ∀ᵐ y ∂ch.ccLaw l P, 0 < y := by
  rw [ccLaw_def, ae_map_iff (measurable_ccSum l P).aemeasurable measurableSet_Ioi]
  filter_upwards [ch.ae_pos_jointMeasure l] with z hz
  exact Finset.sum_pos (fun ι _ ↦ mul_pos (hP ι) (sq_pos_of_pos (hz ι)))
    ⟨⟨0, hl⟩, Finset.mem_univ _⟩

/-- Outage probability $p_{out,l}^{CC} = \Pr(\log_2(1 + \sum_{\iota=1}^l P_\iota |h_\iota|^2) < R)$
of the HARQ-CC scheme after $l$ rounds (Eq. (10)). -/
def ccOutage (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  (ch.jointMeasure l).real {z | Real.log (1 + ccSum l P z) / Real.log 2 < R}

/-- Definitional equality for `NakagamiChannel.ccOutage`. -/
lemma ccOutage_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.ccOutage l P R =
      (ch.jointMeasure l).real {z | Real.log (1 + ccSum l P z) / Real.log 2 < R} := rfl

/-- Characterization of `ccOutage` in terms of `ccSum l P z < 2 ^ R - 1`
(Eq. (10)). -/
lemma ccOutage_eq_measureReal_lt (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι) (R : ℝ) :
    ch.ccOutage l P R = (ch.jointMeasure l).real {z | ccSum l P z < 2 ^ R - 1} := by
  rw [ccOutage_def]
  congr 1
  ext z
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : 0 ≤ ccSum l P z := ccSum_nonneg hP z
  have hpos : 0 < 1 + ccSum l P z := by linarith
  simp only [Set.mem_ofPred_eq]
  rw [div_lt_iff₀ hlog2, ← Real.log_rpow zero_lt_two R,
    Real.log_lt_log_iff hpos (Real.rpow_pos_of_pos zero_lt_two R)]
  constructor <;> intro h <;> linarith

/-- Expression of `ccOutage` via `ccLaw` on `(-∞, 2 ^ R - 1)`. -/
lemma ccOutage_eq_ccLaw_Iio (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι) (R : ℝ) :
    ch.ccOutage l P R = (ch.ccLaw l P).real (Set.Iio (2 ^ R - 1)) := by
  rw [ch.ccOutage_eq_measureReal_lt l hP R, ccLaw_def, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_ccSum l P) measurableSet_Iio]
  rfl

/-- Diagonal square-root power scaling matrix
${\bf F}^{1/2} = \mathrm{diag}(\sqrt{\Omega_\iota P_\iota / m})$
from Appendix A (Eq. (28)). -/
def ccMatrixSqrt (l : ℕ) (P : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal (fun ι : Fin l ↦ Real.sqrt (ch.omega ι * P ι / ch.m))

/-- Definitional equality for `NakagamiChannel.ccMatrixSqrt`. -/
lemma ccMatrixSqrt_def (l : ℕ) (P : Fin l → ℝ) :
    ch.ccMatrixSqrt l P =
      Matrix.diagonal (fun ι : Fin l ↦ Real.sqrt (ch.omega ι * P ι / ch.m)) := rfl

/-- Entrywise evaluation of `NakagamiChannel.ccMatrixSqrt`. -/
@[simp]
lemma ccMatrixSqrt_apply (l : ℕ) (P : Fin l → ℝ) (i j : Fin l) :
    ch.ccMatrixSqrt l P i j =
      if i = j then Real.sqrt (ch.omega i * P i / ch.m) else 0 := rfl

/-- Symmetric positive-definite matrix ${\bf M} = {\bf F}^{1/2} {\bf E} {\bf F}^{1/2}$ governing
the MGF $M_{Y_l}(s) = \det({\bf I} - s {\bf M})^{-m}$ (Eq. (28)). -/
def ccCovMatrix (l : ℕ) (P : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  ch.ccMatrixSqrt l P * ch.corrMatrix l * ch.ccMatrixSqrt l P

/-- Definitional equality for `NakagamiChannel.ccCovMatrix`. -/
lemma ccCovMatrix_def (l : ℕ) (P : Fin l → ℝ) :
    ch.ccCovMatrix l P = ch.ccMatrixSqrt l P * ch.corrMatrix l * ch.ccMatrixSqrt l P := rfl

/-- Symmetry (`IsHermitian`) of `ccCovMatrix`. -/
lemma isHermitian_ccCovMatrix (l : ℕ) (P : Fin l → ℝ) :
    (ch.ccCovMatrix l P).IsHermitian := by
  have hdiag : (ch.ccMatrixSqrt l P).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _
      (Pi.isSelfAdjoint.mpr fun _ ↦ IsSelfAdjoint.all _)
  rw [ccCovMatrix_def]
  calc (ch.ccMatrixSqrt l P * ch.corrMatrix l * ch.ccMatrixSqrt l P)ᴴ
      = (ch.ccMatrixSqrt l P)ᴴ * (ch.corrMatrix l)ᴴ * (ch.ccMatrixSqrt l P)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ch.ccMatrixSqrt l P * ch.corrMatrix l * ch.ccMatrixSqrt l P := by
        rw [hdiag.eq, (ch.isHermitian_corrMatrix l).eq]

/-- Positive definiteness (`PosDef`) of `ccCovMatrix` for strictly positive round powers. -/
lemma posDef_ccCovMatrix (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) :
    (ch.ccCovMatrix l P).PosDef := by
  have hdiag : (ch.ccMatrixSqrt l P).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _
      (Pi.isSelfAdjoint.mpr fun _ ↦ IsSelfAdjoint.all _)
  have hinj : Function.Injective (ch.ccMatrixSqrt l P).mulVec := by
    intro x y hxy
    ext ι
    have hι := congrFun hxy ι
    simp only [ccMatrixSqrt, Matrix.mulVec_diagonal] at hι
    have hs : Real.sqrt (ch.omega ι * P ι / ch.m) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (mul_pos (ch.omega_pos ι) (hP ι)) ch.m_pos)).ne'
    exact mul_left_cancel₀ hs hι
  rw [ccCovMatrix_def]
  simpa only [hdiag.eq] using (ch.posDef_corrMatrix l).conjTranspose_mul_mul_same hinj

/-- Determinant formula $\det({\bf F}^{1/2} {\bf E} {\bf F}^{1/2}) = \det({\bf E})
\prod_{\iota=1}^l (\Omega_\iota P_\iota / m)$. -/
lemma det_ccCovMatrix (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι) :
    (ch.ccCovMatrix l P).det =
      (∏ ι : Fin l, ch.omega ι * P ι / ch.m) * ch.corrDet l := by
  rw [ccCovMatrix_def, Matrix.det_mul, Matrix.det_mul, ccMatrixSqrt, Matrix.det_diagonal,
    ch.det_corrMatrix l]
  have hsq : (∏ i : Fin l, Real.sqrt (ch.omega i * P i / ch.m)) *
      (∏ i : Fin l, Real.sqrt (ch.omega i * P i / ch.m)) =
      ∏ ι : Fin l, ch.omega ι * P ι / ch.m := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ι _ ↦ Real.mul_self_sqrt ?_
    exact div_nonneg (mul_nonneg (ch.omega_pos ι).le (hP ι)) ch.m_pos.le
  calc (∏ i : Fin l, Real.sqrt (ch.omega i * P i / ch.m)) * ch.corrDet l *
        (∏ i : Fin l, Real.sqrt (ch.omega i * P i / ch.m))
      = ((∏ i : Fin l, Real.sqrt (ch.omega i * P i / ch.m)) *
          (∏ i : Fin l, Real.sqrt (ch.omega i * P i / ch.m))) * ch.corrDet l := by ring
    _ = (∏ ι : Fin l, ch.omega ι * P ι / ch.m) * ch.corrDet l := by rw [hsq]

/-- Power identity $\det({\bf F}^{1/2} {\bf E} {\bf F}^{1/2})^{-m} =
\frac{m^{ml} \ell(l, \rho)}{\prod_{\iota=1}^l \Omega_\iota^m P_\iota^m}$. -/
lemma det_ccCovMatrix_rpow_neg_m (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) :
    (ch.ccCovMatrix l P).det ^ (-ch.m) =
      ch.m ^ (ch.m * l) * ch.corrFactor l /
        ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m := by
  rw [ch.det_ccCovMatrix l (fun ι ↦ (hP ι).le)]
  have hprod_pos : 0 < ∏ ι : Fin l, ch.omega ι * P ι / ch.m :=
    Finset.prod_pos fun ι _ ↦ div_pos (mul_pos (ch.omega_pos ι) (hP ι)) ch.m_pos
  rw [Real.mul_rpow hprod_pos.le (ch.corrDet_pos l).le, ← ch.corrFactor_def l]
  have hfac : (∏ ι : Fin l, ch.omega ι * P ι / ch.m) ^ (-ch.m) =
      ch.m ^ (ch.m * l) / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m := by
    have hprod_rpow : ∀ (m₀ : ℕ) (f : Fin m₀ → ℝ), (∀ i, 0 ≤ f i) →
        (∏ i : Fin m₀, f i) ^ (-ch.m) = ∏ i : Fin m₀, f i ^ (-ch.m) := fun m₀ f hf ↦ by
      induction m₀ with
      | zero => simp
      | succ j ihj =>
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
          Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
          ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    rw [hprod_rpow l (fun ι ↦ ch.omega ι * P ι / ch.m) fun ι ↦
      (div_pos (mul_pos (ch.omega_pos ι) (hP ι)) ch.m_pos).le]
    have hterm : ∀ ι : Fin l, (ch.omega ι * P ι / ch.m) ^ (-ch.m) =
        ch.m ^ ch.m / (ch.omega ι ^ ch.m * P ι ^ ch.m) := fun ι ↦ by
      rw [Real.rpow_neg (div_pos (mul_pos (ch.omega_pos ι) (hP ι)) ch.m_pos).le,
        Real.div_rpow (mul_pos (ch.omega_pos ι) (hP ι)).le ch.m_pos.le,
        inv_div, Real.mul_rpow (ch.omega_pos ι).le (hP ι).le]
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul ch.m_pos.le]
  rw [hfac]
  ring

/-- Eigenvalues $\mu_1, \dots, \mu_l$ of ${\bf F}^{1/2} {\bf E} {\bf F}^{1/2}$. -/
def ccEigenvalues (l : ℕ) (P : Fin l → ℝ) (ι : Fin l) : ℝ :=
  (ch.isHermitian_ccCovMatrix l P).eigenvalues ι

/-- Strict positivity of every eigenvalue of `ccCovMatrix` for positive round powers. -/
lemma ccEigenvalues_pos (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) (ι : Fin l) :
    0 < ch.ccEigenvalues l P ι :=
  (ch.posDef_ccCovMatrix l hP).eigenvalues_pos ι

/-- Reciprocal eigenvalues $\mu_\iota^{-1}$ (the MGF poles of $Y_l$). -/
def ccEigenRecip (l : ℕ) (P : Fin l → ℝ) (ι : Fin l) : ℝ :=
  (ch.ccEigenvalues l P ι)⁻¹

/-- Definitional equality for `NakagamiChannel.ccEigenRecip`. -/
lemma ccEigenRecip_def (l : ℕ) (P : Fin l → ℝ) (ι : Fin l) :
    ch.ccEigenRecip l P ι = (ch.ccEigenvalues l P ι)⁻¹ := rfl

/-- Strict positivity of every reciprocal eigenvalue `ccEigenRecip`. -/
lemma ccEigenRecip_pos (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) (ι : Fin l) :
    0 < ch.ccEigenRecip l P ι :=
  inv_pos.mpr (ch.ccEigenvalues_pos l hP ι)

/-- The finite set of distinct poles $\{\lambda_1, \dots, \lambda_{\mathcal K}\}$ of $M_{Y_l}(s)$
(Theorem 2). -/
def ccDistinctPoles (l : ℕ) (P : Fin l → ℝ) : Finset ℝ :=
  Finset.univ.image (ch.ccEigenRecip l P)

/-- Definitional equality for `NakagamiChannel.ccDistinctPoles`. -/
lemma ccDistinctPoles_def (l : ℕ) (P : Fin l → ℝ) :
    ch.ccDistinctPoles l P = Finset.univ.image (ch.ccEigenRecip l P) := rfl

/-- Multiplicity $q_\kappa$ of pole $\lambda_\kappa$ among the eigenvalues of
${\bf F}^{1/2} {\bf E} {\bf F}^{1/2}$. -/
def ccPoleMult (l : ℕ) (P : Fin l → ℝ) (lam : ℝ) : ℕ :=
  #{ι : Fin l | ch.ccEigenRecip l P ι = lam}

/-- Definitional equality for `NakagamiChannel.ccPoleMult`. -/
lemma ccPoleMult_def (l : ℕ) (P : Fin l → ℝ) (lam : ℝ) :
    ch.ccPoleMult l P lam = #{ι : Fin l | ch.ccEigenRecip l P ι = lam} := rfl

/-- Every distinct pole in `ccDistinctPoles` has strictly positive multiplicity $q_\kappa \ge 1$. -/
lemma ccPoleMult_pos (l : ℕ) (P : Fin l → ℝ) {lam : ℝ} (hlam : lam ∈ ch.ccDistinctPoles l P) :
    0 < ch.ccPoleMult l P lam := by
  obtain ⟨ι, -, rfl⟩ := Finset.mem_image.mp hlam
  exact Finset.card_pos.mpr ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, rfl⟩⟩

/-- The pole multiplicities sum to the number of rounds:
$\sum_{\kappa=1}^{\mathcal K} q_\kappa = l$. -/
lemma sum_ccPoleMult (l : ℕ) (P : Fin l → ℝ) :
    ∑ lam ∈ ch.ccDistinctPoles l P, ch.ccPoleMult l P lam = l := by
  have h := Finset.card_eq_sum_card_fiberwise (f := ch.ccEigenRecip l P)
    (s := Finset.univ) (t := ch.ccDistinctPoles l P)
    (fun ι _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ι))
  simpa [ccPoleMult] using h.symm

/-- Every distinct pole in `ccDistinctPoles` is strictly positive for positive round powers. -/
lemma ccDistinctPoles_pos (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {lam : ℝ} (hlam : lam ∈ ch.ccDistinctPoles l P) : 0 < lam := by
  obtain ⟨ι, -, rfl⟩ := Finset.mem_image.mp hlam
  exact ch.ccEigenRecip_pos l hP ι

/-- Eigenvalue product formula $\det({\bf I} - s {\bf F}^{1/2} {\bf E} {\bf F}^{1/2}) =
\prod_{\iota=1}^l (1 - s \mu_\iota)$. -/
lemma det_one_sub_smul_ccCovMatrix_eq_prod_eigenvalues (l : ℕ) (P : Fin l → ℝ) (s : ℝ) :
    (1 - s • ch.ccCovMatrix l P).det = ∏ ι : Fin l, (1 - s * ch.ccEigenvalues l P ι) := by
  have hA := ch.isHermitian_ccCovMatrix l P
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin l) (Fin l) ℝ) hA.eigenvectorUnitary
  have hspec : ch.ccCovMatrix l P = e (Matrix.diagonal (ch.ccEigenvalues l P)) :=
    hA.spectral_theorem
  have hmat : 1 - s • ch.ccCovMatrix l P =
      e (Matrix.diagonal (fun ι : Fin l ↦ 1 - s * ch.ccEigenvalues l P ι)) := by
    rw [hspec, ← map_smul, ← map_one e, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdet : ∀ M : Matrix (Fin l) (Fin l) ℝ, (e M).det = M.det := fun M ↦ by
    rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one, one_mul]
  rw [hmat, hdet, Matrix.det_diagonal]

/-- Determinant-lemma expansion of $\det({\bf I} - s {\bf F}^{1/2} {\bf E} {\bf F}^{1/2})$
matching Eq. (28). -/
lemma det_one_sub_smul_ccCovMatrix_eq_rankOne (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι)
    (s : ℝ) (hs : ∀ ι : Fin l, s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m ≠ 1) :
    (1 - s • ch.ccCovMatrix l P).det =
      (∏ ι : Fin l, (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m)) *
        (1 + ∑ ι : Fin l, (s * P ι * ch.omega ι * ch.rhoSq ι / ch.m) /
          (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m - 1)) := by
  let c : Fin l → ℝ := fun ι ↦ Real.sqrt (ch.omega ι * P ι / ch.m)
  let d : Fin l → ℝ := fun ι ↦ 1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m
  let v : Fin l → ℝ := fun ι ↦ c ι * ch.rhoPow ι
  have hcsq : ∀ ι, c ι ^ 2 = ch.omega ι * P ι / ch.m := fun ι ↦
    Real.sq_sqrt (div_nonneg (mul_nonneg (ch.omega_pos ι).le (hP ι)) ch.m_pos.le)
  have hM_eq : 1 - s • ch.ccCovMatrix l P =
      Matrix.diagonal d + Matrix.vecMulVec (fun ι ↦ (-s) * v ι) v := by
    rw [ccCovMatrix_def, ch.corrMatrix_eq_diagonal_add_vecMulVec l]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, ccMatrixSqrt_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq']
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, d, v, c]
      have h1 : Real.sqrt (ch.omega i * P i / ch.m) * Real.sqrt (ch.omega i * P i / ch.m) =
          ch.omega i * P i / ch.m := by
        rw [← sq]
        exact hcsq i
      have h2 : ch.rhoPow i * ch.rhoPow i = ch.rhoSq i := by
        rw [← sq, ← ch.rhoSq_eq_sq i]
      calc 1 - s * (Real.sqrt (ch.omega i * P i / ch.m) *
              (1 - ch.rhoSq i + ch.rhoPow i * ch.rhoPow i) *
              Real.sqrt (ch.omega i * P i / ch.m))
          = 1 - s * ((Real.sqrt (ch.omega i * P i / ch.m) * Real.sqrt (ch.omega i * P i / ch.m)) *
              (1 - ch.rhoSq i + ch.rhoPow i * ch.rhoPow i)) := by ring
        _ = 1 - s * ((ch.omega i * P i / ch.m) * (1 - ch.rhoSq i + ch.rhoSq i)) := by rw [h1, h2]
        _ = 1 - s * P i * ch.omega i * (1 - ch.rhoSq i) / ch.m +
              (-s) * (Real.sqrt (ch.omega i * P i / ch.m) * Real.sqrt (ch.omega i * P i / ch.m)) *
              (ch.rhoPow i * ch.rhoPow i) := by
            rw [h1, h2]
            ring
        _ = 1 - s * P i * ch.omega i * (1 - ch.rhoSq i) / ch.m +
              (-s) * (Real.sqrt (ch.omega i * P i / ch.m) * ch.rhoPow i) *
              (Real.sqrt (ch.omega i * P i / ch.m) * ch.rhoPow i) := by
            ring
    · simp only [hij, ↓reduceIte, zero_add, v, c]
      ring
  let w : Fin l → ℝ := fun ι ↦ (d ι)⁻¹ * ((-s) * v ι)
  have hd_ne : ∀ ι, d ι ≠ 0 := fun ι ↦ sub_ne_zero.mpr (hs ι).symm
  have hfac : Matrix.diagonal d + Matrix.vecMulVec (fun ι ↦ (-s) * v ι) v =
      Matrix.diagonal d * (1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit v) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, w]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdi : d i ≠ 0 := hd_ne i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp
    · simp only [hij, ↓reduceIte]
      field_simp
      ring
  rw [hM_eq, hfac, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  congr 1
  simp only [dotProduct, w, v, d]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  have h1 : c ι * ch.rhoPow ι * ((1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m)⁻¹ *
      (-s * (c ι * ch.rhoPow ι))) =
      (-s * (c ι ^ 2 * ch.rhoPow ι ^ 2)) /
        (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) := by ring
  rw [h1, hcsq ι, ← ch.rhoSq_eq_sq ι]
  have hdi : 1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m ≠ 0 := hd_ne ι
  have hdi' : s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m - 1 ≠ 0 := by
    intro h
    exact hdi (by linarith)
  field_simp [hdi, hdi', ch.m_pos.ne']
  rw [← div_neg]
  congr 1
  ring

/-- Pole-product factorization of $\det({\bf I} - s {\bf F}^{1/2} {\bf E} {\bf F}^{1/2})^{-m}$
(Theorem 2, Eq. (28)). -/
lemma det_one_sub_smul_ccCovMatrix_rpow_neg_m (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {s : ℝ} (hs : ∀ lam ∈ ch.ccDistinctPoles l P, s < lam) :
    (1 - s • ch.ccCovMatrix l P).det ^ (-ch.m) =
      (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
        ∏ lam ∈ ch.ccDistinctPoles l P, (lam - s) ^ (-(ch.m * ch.ccPoleMult l P lam)) := by
  have hμ : ∀ ι, 0 < ch.ccEigenvalues l P ι := ch.ccEigenvalues_pos l hP
  have hlam_s : ∀ ι, 0 < ch.ccEigenRecip l P ι - s := fun ι ↦
    sub_pos.mpr (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ ι)))
  have hdet_eq : (1 - s • ch.ccCovMatrix l P).det =
      (ch.ccCovMatrix l P).det *
        ∏ lam ∈ ch.ccDistinctPoles l P, (lam - s) ^ ch.ccPoleMult l P lam := by
    rw [ch.det_one_sub_smul_ccCovMatrix_eq_prod_eigenvalues l P s,
      (ch.isHermitian_ccCovMatrix l P).det_eq_prod_eigenvalues]
    change (∏ ι : Fin l, (1 - s * ch.ccEigenvalues l P ι)) =
      (∏ ι : Fin l, ch.ccEigenvalues l P ι) *
        ∏ lam ∈ Finset.univ.image (ch.ccEigenRecip l P),
          (lam - s) ^ #{ι : Fin l | ch.ccEigenRecip l P ι = lam}
    have hfib : (∏ ι : Fin l, (ch.ccEigenRecip l P ι - s)) =
        ∏ lam ∈ Finset.univ.image (ch.ccEigenRecip l P),
          (lam - s) ^ #{ι : Fin l | ch.ccEigenRecip l P ι = lam} := by
      have h := Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.image (ch.ccEigenRecip l P)) (g := ch.ccEigenRecip l P)
        (fun ι _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ι))
        (fun ι ↦ ch.ccEigenRecip l P ι - s)
      rw [← h]
      refine Finset.prod_congr rfl fun lam _ ↦ ?_
      rw [Finset.prod_congr rfl (fun ι hι ↦ by rw [(Finset.mem_filter.mp hι).2]),
        Finset.prod_const]
    rw [← hfib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ι _ ↦ ?_
    have hμne : ch.ccEigenvalues l P ι ≠ 0 := (hμ ι).ne'
    simp only [ccEigenRecip]
    field_simp
  have hdet_pos : 0 < (ch.ccCovMatrix l P).det := (ch.posDef_ccCovMatrix l hP).det_pos
  have hprod_pos : 0 < ∏ lam ∈ ch.ccDistinctPoles l P, (lam - s) ^ ch.ccPoleMult l P lam :=
    Finset.prod_pos fun lam hlam ↦ pow_pos (sub_pos.mpr (hs lam hlam)) _
  rw [hdet_eq, Real.mul_rpow hdet_pos.le hprod_pos.le, ch.det_ccCovMatrix_rpow_neg_m l hP]
  congr 1
  have hprod_rpow : ∀ S : Finset ℝ, (∀ lam ∈ S, s < lam) →
      (∏ lam ∈ S, (lam - s) ^ ch.ccPoleMult l P lam) ^ (-ch.m) =
      ∏ lam ∈ S, ((lam - s) ^ ch.ccPoleMult l P lam) ^ (-ch.m) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ← ih (fun lam hl ↦ hS lam (Finset.mem_insert_of_mem hl))]
      exact Real.mul_rpow
        (pow_nonneg (sub_pos.mpr (hS a (Finset.mem_insert_self a T))).le _)
        (Finset.prod_nonneg fun lam hl ↦
          pow_nonneg (sub_pos.mpr (hS lam (Finset.mem_insert_of_mem hl))).le _)
  rw [hprod_rpow _ hs]
  refine Finset.prod_congr rfl fun lam hlam ↦ ?_
  have hpos : 0 < lam - s := sub_pos.mpr (hs lam hlam)
  rw [← Real.rpow_natCast (lam - s) (ch.ccPoleMult l P lam), ← Real.rpow_mul hpos.le]
  congr 1
  ring

/-! ### Moment generating function and law identification -/

private lemma mgf_ccSum_of_nonpos (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {s : ℝ} (hs : s ≤ 0) :
    ∫ z, Real.exp (s * ccSum l P z) ∂ch.jointMeasure l =
      (1 - s • ch.ccCovMatrix l P).det ^ (-ch.m) := by
  have hnonneg : ∀ z, 0 ≤ Real.exp (s * ccSum l P z) := fun _ ↦ (Real.exp_pos _).le
  have hint_z : Integrable (fun z ↦ Real.exp (s * ccSum l P z)) (ch.jointMeasure l) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hs (ccSum_nonneg (fun ι ↦ (hP ι).le) z)))
  have hkern : Measurable (fun t : ℝ ↦
      (ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure) :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun ι : Fin l ↦ ch.condFactorProbMeasure ι)
      (fun ι ↦ ch.measurable_condFactorProbMeasure ι)
  have hmeas_exp : Measurable fun z : Fin l → ℝ ↦ ENNReal.ofReal (Real.exp (s * ccSum l P z)) :=
    (measurable_const.mul (measurable_ccSum l P)).exp.ennreal_ofReal
  have hinner : ∀ t : ℝ, 0 ≤ t →
      (∫⁻ z : Fin l → ℝ, ENNReal.ofReal (Real.exp (s * ccSum l P z))
        ∂(ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure) =
      ENNReal.ofReal
        ((∏ ι : Fin l, (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ^ (-ch.m)) *
        Real.exp ((∑ ι : Fin l, ch.omegaWeight ι *
          (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) /
          (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m)) * t)) := by
    intro t ht
    rw [ProbabilityMeasure.toMeasure_pi]
    let μpi : Measure (Fin l → ℝ) := Measure.pi fun ι : Fin l ↦ ch.condFactorMeasure ι t
    have hint_pi : Integrable (fun z : Fin l → ℝ ↦ Real.exp (s * ccSum l P z)) μpi :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hs (ccSum_nonneg (fun ι ↦ (hP ι).le) z)))
    change ∫⁻ z : Fin l → ℝ, ENNReal.ofReal (Real.exp (s * ccSum l P z)) ∂μpi = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pi (ae_of_all _ hnonneg)]
    congr 1
    have hind : iIndepFun (fun (ι : Fin l) (z : Fin l → ℝ) ↦ P ι * z ι ^ 2) μpi :=
      iIndepFun_pi (μ := fun ι : Fin l ↦ ch.condFactorMeasure ι t)
        (X := fun (ι : Fin l) (x : ℝ) ↦ P ι * x ^ 2) fun _ ↦ by fun_prop
    have hmgf_pi : (∫ z : Fin l → ℝ, Real.exp (s * ccSum l P z) ∂μpi) =
        ∏ ι : Fin l, mgf (fun x : ℝ ↦ P ι * x ^ 2) (ch.condFactorMeasure ι t) s := by
      have hsum_eq : ccSum l P = ∑ ι : Fin l, (fun z : Fin l → ℝ ↦ P ι * z ι ^ 2) := by
        ext z
        simp [ccSum_def]
      have heval : ∀ ι : Fin l,
          mgf (fun z : Fin l → ℝ ↦ P ι * z ι ^ 2) μpi s =
          mgf (fun x : ℝ ↦ P ι * x ^ 2) (ch.condFactorMeasure ι t) s := fun ι ↦ by
        have hmp := (measurePreserving_eval (fun j : Fin l ↦ ch.condFactorMeasure j t) ι).map_eq
        change (∫ z : Fin l → ℝ, Real.exp (s * (P ι * z ι ^ 2)) ∂μpi) =
          ∫ x : ℝ, Real.exp (s * (P ι * x ^ 2)) ∂(ch.condFactorMeasure ι t)
        rw [← hmp, integral_map (measurable_pi_apply ι).aemeasurable (by fun_prop)]
      change mgf (ccSum l P) μpi s = _
      rw [hsum_eq, hind.mgf_sum (fun ι ↦ by fun_prop) Finset.univ]
      exact Finset.prod_congr rfl fun ι _ ↦ heval ι
    rw [hmgf_pi]
    have hfac : ∀ ι : Fin l,
        mgf (fun x : ℝ ↦ P ι * x ^ 2) (ch.condFactorMeasure ι t) s =
        (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ^ (-ch.m) *
          Real.exp ((ch.omegaWeight ι *
            (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) /
            (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m)) * t) := by
      intro ι
      have hsq_law : (ch.condFactorMeasure ι t).map (fun x : ℝ ↦ x ^ 2) =
          (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ch.m)
            (ch.condNoncentrality ι t ^ 2)).map (fun x : ℝ ↦ ch.condScale ι ^ 2 * x) := by
        rw [condFactorMeasure_def]
        exact TauCeti.Probability.noncentralChiMeasure_map_sq (ch.condScale_pos ι)
      have hmgf_sq : mgf (fun x : ℝ ↦ P ι * x ^ 2) (ch.condFactorMeasure ι t) s =
          ∫ y : ℝ, Real.exp (s * (P ι * y))
            ∂((ch.condFactorMeasure ι t).map (fun x : ℝ ↦ x ^ 2)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
        rfl
      rw [hmgf_sq, hsq_law, integral_map (by fun_prop) (by fun_prop)]
      have hint_eq : (∫ x : ℝ, Real.exp (s * (P ι * (ch.condScale ι ^ 2 * x)))
            ∂TauCeti.Probability.noncentralChiSquaredMeasure (2 * ch.m)
              (ch.condNoncentrality ι t ^ 2)) =
          mgf id (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ch.m)
            (ch.condNoncentrality ι t ^ 2)) (s * P ι * ch.condScale ι ^ 2) := by
        simp only [mgf, id_eq]
        congr 1
        ext x
        congr 1
        ring
      have hu_lt : s * P ι * ch.condScale ι ^ 2 < 2⁻¹ := by
        have hnonpos : s * P ι * ch.condScale ι ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs (hP ι).le) (sq_nonneg _)
        linarith
      rw [hint_eq, TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure
        (mul_pos zero_lt_two ch.m_pos).le (ch.condNoncentrality ι t ^ 2) hu_lt,
        NNReal.coe_pow, ch.sq_condNoncentrality ι ht]
      have h1 : 1 - 2 * (s * P ι * ch.condScale ι ^ 2) =
          1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m := by
        rw [ch.sq_condScale ι]
        field_simp [ch.m_pos.ne']
      rw [h1]
      have h2 : -(2 * ch.m / 2) = -ch.m := by ring
      have h3 : 2 * ch.omegaWeight ι * t * (s * P ι * ch.condScale ι ^ 2) /
          (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) =
          (ch.omegaWeight ι * (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) /
            (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m)) * t := by
        rw [ch.sq_condScale ι]
        field_simp [ch.m_pos.ne']
      rw [h2, h3]
    simp_rw [hfac, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul]
  let A : ℝ := ∏ ι : Fin l, (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ^ (-ch.m)
  let B : ℝ := ∑ ι : Fin l, ch.omegaWeight ι *
    (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) /
    (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m)
  have hterm_np : ∀ ι : Fin l, s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m ≤ 0 := fun ι ↦
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs (hP ι).le)
        (ch.omega_pos ι).le) (ch.one_sub_rhoSq_pos ι).le) ch.m_pos.le
  have hA_nonneg : 0 ≤ A := Finset.prod_nonneg fun ι _ ↦ Real.rpow_nonneg
    (by have := hterm_np ι; linarith) _
  have hB_lt : B < 1 := by
    have hle : B ≤ 0 := Finset.sum_nonpos fun ι _ ↦ by
      have hnum : ch.omegaWeight ι * (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (ch.omegaWeight_nonneg ι) (hterm_np ι)
      have hden : 0 < 1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m := by
        have := hterm_np ι
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    linarith
  have hint_outer : Integrable (fun t : ℝ ↦ A * Real.exp (B * t)) (gammaMeasure ch.m 1) :=
    ((TauCeti.Probability.integrableExpSet_id_gammaMeasure ch.m_pos zero_lt_one).symm ▸
      (Set.mem_Iio.mpr hB_lt : B ∈ Set.Iio (1 : ℝ))).const_mul A
  have hmgf_outer :
      (∫ t : ℝ, A * Real.exp (B * t) ∂gammaMeasure ch.m 1) = A * (1 - B) ^ (-ch.m) := by
    rw [integral_const_mul]
    congr 1
    simpa [mgf, id_eq] using TauCeti.Probability.mgf_id_gammaMeasure ch.m_pos zero_lt_one hB_lt
  have hlin : ENNReal.ofReal (∫ z, Real.exp (s * ccSum l P z) ∂ch.jointMeasure l) =
      ENNReal.ofReal (A * (1 - B) ^ (-ch.m)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ hnonneg),
      jointMeasure_def, Measure.lintegral_bind hkern.aemeasurable hmeas_exp.aemeasurable]
    have hae : (fun t : ℝ ↦ ∫⁻ z : Fin l → ℝ, ENNReal.ofReal (Real.exp (s * ccSum l P z))
          ∂(ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure)
        =ᵐ[gammaMeasure ch.m 1] fun t : ℝ ↦ ENNReal.ofReal (A * Real.exp (B * t)) := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ch.m 1] with t ht
      exact hinner t ht.le
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_outer
      (ae_of_all _ fun t ↦ mul_nonneg hA_nonneg (Real.exp_pos _).le), hmgf_outer]
  have hres_nonneg : 0 ≤ A * (1 - B) ^ (-ch.m) :=
    mul_nonneg hA_nonneg (Real.rpow_nonneg (by linarith) _)
  have hint_eq_AB :
      (∫ z, Real.exp (s * ccSum l P z) ∂ch.jointMeasure l) = A * (1 - B) ^ (-ch.m) := by
    have h := congrArg ENNReal.toReal hlin
    rwa [ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_ofReal hres_nonneg] at h
  rw [hint_eq_AB]
  have hs_ne : ∀ ι : Fin l, s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m ≠ 1 := fun ι ↦ by
    have := hterm_np ι
    linarith
  rw [ch.det_one_sub_smul_ccCovMatrix_eq_rankOne l (fun ι ↦ (hP ι).le) s hs_ne]
  have h1B_eq : 1 - B = 1 + ∑ ι : Fin l, (s * P ι * ch.omega ι * ch.rhoSq ι / ch.m) /
      (s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m - 1) := by
    simp only [B, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    have h1 : 1 - ch.rhoSq ι ≠ 0 := ch.one_sub_rhoSq_ne_zero ι
    have h2 : s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m ≠ 1 := hs_ne ι
    rw [omegaWeight_def]
    field_simp [h1, h2, ch.m_pos.ne']
    rw [← div_neg]
    congr 1 <;> ring
  rw [← h1B_eq]
  have hprod_pos : 0 < ∏ ι : Fin l, (1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) :=
    Finset.prod_pos fun ι _ ↦ by
      have := hterm_np ι
      linarith
  rw [Real.mul_rpow hprod_pos.le (by linarith : 0 ≤ 1 - B)]
  congr 1
  simp only [A]
  have hprod_rpow : ∀ (m₀ : ℕ) (f : Fin m₀ → ℝ), (∀ i, 0 ≤ f i) →
      (∏ i : Fin m₀, f i ^ (-ch.m)) = (∏ i : Fin m₀, f i) ^ (-ch.m) := fun m₀ f hf ↦ by
    induction m₀ with
    | zero => simp
    | succ j ihj =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
        Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
        ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
  exact hprod_rpow l (fun ι ↦ 1 - s * P ι * ch.omega ι * (1 - ch.rhoSq ι) / ch.m) fun ι ↦ by
    have := hterm_np ι
    linarith

/-- Identification of `ch.ccLaw l P` as the law of the eigenvalue-weighted sum of $l$ i.i.d.
$\mathrm{Gamma}(m, 1)$ random variables for any real fading order $m > 0$. -/
theorem ccLaw_eq_map_sum_gamma (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) :
    ch.ccLaw l P =
      (Measure.pi fun _ : Fin l ↦ gammaMeasure ch.m 1).map
        (fun z ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) := by
  have _ : IsProbabilityMeasure (gammaMeasure ch.m 1) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos zero_lt_one
  let μpi : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ gammaMeasure ch.m 1
  let ν : Measure ℝ := μpi.map (fun z ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι)
  have hlin_meas : Measurable (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) := by
    fun_prop
  have _ : AEMeasurable (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) μpi :=
    hlin_meas.aemeasurable
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have h1 : ∀ᵐ x ∂ch.ccLaw l P, 0 ≤ x := ch.ae_nonneg_ccLaw l fun ι ↦ (hP ι).le
  have h2 : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_map_iff hlin_meas.aemeasurable measurableSet_Ici]
    filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure
      (fun _ : Fin l ↦ ch.m) (fun _ : Fin l ↦ (1 : ℝ))] with z hz
    exact Finset.sum_nonneg fun ι _ ↦
      mul_nonneg (ch.ccEigenvalues_pos l hP ι).le (hz ι).le
  refine eq_of_laplace_eq h1 h2 fun n ↦ ?_
  rw [ccLaw_def, integral_map (measurable_ccSum l P).aemeasurable (by fun_prop)]
  change (∫ z, Real.exp (-((n : ℝ) * ccSum l P z)) ∂ch.jointMeasure l) =
    ∫ x, Real.exp (-((n : ℝ) * x)) ∂ν
  simp only [← neg_mul]
  rw [ch.mgf_ccSum_of_nonpos l hP (neg_nonpos.mpr (Nat.cast_nonneg n)),
    ch.det_one_sub_smul_ccCovMatrix_eq_prod_eigenvalues l P (-(n : ℝ))]
  have hind : iIndepFun (fun (ι : Fin l) (z : Fin l → ℝ) ↦ ch.ccEigenvalues l P ι * z ι) μpi :=
    iIndepFun_pi (μ := fun _ : Fin l ↦ gammaMeasure ch.m 1)
      (X := fun (ι : Fin l) (x : ℝ) ↦ ch.ccEigenvalues l P ι * x) fun _ ↦ by fun_prop
  have hν_mgf : (∫ x, Real.exp (-(n : ℝ) * x) ∂ν) =
      ∏ ι : Fin l,
        mgf (fun x : ℝ ↦ ch.ccEigenvalues l P ι * x) (gammaMeasure ch.m 1) (-(n : ℝ)) := by
    rw [integral_map hlin_meas.aemeasurable (by fun_prop)]
    have hsum : (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) =
        ∑ ι : Fin l, (fun z : Fin l → ℝ ↦ ch.ccEigenvalues l P ι * z ι) := by
      ext z
      simp
    have heval : ∀ ι : Fin l,
        mgf (fun z : Fin l → ℝ ↦ ch.ccEigenvalues l P ι * z ι) μpi (-(n : ℝ)) =
        mgf (fun x : ℝ ↦ ch.ccEigenvalues l P ι * x) (gammaMeasure ch.m 1) (-(n : ℝ)) := fun ι ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin l ↦ gammaMeasure ch.m 1) ι).map_eq
      change (∫ z : Fin l → ℝ, Real.exp (-(n : ℝ) * (ch.ccEigenvalues l P ι * z ι)) ∂μpi) =
        ∫ x : ℝ, Real.exp (-(n : ℝ) * (ch.ccEigenvalues l P ι * x)) ∂(gammaMeasure ch.m 1)
      rw [← hmp, integral_map (measurable_pi_apply ι).aemeasurable (by fun_prop)]
    change mgf (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) μpi (-(n : ℝ)) = _
    rw [hsum, hind.mgf_sum (fun ι ↦ by fun_prop) Finset.univ]
    exact Finset.prod_congr rfl fun ι _ ↦ heval ι
  rw [hν_mgf]
  have hfac : ∀ ι : Fin l,
      mgf (fun x : ℝ ↦ ch.ccEigenvalues l P ι * x) (gammaMeasure ch.m 1) (-(n : ℝ)) =
      (1 - -(n : ℝ) * ch.ccEigenvalues l P ι) ^ (-ch.m) := fun ι ↦ by
    rw [mgf_const_mul]
    change mgf id (gammaMeasure ch.m 1) (ch.ccEigenvalues l P ι * -(n : ℝ)) = _
    rw [TauCeti.Probability.mgf_id_gammaMeasure ch.m_pos zero_lt_one (by
      have hnp : -(n : ℝ) * ch.ccEigenvalues l P ι ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
          (ch.ccEigenvalues_pos l hP ι).le
      linarith)]
    ring_nf
  simp_rw [hfac]
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      Real.mul_rpow (by
        have hnp : -(n : ℝ) * ch.ccEigenvalues (k + 1) P 0 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
            (ch.ccEigenvalues_pos (k + 1) hP 0).le
        linarith)
        (Finset.prod_pos fun i _ ↦ by
          have hnp : -(n : ℝ) * ch.ccEigenvalues (k + 1) P i.succ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
              (ch.ccEigenvalues_pos (k + 1) hP i.succ).le
          linarith).le]
    congr 1
    clear h1 h2 hind hν_mgf hfac
    have hprod_eq : ∀ (m₀ : ℕ) (f : Fin m₀ → ℝ), (∀ i, 0 ≤ f i) →
        (∏ i : Fin m₀, f i) ^ (-ch.m) = ∏ i : Fin m₀, f i ^ (-ch.m) := fun m₀ f hf ↦ by
      induction m₀ with
      | zero => simp
      | succ j ihj =>
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
          Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
          ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    exact hprod_eq k (fun i ↦ 1 - -(n : ℝ) * ch.ccEigenvalues (k + 1) P i.succ) fun i ↦ by
      have hnp : -(n : ℝ) * ch.ccEigenvalues (k + 1) P i.succ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
          (ch.ccEigenvalues_pos (k + 1) hP i.succ).le
      linarith

/-- Moment generating function
$M_{Y_l}(s) = \det({\bf I} - s {\bf F}^{1/2} {\bf E} {\bf F}^{1/2})^{-m}$
for all $s$ strictly below every pole (Eq. (27), Eq. (28)). -/
theorem mgf_ccSum (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {s : ℝ} (hs : ∀ lam ∈ ch.ccDistinctPoles l P, s < lam) :
    Integrable (fun z ↦ Real.exp (s * ccSum l P z)) (ch.jointMeasure l) ∧
      ∫ z, Real.exp (s * ccSum l P z) ∂ch.jointMeasure l =
        (1 - s • ch.ccCovMatrix l P).det ^ (-ch.m) := by
  have _ : IsProbabilityMeasure (gammaMeasure ch.m 1) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos zero_lt_one
  have hsμ : ∀ ι : Fin l, s * ch.ccEigenvalues l P ι < 1 := fun ι ↦ by
    have hμ := ch.ccEigenvalues_pos l hP ι
    have hlam := hs (ch.ccEigenRecip l P ι) (Finset.mem_image_of_mem _ (Finset.mem_univ ι))
    have h1 := mul_lt_mul_of_pos_right hlam hμ
    rwa [ccEigenRecip, inv_mul_cancel₀ hμ.ne'] at h1
  let μpi : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ gammaMeasure ch.m 1
  have hlin_meas : Measurable (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) := by
    fun_prop
  have hind : iIndepFun (fun (ι : Fin l) (z : Fin l → ℝ) ↦ ch.ccEigenvalues l P ι * z ι) μpi :=
    iIndepFun_pi (μ := fun _ : Fin l ↦ gammaMeasure ch.m 1)
      (X := fun (ι : Fin l) (x : ℝ) ↦ ch.ccEigenvalues l P ι * x) fun _ ↦ by fun_prop
  have hint_pi : Integrable
      (fun z : Fin l → ℝ ↦ Real.exp (s * ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι)) μpi := by
    have hsum_z : ∀ z : Fin l → ℝ,
        (∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) =
          (∑ ι : Fin l, fun w : Fin l → ℝ ↦ ch.ccEigenvalues l P ι * w ι) z := fun z ↦ by simp
    simp_rw [hsum_z]
    refine hind.integrable_exp_mul_sum (fun ι ↦ by fun_prop) fun ι _ ↦ ?_
    have hmem : s * ch.ccEigenvalues l P ι ∈ integrableExpSet id (gammaMeasure ch.m 1) :=
      (TauCeti.Probability.integrableExpSet_id_gammaMeasure ch.m_pos zero_lt_one).symm ▸
        (Set.mem_Iio.mpr (hsμ ι) : s * ch.ccEigenvalues l P ι ∈ Set.Iio (1 : ℝ))
    have h1 : Integrable (fun x : ℝ ↦ Real.exp ((s * ch.ccEigenvalues l P ι) * x))
        (gammaMeasure ch.m 1) := hmem
    have hmp := measurePreserving_eval (fun _ : Fin l ↦ gammaMeasure ch.m 1) ι
    have hcomp := hmp.integrable_comp_of_integrable h1
    refine hcomp.congr (ae_of_all _ fun z ↦ ?_)
    simp only [Function.comp_apply]
    ring_nf
  have hint_law : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (ch.ccLaw l P) := by
    rw [ch.ccLaw_eq_map_sum_gamma l hP,
      integrable_map_measure (by fun_prop) hlin_meas.aemeasurable]
    exact hint_pi
  have hint_joint : Integrable (fun z ↦ Real.exp (s * ccSum l P z)) (ch.jointMeasure l) := by
    rw [ccLaw_def] at hint_law
    exact (integrable_map_measure (by fun_prop) (measurable_ccSum l P).aemeasurable).mp hint_law
  refine ⟨hint_joint, ?_⟩
  have hexp_meas : Measurable (fun x : ℝ ↦ Real.exp (s * x)) := by fun_prop
  have hleft_int : (∫ z, Real.exp (s * ccSum l P z) ∂ch.jointMeasure l) =
      ∫ x, Real.exp (s * x) ∂ch.ccLaw l P := by
    rw [ccLaw_def, integral_map (measurable_ccSum l P).aemeasurable hexp_meas.aestronglyMeasurable]
  rw [hleft_int, ch.ccLaw_eq_map_sum_gamma l hP,
    integral_map hlin_meas.aemeasurable hexp_meas.aestronglyMeasurable]
  have hsum : (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) =
      ∑ ι : Fin l, (fun z : Fin l → ℝ ↦ ch.ccEigenvalues l P ι * z ι) := by
    ext z
    simp
  have heval : ∀ ι : Fin l,
      mgf (fun z : Fin l → ℝ ↦ ch.ccEigenvalues l P ι * z ι) μpi s =
      mgf (fun x : ℝ ↦ ch.ccEigenvalues l P ι * x) (gammaMeasure ch.m 1) s := fun ι ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin l ↦ gammaMeasure ch.m 1) ι).map_eq
    change (∫ z : Fin l → ℝ, Real.exp (s * (ch.ccEigenvalues l P ι * z ι)) ∂μpi) =
      ∫ x : ℝ, Real.exp (s * (ch.ccEigenvalues l P ι * x)) ∂(gammaMeasure ch.m 1)
    rw [← hmp, integral_map (measurable_pi_apply ι).aemeasurable (by fun_prop)]
  change mgf (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, ch.ccEigenvalues l P ι * z ι) μpi s = _
  rw [hsum, hind.mgf_sum (fun ι ↦ by fun_prop) Finset.univ,
    ch.det_one_sub_smul_ccCovMatrix_eq_prod_eigenvalues l P s]
  rw [Finset.prod_congr rfl fun ι _ ↦ heval ι]
  have hfac : ∀ ι : Fin l,
      mgf (fun x : ℝ ↦ ch.ccEigenvalues l P ι * x) (gammaMeasure ch.m 1) s =
      (1 - s * ch.ccEigenvalues l P ι) ^ (-ch.m) := fun ι ↦ by
    rw [mgf_const_mul, mul_comm (ch.ccEigenvalues l P ι) s]
    simpa [mgf, id_eq] using
      TauCeti.Probability.mgf_id_gammaMeasure ch.m_pos zero_lt_one (hsμ ι)
  simp_rw [hfac]
  have hprod_eq : ∀ (m₀ : ℕ) (f : Fin m₀ → ℝ), (∀ i, 0 ≤ f i) →
      (∏ i : Fin m₀, f i ^ (-ch.m)) = (∏ i : Fin m₀, f i) ^ (-ch.m) := fun m₀ f hf ↦ by
    induction m₀ with
    | zero => simp
    | succ j ihj =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
        Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
        ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
  exact hprod_eq l (fun ι ↦ 1 - s * ch.ccEigenvalues l P ι) fun ι ↦ by linarith [hsμ ι]

/-- Pole-product MGF formula (Eq. (28)):
$$M_{Y_l}(s) = \frac{m^{ml} \ell(l, \rho)}{\prod_{\iota=1}^l \Omega_\iota^m P_\iota^m}
\prod_{\kappa=1}^{\mathcal K} (\lambda_\kappa - s)^{-m q_\kappa}.$$ -/
theorem mgf_ccSum_eq_prod_poles (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {s : ℝ} (hs : ∀ lam ∈ ch.ccDistinctPoles l P, s < lam) :
    ∫ z, Real.exp (s * ccSum l P z) ∂ch.jointMeasure l =
      (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
        ∏ lam ∈ ch.ccDistinctPoles l P, (lam - s) ^ (-(ch.m * ch.ccPoleMult l P lam)) := by
  rw [(ch.mgf_ccSum l hP hs).2, ch.det_one_sub_smul_ccCovMatrix_rpow_neg_m l hP hs]

/-- Identification of `ch.ccLaw l P` with a hypoexponential distribution when the fading order
$m \in \mathbb{N}_+$ is a positive integer. -/
theorem ccLaw_eq_hypoexponential (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {m : ℕ} (hm : ch.m = m) :
    ch.ccLaw l P =
      TauCeti.Probability.hypoexponentialMeasure
        (fun p : Fin l × Fin m ↦ ch.ccEigenRecip l P p.1) := by
  let r : Fin l × Fin m → ℝ := fun p ↦ ch.ccEigenRecip l P p.1
  have hr : ∀ p, 0 < r p := fun p ↦ ch.ccEigenRecip_pos l hP p.1
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have h1 : ∀ᵐ x ∂ch.ccLaw l P, 0 ≤ x := ch.ae_nonneg_ccLaw l fun ι ↦ (hP ι).le
  have h2 : ∀ᵐ x ∂TauCeti.Probability.hypoexponentialMeasure r, 0 ≤ x := by
    rw [TauCeti.Probability.hypoexponentialMeasure_eq_map hr,
      ae_map_iff (by fun_prop) measurableSet_Ici]
    have hae : ∀ᵐ y ∂(Measure.pi fun p : Fin l × Fin m ↦ expMeasure (r p)), ∀ p, 0 < y p :=
      TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin l × Fin m ↦ (1 : ℝ)) r
    filter_upwards [hae] with y hy
    exact Finset.sum_nonneg fun p _ ↦ (hy p).le
  refine eq_of_laplace_eq h1 h2 fun n ↦ ?_
  rw [ccLaw_def, integral_map (measurable_ccSum l P).aemeasurable (by fun_prop)]
  have hhs : ∀ lam ∈ ch.ccDistinctPoles l P, -(n : ℝ) < lam := fun lam hlam ↦ by
    obtain ⟨ι, _, rfl⟩ := Finset.mem_image.mp hlam
    have hpos := ch.ccEigenRecip_pos l hP ι
    linarith
  have hleft := (ch.mgf_ccSum l hP hhs).2
  change (∫ z, Real.exp (-((n : ℝ) * ccSum l P z)) ∂ch.jointMeasure l) = _
  simp only [← neg_mul]
  rw [hleft, ch.det_one_sub_smul_ccCovMatrix_eq_prod_eigenvalues l P (-(n : ℝ))]
  have hright : (∫ x, Real.exp (-(n : ℝ) * x) ∂TauCeti.Probability.hypoexponentialMeasure r) =
      ∏ p : Fin l × Fin m, r p / (r p - -(n : ℝ)) := by
    have hmgf := TauCeti.Probability.mgf_id_hypoexponentialMeasure hr (t := -(n : ℝ))
      (fun p ↦ by have hp := hr p; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    simpa only [mgf, id_eq, Finset.prod_div_distrib] using hmgf
  rw [hright, ← Finset.univ_product_univ, Finset.prod_product, hm]
  dsimp only [r]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_eq : ∀ (k : ℕ) (f : Fin k → ℝ), (∀ i, 0 ≤ f i) →
      (∏ i : Fin k, f i) ^ (-(m : ℝ)) = ∏ i : Fin k, f i ^ (-(m : ℝ)) := fun k f hf ↦ by
    induction k with
    | zero => simp
    | succ j ihj =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
        Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
        ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
  rw [hprod_eq l (fun ι ↦ 1 - -(n : ℝ) * ch.ccEigenvalues l P ι) fun ι ↦ by
    have hnp : -(n : ℝ) * ch.ccEigenvalues l P ι ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
        (ch.ccEigenvalues_pos l hP ι).le
    linarith]
  refine Finset.prod_congr rfl fun ι _ ↦ ?_
  have hμ_pos : 0 < ch.ccEigenvalues l P ι := ch.ccEigenvalues_pos l hP ι
  have hbase_pos : 0 < 1 - -(n : ℝ) * ch.ccEigenvalues l P ι := by
    have hnp : -(n : ℝ) * ch.ccEigenvalues l P ι ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hμ_pos.le
    linarith
  rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast, ← inv_pow]
  congr 1
  simp only [ccEigenRecip]
  field_simp [hμ_pos.ne']

/-- For $l > 0$ and strictly positive round powers, `ch.ccLaw l P` has no atoms. -/
lemma nullSingletonClass_ccLaw {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) :
    NullSingletonClass (ch.ccLaw l P) := by
  refine ⟨fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | _
  · exact False.elim (lt_irrefl 0 hl)
  have _ : IsProbabilityMeasure (gammaMeasure ch.m 1) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos zero_lt_one
  let e : Fin l ≃ Fin (l - 1) ⊕ Fin 1 :=
    (Fin.castOrderIso (by omega : l = (l - 1) + 1)).toEquiv.trans finSumFinEquiv.symm
  let μ₁ : Measure ℝ := (Measure.pi fun _ : Fin (l - 1) ↦ gammaMeasure ch.m 1).map
    (fun z ↦ ∑ j : Fin (l - 1), ch.ccEigenvalues l P (e.symm (Sum.inl j)) * z j)
  let μ₀ : Measure ℝ :=
    (gammaMeasure ch.m 1).map (fun t ↦ ch.ccEigenvalues l P (e.symm (Sum.inr 0)) * t)
  have hlaw_conv : ch.ccLaw l P = μ₁ ∗ μ₀ := by
    have hm₁ : Measurable (fun z : Fin (l - 1) → ℝ ↦
        ∑ j : Fin (l - 1), ch.ccEigenvalues l P (e.symm (Sum.inl j)) * z j) := by
      fun_prop
    have hm₀ : Measurable
        (fun t : ℝ ↦ ch.ccEigenvalues l P (e.symm (Sum.inr 0)) * t) := by fun_prop
    have _ : AEMeasurable (fun z : Fin (l - 1) → ℝ ↦
        ∑ j : Fin (l - 1), ch.ccEigenvalues l P (e.symm (Sum.inl j)) * z j)
        (Measure.pi fun _ : Fin (l - 1) ↦ gammaMeasure ch.m 1) := hm₁.aemeasurable
    have _ : AEMeasurable
        (fun t : ℝ ↦ ch.ccEigenvalues l P (e.symm (Sum.inr 0)) * t)
        (gammaMeasure ch.m 1) := hm₀.aemeasurable
    have hμ₁_prob : IsProbabilityMeasure μ₁ := inferInstance
    have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
    have _ (ι : Fin l) :
        IsProbabilityMeasure ((gammaMeasure ch.m 1).map (fun t ↦ ch.ccEigenvalues l P ι * t)) := by
      have hmι : Measurable (fun t : ℝ ↦ ch.ccEigenvalues l P ι * t) := by fun_prop
      have _ : AEMeasurable (fun t : ℝ ↦ ch.ccEigenvalues l P ι * t) (gammaMeasure ch.m 1) :=
        hmι.aemeasurable
      infer_instance
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have hpi_map : ∀ (k : ℕ) (c : Fin k → ℝ),
        ((Measure.pi fun _ : Fin k ↦ gammaMeasure ch.m 1).map
          (fun z ↦ ∑ i : Fin k, c i * z i)) =
        (Measure.pi fun i : Fin k ↦ (gammaMeasure ch.m 1).map (fun t ↦ c i * t)).map
          (fun w ↦ ∑ i : Fin k, w i) := fun k c ↦ by
      have _ (i : Fin k) :
          IsProbabilityMeasure ((gammaMeasure ch.m 1).map (fun t ↦ c i * t)) := by
        have hmi : Measurable (fun t : ℝ ↦ c i * t) := by fun_prop
        have _ : AEMeasurable (fun t : ℝ ↦ c i * t) (gammaMeasure ch.m 1) := hmi.aemeasurable
        infer_instance
      have hcoord : Measurable (fun (z : Fin k → ℝ) (i : Fin k) ↦ c i * z i) :=
        Measurable.of_eval fun i ↦ (by fun_prop : Measurable fun t : ℝ ↦ c i * t).comp
          (measurable_pi_apply i)
      rw [← Measure.pi_map_pi fun i : Fin k ↦
        (by fun_prop : Measurable (fun t : ℝ ↦ c i * t)).aemeasurable,
        Measure.map_map (by fun_prop) hcoord]
      rfl
    rw [charFun_conv, ch.ccLaw_eq_map_sum_gamma l hP, hpi_map, charFun_map_sum_pi_eq_prod]
    simp only [μ₁, μ₀, hpi_map, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
    rw [Fintype.prod_equiv e
      (fun c ↦ charFun ((gammaMeasure ch.m 1).map (fun t ↦ ch.ccEigenvalues l P c * t)) u)
      (fun s ↦ charFun ((gammaMeasure ch.m 1).map
        (fun t ↦ ch.ccEigenvalues l P (e.symm s) * t)) u)
      (fun c ↦ by simp)]
    rw [Fintype.prod_sum_type, Fin.prod_univ_one]
  have hμ₀_ac : μ₀ ≪ volume := by
    have hsc : Measurable (fun t : ℝ ↦ ch.ccEigenvalues l P (e.symm (Sum.inr 0)) * t) := by fun_prop
    have hne : ch.ccEigenvalues l P (e.symm (Sum.inr 0)) ≠ 0 :=
      (ch.ccEigenvalues_pos l hP _).ne'
    have hmap_ac : (volume : Measure ℝ).map
        (fun t : ℝ ↦ ch.ccEigenvalues l P (e.symm (Sum.inr 0)) * t) ≪ volume := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
      rw [Measure.map_apply hsc hs]
      change (volume : Measure ℝ)
        ((fun t : ℝ ↦ ch.ccEigenvalues l P (e.symm (Sum.inr 0)) * t) ⁻¹' s) = 0
      rw [Real.volume_preimage_mul_left hne s, hvol, mul_zero]
    exact ((withDensity_absolutelyContinuous _ _).map hsc).trans hmap_ac
  have hcc_ac : ch.ccLaw l P ≪ volume := by
    rw [hlaw_conv]
    exact Measure.conv_absolutelyContinuous hμ₀_ac
  exact hcc_ac (measure_singleton x)

/-- Equality $p_{out,l}^{CC} = F_{Y_l}(2^R - 1)$ for $l > 0$ (Eq. (10)). -/
theorem ccOutage_eq_cdf_of_pos_rounds {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    (R : ℝ) :
    ch.ccOutage l P R = ProbabilityTheory.cdf (ch.ccLaw l P) (2 ^ R - 1) := by
  have _ := ch.nullSingletonClass_ccLaw hl hP
  rw [ch.ccOutage_eq_ccLaw_Iio l (fun ι ↦ (hP ι).le) R, cdf_eq_real,
    measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

/-- Equality $p_{out,l}^{CC} = F_{Y_l}(2^R - 1)$ for all $l \ge 0$ and $R > 0$
(Eq. (10)). -/
theorem ccOutage_eq_cdf (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) {R : ℝ} (hR : 0 < R) :
    ch.ccOutage l P R = ProbabilityTheory.cdf (ch.ccLaw l P) (2 ^ R - 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hcc0 : ch.ccLaw 0 P = Measure.dirac 0 := by
      rw [ccLaw_def]
      have hconst : ccSum 0 P = fun _ ↦ 0 := by
        ext z
        simp [ccSum_def]
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
    rw [ch.ccOutage_eq_ccLaw_Iio 0 (fun ι ↦ (hP ι).le) R, cdf_eq_real, hcc0]
    simp [measureReal_def, h2R, h2R.le]
  · exact ch.ccOutage_eq_cdf_of_pos_rounds hl hP R

end CCLaw

end NakagamiChannel

end Papers.arxiv_2209_14768

end
