module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_14768.CCLaw
public import TauCeti.Probability.Distributions.Hypoexponential.PartialFractions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Exact and Asymptotic Outage Probability of HARQ-CC

This module formalizes Theorem 2 (Eq. (11), Eq. (12)) and the inverse Laplace transform / Maclaurin
asymptotic analysis in Appendix A (Eq. (31)–(34)) of `arXiv:2209.14768v1` (`power_allocation.tex`):

1. **Exact partial-fraction / residue CDF and outage expansion (Eq. (31), Eq. (11))**: Defines the
   auxiliary derivative function $\Phi_{\kappa \varsigma}(s)$ (`NakagamiChannel.ccPoleAuxPhi`) and
   proves for positive integer fading order $m \in \mathbb{N}_+$ that `cdf (ch.ccLaw l P) y` and
   `ch.ccOutage l P R` equal the exact finite residue sum over the distinct MGF poles
   $\lambda_1, \dots, \lambda_{\mathcal K}$ and pole orders $\varsigma \in \{1, \dots, m
   q_\kappa\}$.
2. **High-SNR asymptotic outage analysis for all real $m > 0$ (Eq. (34), Eq. (12))**: Establishes
   sharp two-sided bounds on `cdf (ch.ccLaw l P) y` for
   all real $m > 0$ via the independent-Gamma spectral representation `ccLaw_eq_map_sum_gamma` and
   Beta–Gamma convolution, proves eigenvalue divergence $\mu_\iota \to \infty$ as
   $P_1, \dots, P_l \to \infty$, and deduces both the little-$o$ asymptotic expansion
   `p_{out,l}^{CC} - p_{out,l,\mathrm{asym}}^{CC} = o(\prod_\iota P_\iota^{-m})` and ratio
   convergence `p_{out,l}^{CC} / p_{out,l,\mathrm{asym}}^{CC} \to 1`.

## Main declarations

- `Papers.«arxiv-2209.14768».NakagamiChannel.ccPoleAuxPhi`: auxiliary derivative function
  $\Phi_{\kappa \varsigma}(s)$ in Theorem 2.
- `Papers.«arxiv-2209.14768».NakagamiChannel.cdf_ccLaw_eq_residue_sum`: exact CDF expansion
  (Eq. (31)) for positive integer fading order $m$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccOutage_eq_residue_sum`: exact HARQ-CC outage
  formula (Eq. (11)) for positive integer fading order $m$ (Theorem 2).
- `Papers.«arxiv-2209.14768».NakagamiChannel.ccOutageAsym`: high-SNR asymptotic HARQ-CC outage
  expression (Eq. (12)).
- `Papers.«arxiv-2209.14768».NakagamiChannel.tendsto_ccOutage_div_ccOutageAsym`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.isLittleO_ccOutage_sub_ccOutageAsym`: high-SNR
  asymptotic convergence for all real $m > 0$ (Theorem 2).

## Source correspondence

- Section 2.2, Theorem 2 (Eq. (11), Eq. (12)), and Appendix A (Eq. (31)–(34)) in
  `power_allocation.tex`; see `README.md#formalization-notes` for the $m \in \mathbb{N}_+$
  requirement in Eq. (11) and Eq. (31).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2209_14768

/-! ### Private calculus, Beta-integral, and eigenvalue-growth helpers -/

private lemma iteratedDeriv_inv_of_ne_zero :
    ∀ (d : ℕ) {x : ℝ}, x ≠ 0 →
      iteratedDeriv d (fun u : ℝ ↦ u⁻¹) x =
        (-1 : ℝ) ^ d * (d.factorial : ℝ) * x⁻¹ ^ (d + 1)
  | 0, x, _ => by simp
  | d + 1, x, hx => by
    have hev : iteratedDeriv d (fun u : ℝ ↦ u⁻¹) =ᶠ[nhds x]
        fun u : ℝ ↦ (-1 : ℝ) ^ d * (d.factorial : ℝ) * u⁻¹ ^ (d + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      exact iteratedDeriv_inv_of_ne_zero d hu
    have hderiv_inv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
    have hderiv_pow : HasDerivAt (fun u : ℝ ↦ u⁻¹ ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * x⁻¹ ^ d * (-(x ^ 2)⁻¹)) x :=
      hderiv_inv.pow (d + 1)
    have hderiv_all : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ d * (d.factorial : ℝ) * u⁻¹ ^ (d + 1))
        ((-1 : ℝ) ^ d * (d.factorial : ℝ) *
          (((d + 1 : ℕ) : ℝ) * x⁻¹ ^ d * (-(x ^ 2)⁻¹))) x :=
      hderiv_pow.const_mul _
    rw [iteratedDeriv_succ, hev.deriv_eq, hderiv_all.deriv, Nat.factorial_succ]
    have hsq : (x ^ 2)⁻¹ = x⁻¹ * x⁻¹ := by rw [← inv_pow, sq]
    rw [hsq]
    push_cast
    rw [pow_succ, pow_succ]
    ring

private lemma contDiffAt_inv_of_ne_zero {x : ℝ} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun u : ℝ ↦ u⁻¹) x :=
  (contDiffAt_id (x := x)).inv hx

private lemma real_integral_rpow_mul_sub_rpow {s t y : ℝ} (hs : 0 < s) (ht : 0 < t) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..y, x ^ (s - 1) * (y - x) ^ (t - 1)) =
      y ^ (s + t - 1) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
  have hsC : 0 < (s : ℂ).re := by simpa using hs
  have htC : 0 < (t : ℂ).re := by simpa using ht
  have hC := Complex.betaIntegral_scaled (s : ℂ) (t : ℂ) hy
  rw [Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ) hsC htC] at hC
  have hcongr : (∫ x in (0 : ℝ)..y, (x : ℂ) ^ ((s : ℂ) - 1) * ((y : ℂ) - x) ^ ((t : ℂ) - 1)) =
      ((∫ x in (0 : ℝ)..y, x ^ (s - 1) * (y - x) ^ (t - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le hy.le] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hyx0 : 0 ≤ y - x := sub_nonneg.mpr hx.2
    have h1 : ((x : ℂ) ^ ((s : ℂ) - 1)) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0]
    have h2 : (((y : ℂ) - x) ^ ((t : ℂ) - 1)) = (((y - x) ^ (t - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_cpow hyx0]
    rw [h1, h2, ← Complex.ofReal_mul]
  rw [hcongr] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  have hrhs : (((y : ℂ) ^ ((s : ℂ) + (t : ℂ) - 1)) *
      (Complex.Gamma (s : ℂ) * Complex.Gamma (t : ℂ) / Complex.Gamma ((s : ℂ) + (t : ℂ)))).re =
      y ^ (s + t - 1) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
    have hp1 : (y : ℂ) ^ ((s : ℂ) + (t : ℂ) - 1) = ((y ^ (s + t - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_cpow hy.le]
    have hg1 : Complex.Gamma (s : ℂ) = ((Real.Gamma s : ℝ) : ℂ) := Complex.Gamma_ofReal s
    have hg2 : Complex.Gamma (t : ℂ) = ((Real.Gamma t : ℝ) : ℂ) := Complex.Gamma_ofReal t
    have hg3 : Complex.Gamma ((s : ℂ) + (t : ℂ)) = ((Real.Gamma (s + t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    rw [hp1, hg1, hg2, hg3, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  exact hre.trans hrhs

private def gammaWeightedSumLaw (m : ℝ) : (l : ℕ) → (Fin l → ℝ) → Measure ℝ
  | l, μ => (Measure.pi fun _ : Fin l ↦ gammaMeasure m 1).map
      (fun z ↦ ∑ ι : Fin l, μ ι * z ι)

private lemma isProbabilityMeasure_gammaWeightedSumLaw {m : ℝ} (hm : 0 < m)
    (l : ℕ) (μ : Fin l → ℝ) :
    IsProbabilityMeasure (gammaWeightedSumLaw m l μ) := by
  have _ : IsProbabilityMeasure (gammaMeasure m 1) :=
    isProbabilityMeasure_gammaMeasure hm zero_lt_one
  have hm_meas : Measurable (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, μ ι * z ι) := by fun_prop
  have _ : AEMeasurable (fun z : Fin l → ℝ ↦ ∑ ι : Fin l, μ ι * z ι)
      (Measure.pi fun _ : Fin l ↦ gammaMeasure m 1) := hm_meas.aemeasurable
  dsimp only [gammaWeightedSumLaw]
  infer_instance

private lemma gammaWeightedSumLaw_succ {m : ℝ} (hm : 0 < m) (l : ℕ) (μ : Fin (l + 1) → ℝ) :
    gammaWeightedSumLaw m (l + 1) μ =
      ((gammaMeasure m 1).map (fun x : ℝ ↦ μ 0 * x)) ∗
        gammaWeightedSumLaw m l (fun i ↦ μ i.succ) := by
  have _ : IsProbabilityMeasure (gammaMeasure m 1) :=
    isProbabilityMeasure_gammaMeasure hm zero_lt_one
  have hm0 : Measurable (fun x : ℝ ↦ μ 0 * x) := by fun_prop
  have _ : AEMeasurable (fun x : ℝ ↦ μ 0 * x) (gammaMeasure m 1) := hm0.aemeasurable
  have _ : IsProbabilityMeasure ((gammaMeasure m 1).map (fun x : ℝ ↦ μ 0 * x)) := inferInstance
  have _ : IsProbabilityMeasure (gammaWeightedSumLaw m (l + 1) μ) :=
    isProbabilityMeasure_gammaWeightedSumLaw hm (l + 1) μ
  have _ : IsProbabilityMeasure (gammaWeightedSumLaw m l (fun i ↦ μ i.succ)) :=
    isProbabilityMeasure_gammaWeightedSumLaw hm l _
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hpi_map : ∀ (k : ℕ) (c : Fin k → ℝ),
      gammaWeightedSumLaw m k c =
      (Measure.pi fun i : Fin k ↦ (gammaMeasure m 1).map (fun t : ℝ ↦ c i * t)).map
        (fun w : Fin k → ℝ ↦ ∑ i : Fin k, w i) := fun k c ↦ by
    have _ (i : Fin k) :
        IsProbabilityMeasure ((gammaMeasure m 1).map (fun t : ℝ ↦ c i * t)) := by
      have hmi : Measurable (fun t : ℝ ↦ c i * t) := by fun_prop
      have _ : AEMeasurable (fun t : ℝ ↦ c i * t) (gammaMeasure m 1) := hmi.aemeasurable
      infer_instance
    rw [gammaWeightedSumLaw, ← Measure.pi_map_pi fun i : Fin k ↦ by fun_prop,
      Measure.map_map (by fun_prop) (Measurable.of_eval fun _ ↦ by fun_prop)]
    rfl
  rw [charFun_conv, hpi_map (l + 1) μ, hpi_map l (fun i ↦ μ i.succ),
    charFun_map_sum_pi_eq_prod, charFun_map_sum_pi_eq_prod, Fin.prod_univ_succ]
  simp only [Finset.prod_apply, Pi.mul_apply]

private lemma cdf_gammaWeightedSumLaw_bounds {m : ℝ} (hm : 0 < m) :
    ∀ (l : ℕ) (μ : Fin l → ℝ), (∀ ι, 0 < μ ι) → ∀ {y : ℝ}, 0 ≤ y →
      (∏ ι : Fin l, Real.exp (-y / μ ι)) *
          (y ^ (m * l) / (Real.Gamma (m * l + 1) * ∏ ι : Fin l, μ ι ^ m)) ≤
        ProbabilityTheory.cdf (gammaWeightedSumLaw m l μ) y ∧
      ProbabilityTheory.cdf (gammaWeightedSumLaw m l μ) y ≤
        y ^ (m * l) / (Real.Gamma (m * l + 1) * ∏ ι : Fin l, μ ι ^ m)
  | 0, μ, _, y, hy => by
    have _ : IsProbabilityMeasure (gammaMeasure m 1) :=
      isProbabilityMeasure_gammaMeasure hm zero_lt_one
    have _ : IsProbabilityMeasure (gammaWeightedSumLaw m 0 μ) :=
      isProbabilityMeasure_gammaWeightedSumLaw hm 0 μ
    have hlaw0 : gammaWeightedSumLaw m 0 μ = Measure.dirac 0 := by
      rw [gammaWeightedSumLaw]
      have hconst : (fun z : Fin 0 → ℝ ↦ ∑ ι : Fin 0, μ ι * z ι) = fun _ ↦ 0 := by
        ext z
        simp
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    rw [hlaw0, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr hy)]
    simp
  | l + 1, μ, hμ, y, hy => by
    have _ : IsProbabilityMeasure (gammaMeasure m 1) :=
      isProbabilityMeasure_gammaMeasure hm zero_lt_one
    have _ : IsProbabilityMeasure (gammaWeightedSumLaw m l (fun i ↦ μ i.succ)) :=
      isProbabilityMeasure_gammaWeightedSumLaw hm l _
    rcases hy.eq_or_lt with rfl | hy_pos
    · have _ : IsProbabilityMeasure (gammaWeightedSumLaw m (l + 1) μ) :=
        isProbabilityMeasure_gammaWeightedSumLaw hm (l + 1) μ
      have hcdf0 : ProbabilityTheory.cdf (gammaWeightedSumLaw m (l + 1) μ) 0 = 0 := by
        rw [gammaWeightedSumLaw_succ hm l μ, Measure.cdf_conv]
        have hmeas_zero : MeasurableSet
            {x : ℝ | ProbabilityTheory.cdf (gammaWeightedSumLaw m l (fun i ↦ μ i.succ))
              (0 - x) = 0} :=
          measurableSet_eq_fun
            ((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id))
            measurable_const
        have hae : (fun x : ℝ ↦ ProbabilityTheory.cdf (gammaWeightedSumLaw m l (fun i ↦ μ i.succ))
              (0 - x)) =ᵐ[(gammaMeasure m 1).map (fun x : ℝ ↦ μ 0 * x)] fun _ ↦ (0 : ℝ) := by
          rw [Filter.EventuallyEq, ae_map_iff (by fun_prop) hmeas_zero]
          filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
          have hneg : 0 - μ 0 * t < 0 := by
            have : 0 < μ 0 * t := mul_pos (hμ 0) ht
            linarith
          rw [cdf_eq_real, measureReal_def]
          dsimp only [gammaWeightedSumLaw]
          rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
          have hnull : (Measure.pi fun _ : Fin l ↦ gammaMeasure m 1)
              ((fun z : Fin l → ℝ ↦ ∑ i : Fin l, μ i.succ * z i) ⁻¹'
                Set.Iic (0 - μ 0 * t)) = 0 := by
            rw [measure_eq_zero_iff_ae_notMem]
            filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure
              (fun _ : Fin l ↦ m) (fun _ : Fin l ↦ (1 : ℝ))] with z hz hmem
            simp only [Set.mem_preimage, Set.mem_Iic] at hmem
            have hsum_nn : 0 ≤ ∑ i : Fin l, μ i.succ * z i :=
              Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i.succ).le (hz i).le
            linarith
          rw [hnull, ENNReal.toReal_zero]
        rw [integral_congr_ae hae, integral_zero]
      have hml_pos : m * ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hcdf0, Real.zero_rpow hml_pos, zero_div, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · let ν_tail := gammaWeightedSumLaw m l (fun i ↦ μ i.succ)
      have hmap_eq : (gammaMeasure m 1).map (fun x : ℝ ↦ μ 0 * x) =
          gammaMeasure m (μ 0)⁻¹ := by
        simpa [one_div] using
          TauCeti.Probability.gammaMeasure_map_const_mul (a := m) (r := 1) (c := μ 0) (hμ 0)
      have _ : IsProbabilityMeasure (gammaMeasure m (μ 0)⁻¹) :=
        isProbabilityMeasure_gammaMeasure hm (inv_pos.mpr (hμ 0))
      have hcdf_meas : Measurable (fun x : ℝ ↦ ProbabilityTheory.cdf ν_tail (y - x)) :=
        (monotone_cdf ν_tail).measurable.comp (measurable_const.sub measurable_id)
      rw [gammaWeightedSumLaw_succ hm l μ, hmap_eq, Measure.cdf_conv,
        TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm (inv_pos.mpr (hμ 0))]
      simp only [smul_eq_mul]
      have hsplit : (∫ x in Set.Ioi (0 : ℝ),
            ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
              ProbabilityTheory.cdf ν_tail (y - x)) =
          ∫ x in Set.Ioc (0 : ℝ) y,
            ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
              ProbabilityTheory.cdf ν_tail (y - x) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hy_pos.le,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi ?_ ?_]
        · have hzero : Set.EqOn
              (fun x : ℝ ↦ ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) *
                Real.exp (-((μ 0)⁻¹ * x))) * ProbabilityTheory.cdf ν_tail (y - x))
              0 (Set.Ioi y) := fun x (hx : y < x) ↦ by
            have hneg : y - x < 0 := sub_neg.mpr hx
            have hcdf0 : ProbabilityTheory.cdf ν_tail (y - x) = 0 := by
              rw [cdf_eq_real, measureReal_def]
              dsimp only [ν_tail, gammaWeightedSumLaw]
              rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
              have hnull : (Measure.pi fun _ : Fin l ↦ gammaMeasure m 1)
                  ((fun z : Fin l → ℝ ↦ ∑ i : Fin l, μ i.succ * z i) ⁻¹' Set.Iic (y - x)) = 0 := by
                rw [measure_eq_zero_iff_ae_notMem]
                filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure
                  (fun _ : Fin l ↦ m) (fun _ : Fin l ↦ (1 : ℝ))] with z hz hmem
                simp only [Set.mem_preimage, Set.mem_Iic] at hmem
                have hsum_nn : 0 ≤ ∑ i : Fin l, μ i.succ * z i :=
                  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i.succ).le (hz i).le
                linarith
              rw [hnull, ENNReal.toReal_zero]
            simp [hcdf0]
          rw [setIntegral_congr_fun measurableSet_Ioi hzero]
          simp only [Pi.zero_apply, integral_zero, add_zero]
        · have hmul : Integrable
              (fun x : ℝ ↦ ProbabilityTheory.cdf ν_tail (y - x) *
                ProbabilityTheory.gammaPDFReal m (μ 0)⁻¹ x)
              (volume.restrict (Set.Ioc 0 y)) :=
            ((TauCeti.Probability.integrable_gammaPDFReal hm
              (inv_pos.mpr (hμ 0))).integrableOn.mono_set Set.Ioc_subset_Ioi_self).bdd_mul
            hcdf_meas.aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
              exact cdf_le_one _ _)
          refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
          simp [ProbabilityTheory.gammaPDFReal, hx.1.le]
          ring
        · have hmul : Integrable
              (fun x : ℝ ↦ ProbabilityTheory.cdf ν_tail (y - x) *
                ProbabilityTheory.gammaPDFReal m (μ 0)⁻¹ x)
              (volume.restrict (Set.Ioi y)) :=
            ((TauCeti.Probability.integrable_gammaPDFReal hm
              (inv_pos.mpr (hμ 0))).integrableOn.mono_set (Set.Ioi_subset_Ioi hy_pos.le)).bdd_mul
            hcdf_meas.aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
              exact cdf_le_one _ _)
          refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
          simp [ProbabilityTheory.gammaPDFReal, (hy_pos.trans hx).le]
          ring
      rw [hsplit]
      let C_tail : ℝ := Real.Gamma (m * l + 1) * ∏ i : Fin l, μ i.succ ^ m
      have hC_tail_pos : 0 < C_tail :=
        mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hμ i.succ) _)
      let K_up : ℝ := ((μ 0)⁻¹ ^ m / Real.Gamma m) / C_tail
      have hK_up_nonneg : 0 ≤ K_up :=
        div_nonneg (div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (hμ 0).le) _)
          (Real.Gamma_pos_of_pos hm).le) hC_tail_pos.le
      have hint_beta : IntervalIntegrable (fun x : ℝ ↦ x ^ (m - 1) * (y - x) ^ (m * l))
          volume 0 y := by
        have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (m - 1)) volume 0 y :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h2 : ContinuousOn (fun x : ℝ ↦ (y - x) ^ (m * l)) (Set.uIcc 0 y) := by
          refine ContinuousOn.rpow_const (by fun_prop) fun x _ ↦ Or.inr (by positivity)
        exact h1.mul_continuousOn h2
      have hbeta_val : (∫ x in Set.Ioc (0 : ℝ) y, x ^ (m - 1) * (y - x) ^ (m * l)) =
          y ^ (m * ((l + 1 : ℕ) : ℝ)) *
            (Real.Gamma m * Real.Gamma (m * l + 1) / Real.Gamma (m * ((l + 1 : ℕ) : ℝ) + 1)) := by
        rw [← intervalIntegral.integral_of_le hy_pos.le]
        have hsub : (m * (l : ℝ) + 1) - 1 = m * (l : ℝ) := by ring
        have hadd : m + (m * (l : ℝ) + 1) - 1 = m * ((l + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        have hadd' : m + (m * (l : ℝ) + 1) = m * ((l + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        have h := real_integral_rpow_mul_sub_rpow hm (by positivity : 0 < m * l + 1) hy_pos
        rw [hsub, hadd, hadd'] at h
        exact h
      have hK_mul_beta : K_up * (y ^ (m * ((l + 1 : ℕ) : ℝ)) *
            (Real.Gamma m * Real.Gamma (m * l + 1) / Real.Gamma (m * ((l + 1 : ℕ) : ℝ) + 1))) =
          y ^ (m * ((l + 1 : ℕ) : ℝ)) /
            (Real.Gamma (m * ((l + 1 : ℕ) : ℝ) + 1) * ∏ ι : Fin (l + 1), μ ι ^ m) := by
        simp only [K_up, C_tail]
        rw [Fin.prod_univ_succ, Real.inv_rpow (hμ 0).le]
        have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
        have hGml : Real.Gamma (m * l + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hGml1 : Real.Gamma (m * ((l + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hμ0 : μ 0 ^ m ≠ 0 := (Real.rpow_pos_of_pos (hμ 0) _).ne'
        have hprod : (∏ i : Fin l, μ i.succ ^ m) ≠ 0 :=
          (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hμ i.succ) _).ne'
        field_simp
      have hint_lhs : IntegrableOn
          (fun x : ℝ ↦ ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
            ProbabilityTheory.cdf ν_tail (y - x)) (Set.Ioc 0 y) := by
        have hmul : Integrable
            (fun x : ℝ ↦ ProbabilityTheory.cdf ν_tail (y - x) *
              ProbabilityTheory.gammaPDFReal m (μ 0)⁻¹ x)
            (volume.restrict (Set.Ioc 0 y)) :=
          ((TauCeti.Probability.integrable_gammaPDFReal hm
            (inv_pos.mpr (hμ 0))).integrableOn.mono_set Set.Ioc_subset_Ioi_self).bdd_mul
          hcdf_meas.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
            exact cdf_le_one _ _)
        refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
        simp [ProbabilityTheory.gammaPDFReal, hx.1.le]
        ring
      constructor
      · let E_all : ℝ := ∏ ι : Fin (l + 1), Real.exp (-y / μ ι)
        have hE_all_nonneg : 0 ≤ E_all := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hlow_int :
            (∫ x in Set.Ioc (0 : ℝ) y,
              (E_all * K_up) * (x ^ (m - 1) * (y - x) ^ (m * l))) ≤
            ∫ x in Set.Ioc (0 : ℝ) y,
              ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
                ProbabilityTheory.cdf ν_tail (y - x) := by
          refine setIntegral_mono_on (hint_beta.const_mul (E_all * K_up)).1
            hint_lhs measurableSet_Ioc fun x hx ↦ ?_
          have hyx : 0 ≤ y - x := sub_nonneg.mpr hx.2
          have ih_low := (cdf_gammaWeightedSumLaw_bounds hm l (fun i ↦ μ i.succ)
            (fun i ↦ hμ i.succ) hyx).1
          have hexp0 : Real.exp (-y / μ 0) ≤ Real.exp (-((μ 0)⁻¹ * x)) := by
            rw [Real.exp_le_exp, neg_div, inv_mul_eq_div]
            exact neg_le_neg (div_le_div_of_nonneg_right hx.2 (hμ 0).le)
          have hexp_tail : (∏ i : Fin l, Real.exp (-y / μ i.succ)) ≤
              ∏ i : Fin l, Real.exp (-(y - x) / μ i.succ) := by
            have hprod_mono : ∀ (k : ℕ) (f g : Fin k → ℝ),
                (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
                (∏ i : Fin k, f i) ≤ ∏ i : Fin k, g i := fun k f g hf hfg ↦ by
              induction k with
              | zero => simp
              | succ j ihj =>
                rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
                exact mul_le_mul (hfg 0) (ihj (fun i ↦ f i.succ) (fun i ↦ g i.succ)
                  (fun i ↦ hf i.succ) (fun i ↦ hfg i.succ))
                  (Finset.prod_nonneg fun i _ ↦ hf i.succ) (le_trans (hf 0) (hfg 0))
            refine hprod_mono l _ _ (fun _ ↦ (Real.exp_pos _).le) fun i ↦ ?_
            rw [Real.exp_le_exp, neg_div, neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_right (sub_le_self y hx.1.le) (hμ i.succ).le)
          have hE_le : E_all ≤ Real.exp (-((μ 0)⁻¹ * x)) *
              ∏ i : Fin l, Real.exp (-(y - x) / μ i.succ) := by
            simp only [E_all, Fin.prod_univ_succ]
            exact mul_le_mul hexp0 hexp_tail
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
          have hfac_nonneg : 0 ≤ ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1)) *
              ((y - x) ^ (m * l) / C_tail) :=
            mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (hμ 0).le) _)
              (Real.Gamma_pos_of_pos hm).le) (Real.rpow_nonneg hx.1.le _))
              (div_nonneg (Real.rpow_nonneg hyx _) hC_tail_pos.le)
          have hpre_nonneg : 0 ≤ (μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) *
              Real.exp (-((μ 0)⁻¹ * x)) :=
            mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (hμ 0).le) _)
              (Real.Gamma_pos_of_pos hm).le) (Real.rpow_nonneg hx.1.le _)) (Real.exp_pos _).le
          calc (E_all * K_up) * (x ^ (m - 1) * (y - x) ^ (m * l))
              = E_all * (((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1)) *
                  ((y - x) ^ (m * l) / C_tail)) := by
                simp only [K_up]
                ring
            _ ≤ (Real.exp (-((μ 0)⁻¹ * x)) * ∏ i : Fin l, Real.exp (-(y - x) / μ i.succ)) *
                  (((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1)) *
                    ((y - x) ^ (m * l) / C_tail)) :=
                mul_le_mul_of_nonneg_right hE_le hfac_nonneg
            _ = ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
                  ((∏ i : Fin l, Real.exp (-(y - x) / μ i.succ)) *
                    ((y - x) ^ (m * l) / C_tail)) := by ring
            _ ≤ ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
                  ProbabilityTheory.cdf ν_tail (y - x) :=
                mul_le_mul_of_nonneg_left ih_low hpre_nonneg
        rw [integral_const_mul, hbeta_val] at hlow_int
        have hreas : (E_all * K_up) * (y ^ (m * ((l + 1 : ℕ) : ℝ)) *
              (Real.Gamma m * Real.Gamma (m * l + 1) /
                Real.Gamma (m * ((l + 1 : ℕ) : ℝ) + 1))) =
            E_all * (K_up * (y ^ (m * ((l + 1 : ℕ) : ℝ)) *
              (Real.Gamma m * Real.Gamma (m * l + 1) /
                Real.Gamma (m * ((l + 1 : ℕ) : ℝ) + 1)))) := by
          ring
        rw [hreas, hK_mul_beta] at hlow_int
        exact hlow_int
      · have hup_int :
            (∫ x in Set.Ioc (0 : ℝ) y,
              ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
                ProbabilityTheory.cdf ν_tail (y - x)) ≤
            ∫ x in Set.Ioc (0 : ℝ) y, K_up * (x ^ (m - 1) * (y - x) ^ (m * l)) := by
          refine setIntegral_mono_on hint_lhs (hint_beta.const_mul K_up).1
            measurableSet_Ioc fun x hx ↦ ?_
          have hyx : 0 ≤ y - x := sub_nonneg.mpr hx.2
          have ih_up := (cdf_gammaWeightedSumLaw_bounds hm l (fun i ↦ μ i.succ)
            (fun i ↦ hμ i.succ) hyx).2
          have hexp1 : Real.exp (-((μ 0)⁻¹ * x)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (hμ 0).le) hx.1.le))
          have hbase_nn : 0 ≤ (μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) :=
            mul_nonneg (div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (hμ 0).le) _)
              (Real.Gamma_pos_of_pos hm).le) (Real.rpow_nonneg hx.1.le _)
          calc ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-((μ 0)⁻¹ * x))) *
                ProbabilityTheory.cdf ν_tail (y - x)
              ≤ ((μ 0)⁻¹ ^ m / Real.Gamma m * x ^ (m - 1) * 1) *
                  ((y - x) ^ (m * l) / C_tail) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hbase_nn) ih_up
                  (cdf_nonneg _ _) (mul_nonneg hbase_nn zero_le_one)
            _ = K_up * (x ^ (m - 1) * (y - x) ^ (m * l)) := by
                simp only [K_up]
                ring
        rw [integral_const_mul, hbeta_val, hK_mul_beta] at hup_int
        exact hup_int

namespace NakagamiChannel

/-! ### Exact partial-fraction / residue series for integer fading order (Theorem 2) -/

section CCOutage

variable (ch : NakagamiChannel)

/-- Auxiliary higher-order derivative function $\Phi_{\kappa \varsigma}(s)$ in Theorem 2
(Eq. (11), Eq. (31)):
$$\Phi_{\kappa \varsigma}(s) = \frac{d^{\varsigma - 1}}{ds^{\varsigma - 1}}
\left(s^{-1} \prod_{\tau \in \mathrm{ccDistinctPoles}\setminus\{\lambda\}}
(s + \tau)^{-m q_\tau}\right).$$ -/
def ccPoleAuxPhi (l : ℕ) (P : Fin l → ℝ) (lam : ℝ) (varsigma : ℕ) (s : ℝ) : ℝ :=
  iteratedDeriv (varsigma - 1)
    (fun u : ℝ ↦ u⁻¹ * ∏ tau ∈ (ch.ccDistinctPoles l P).erase lam,
      (u + tau) ^ (-(ch.m * ch.ccPoleMult l P tau))) s

/-- Definitional equality for `NakagamiChannel.ccPoleAuxPhi`. -/
lemma ccPoleAuxPhi_def (l : ℕ) (P : Fin l → ℝ) (lam : ℝ) (varsigma : ℕ) (s : ℝ) :
    ch.ccPoleAuxPhi l P lam varsigma s =
      iteratedDeriv (varsigma - 1)
        (fun u : ℝ ↦ u⁻¹ * ∏ tau ∈ (ch.ccDistinctPoles l P).erase lam,
          (u + tau) ^ (-(ch.m * ch.ccPoleMult l P tau))) s := rfl

private lemma prod_rpow_neg_m_eq_rpow_neg_m (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) :
    (∏ ι : Fin l, ch.ccEigenvalues l P ι ^ ch.m)⁻¹ =
      ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m := by
  have hμ : ∀ ι, 0 < ch.ccEigenvalues l P ι := ch.ccEigenvalues_pos l hP
  have hprod_eq : (∏ ι : Fin l, ch.ccEigenvalues l P ι ^ ch.m) =
      (ch.ccCovMatrix l P).det ^ ch.m := by
    rw [(ch.isHermitian_ccCovMatrix l P).det_eq_prod_eigenvalues]
    have hpow_prod : ∀ (k : ℕ) (f : Fin k → ℝ), (∀ i, 0 ≤ f i) →
        (∏ i : Fin k, f i ^ ch.m) = (∏ i : Fin k, f i) ^ ch.m := fun k f hf ↦ by
      induction k with
      | zero => simp
      | succ j ihj =>
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
          Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
          ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    exact hpow_prod l _ fun ι ↦ (hμ ι).le
  rw [hprod_eq, ← Real.rpow_neg (ch.posDef_ccCovMatrix l hP).det_pos.le,
    ch.det_ccCovMatrix_rpow_neg_m l hP]

private lemma prod_ccEigenRecip_natCast (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {m : ℕ} (hm : ch.m = m) :
    (∏ p : Fin l × Fin m, ch.ccEigenRecip l P p.1) =
      ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m := by
  rw [← Finset.univ_product_univ, Finset.prod_product]
  have hinner : ∀ ι : Fin l, (∏ _a : Fin m, ch.ccEigenRecip l P ι) =
      (ch.ccEigenvalues l P ι ^ ch.m)⁻¹ := fun ι ↦ by
    rw [ccEigenRecip_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm,
      Real.rpow_natCast, inv_pow]
  simp_rw [hinner]
  rw [Finset.prod_inv_distrib]
  exact ch.prod_rpow_neg_m_eq_rpow_neg_m l hP

private lemma prod_other_poles_natCast (l : ℕ) (P : Fin l → ℝ) (lam : ℝ) (m : ℕ) (u : ℝ) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin m ↦ ch.ccEigenRecip l P p.1 ≠ lam),
        (u + ch.ccEigenRecip l P p.1)) =
      ∏ tau ∈ (ch.ccDistinctPoles l P).erase lam,
        (u + tau) ^ (m * ch.ccPoleMult l P tau) := by
  have hfilter_eq :
      Finset.univ.filter (fun p : Fin l × Fin m ↦ ch.ccEigenRecip l P p.1 ≠ lam) =
      (Finset.univ.filter (fun ι : Fin l ↦ ch.ccEigenRecip l P ι ≠ lam)) ×ˢ Finset.univ := by
    ext ⟨ι, a⟩
    simp
  rw [hfilter_eq, Finset.prod_product]
  have hinner : ∀ ι ∈ Finset.univ.filter (fun ι : Fin l ↦ ch.ccEigenRecip l P ι ≠ lam),
      (∏ _a : Fin m, (u + ch.ccEigenRecip l P ι)) = (u + ch.ccEigenRecip l P ι) ^ m :=
    fun _ _ ↦ by simp
  rw [Finset.prod_congr rfl hinner]
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun ι : Fin l ↦ ch.ccEigenRecip l P ι ≠ lam))
    (t := (ch.ccDistinctPoles l P).erase lam)
    (g := ch.ccEigenRecip l P)
    (fun ι hι ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hι).2, Finset.mem_image_of_mem _ (Finset.mem_univ ι)⟩)
    (fun ι ↦ (u + ch.ccEigenRecip l P ι) ^ m)
  rw [← hfib]
  refine Finset.prod_congr rfl fun tau htau ↦ ?_
  have htau_ne : tau ≠ lam := (Finset.mem_erase.mp htau).1
  have hsub_filter :
      (Finset.univ.filter (fun ι : Fin l ↦ ch.ccEigenRecip l P ι ≠ lam)).filter
        (fun ι ↦ ch.ccEigenRecip l P ι = tau) =
      Finset.univ.filter (fun ι : Fin l ↦ ch.ccEigenRecip l P ι = tau) := by
    ext ι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ htau_ne, h⟩⟩
  rw [Finset.prod_congr rfl (fun ι hι ↦ by rw [(Finset.mem_filter.mp hι).2]),
    Finset.prod_const, hsub_filter, ← pow_mul, ccPoleMult_def]

/-- Exact partial-fraction / residue series expansion for the CDF `cdf (ch.ccLaw l P) y` when
the fading order $m \in \mathbb{N}_+$ is a positive integer (Eq. (31) in Appendix A). -/
theorem cdf_ccLaw_eq_residue_sum {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {m : ℕ} (hm : ch.m = m) {y : ℝ} (hy : 0 ≤ y) :
    ProbabilityTheory.cdf (ch.ccLaw l P) y =
      1 + (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
        ∑ lam ∈ ch.ccDistinctPoles l P,
          ∑ varsigma ∈ Finset.Icc 1 (m * ch.ccPoleMult l P lam),
            (ch.ccPoleAuxPhi l P lam varsigma (-lam) /
              (((m * ch.ccPoleMult l P lam - varsigma).factorial : ℝ) *
                ((varsigma - 1).factorial : ℝ))) *
              y ^ (m * ch.ccPoleMult l P lam - varsigma) * Real.exp (-lam * y) := by
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := hm ▸ ch.m_pos
    exact Nat.cast_pos.mp this
  have _ : Nonempty (Fin l × Fin m) := ⟨⟨⟨0, hl⟩, ⟨0, hm_pos⟩⟩⟩
  let r : Fin l × Fin m → ℝ := fun p ↦ ch.ccEigenRecip l P p.1
  have hr : ∀ p, 0 < r p := fun p ↦ ch.ccEigenRecip_pos l hP p.1
  rw [ch.ccLaw_eq_hypoexponential l hP hm,
    TauCeti.Probability.cdf_hypoexponentialMeasure_eq hr hy, sub_eq_add_neg,
    ← neg_one_mul]
  congr 1
  have himg : Finset.univ.image r = ch.ccDistinctPoles l P := by
    ext lam
    rw [ccDistinctPoles_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, r]
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
    · rintro ⟨ι, rfl⟩; exact ⟨⟨ι, ⟨0, hm_pos⟩⟩, rfl⟩
  have hcard : ∀ lam : ℝ,
      (Finset.univ.filter (fun p : Fin l × Fin m ↦ r p = lam)).card =
        m * ch.ccPoleMult l P lam := by
    intro lam
    have hfilt : (Finset.univ.filter (fun p : Fin l × Fin m ↦ r p = lam)) =
        (Finset.univ.filter (fun ι : Fin l ↦ ch.ccEigenRecip l P ι = lam)) ×ˢ Finset.univ := by
      ext ⟨ι, a⟩
      simp [r]
    rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rfl
  rw [himg]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := ch.ccDistinctPoles_pos l hP hlam
  rw [hcard lam]
  set M : ℕ := m * ch.ccPoleMult l P lam
  let g : ℝ → ℝ := fun u ↦ ∏ tau ∈ (ch.ccDistinctPoles l P).erase lam,
    ((u + tau) ^ (m * ch.ccPoleMult l P tau))⁻¹
  have hg_smooth : ContDiffAt ℝ ⊤ g (-lam) := by
    dsimp only [g]
    suffices hsub : ∀ s : Finset ℝ, s ⊆ (ch.ccDistinctPoles l P).erase lam →
        ContDiffAt ℝ ⊤ (fun u : ℝ ↦ ∏ tau ∈ s,
          ((u + tau) ^ (m * ch.ccPoleMult l P tau))⁻¹) (-lam) from
      hsub _ (Finset.Subset.refl _)
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simpa using contDiffAt_const
    · intro tau s' htau_not_mem ih hs
      have htau_mem : tau ∈ (ch.ccDistinctPoles l P).erase lam :=
        hs (Finset.mem_insert_self tau s')
      have htau_ne : tau ≠ lam := (Finset.mem_erase.mp htau_mem).1
      have hne : -lam + tau ≠ 0 := by
        intro h0
        exact htau_ne (by linarith)
      have hfac : ContDiffAt ℝ ⊤
          (fun u : ℝ ↦ ((u + tau) ^ (m * ch.ccPoleMult l P tau))⁻¹) (-lam) :=
        (((contDiffAt_id (𝕜 := ℝ)).add contDiffAt_const).pow _).inv (pow_ne_zero _ hne)
      simpa only [Finset.prod_insert htau_not_mem] using
        hfac.mul (ih (Finset.Subset.trans (Finset.subset_insert tau s') hs))
  have hcoeff_eq : ∀ k ∈ Finset.Icc 1 M,
      TauCeti.Probability.hypoexponentialCoeff r lam k =
        (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
          (iteratedDeriv (M - k) g (-lam) / ((M - k).factorial : ℝ)) := by
    intro k _
    rw [TauCeti.Probability.hypoexponentialCoeff_def, hcard lam]
    have hfun_eq : (fun z : ℝ ↦ (∏ p : Fin l × Fin m, r p) /
          ∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin m ↦ r p ≠ lam), (z + r p)) =
        fun z : ℝ ↦ (ch.m ^ (ch.m * l) * ch.corrFactor l /
          ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) * g z := by
      ext z
      rw [ch.prod_ccEigenRecip_natCast l hP hm, ch.prod_other_poles_natCast l P lam m z,
        div_eq_mul_inv]
      simp only [g, Finset.prod_inv_distrib]
    rw [hfun_eq, iteratedDeriv_const_mul_field]
    ring
  have hphi_eq : ∀ varsigma ∈ Finset.Icc 1 M,
      ch.ccPoleAuxPhi l P lam varsigma (-lam) =
        ∑ j ∈ Finset.range varsigma,
          ((varsigma - 1).choose j : ℝ) *
            ((-1 : ℝ) ^ (varsigma - 1 - j) * ((varsigma - 1 - j).factorial : ℝ) *
              (-lam)⁻¹ ^ (varsigma - j)) *
            iteratedDeriv j g (-lam) := by
    intro varsigma hvars
    have hv1 : 1 ≤ varsigma := (Finset.mem_Icc.mp hvars).1
    have hfn_eq : (fun u : ℝ ↦ u⁻¹ * ∏ tau ∈ (ch.ccDistinctPoles l P).erase lam,
          (u + tau) ^ (-(ch.m * ch.ccPoleMult l P tau))) =
        g * (fun u : ℝ ↦ u⁻¹) := by
      ext u
      simp only [Pi.mul_apply, g]
      rw [mul_comm u⁻¹]
      congr 1
      refine Finset.prod_congr rfl fun tau _ ↦ ?_
      have hcast : -(ch.m * ch.ccPoleMult l P tau) =
          ((-(m * ch.ccPoleMult l P tau) : ℤ) : ℝ) := by
        push_cast [hm]
        ring
      rw [hcast, Real.rpow_intCast, zpow_neg, ← Nat.cast_mul, zpow_natCast]
    rw [ccPoleAuxPhi_def, hfn_eq,
      iteratedDeriv_mul (hg_smooth.of_le le_top)
        (contDiffAt_inv_of_ne_zero (neg_ne_zero.mpr hlam_pos.ne') _)]
    have hsub1 : varsigma - 1 + 1 = varsigma := Nat.sub_add_cancel hv1
    rw [hsub1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < varsigma := Finset.mem_range.mp hj
    have hsub2 : varsigma - 1 - j + 1 = varsigma - j := by omega
    rw [iteratedDeriv_inv_of_ne_zero (varsigma - 1 - j) (neg_ne_zero.mpr hlam_pos.ne'), hsub2]
    ring
  have hinner_sum :
      (∑ varsigma ∈ Finset.Icc 1 M,
        (ch.ccPoleAuxPhi l P lam varsigma (-lam) /
          (((M - varsigma).factorial : ℝ) * ((varsigma - 1).factorial : ℝ))) *
          y ^ (M - varsigma) * Real.exp (-lam * y)) =
      -∑ k ∈ Finset.Icc 1 M,
        (iteratedDeriv (M - k) g (-lam) / ((M - k).factorial : ℝ) / lam ^ k) *
          Real.exp (-(lam * y)) * ∑ r' ∈ Finset.range k, (lam * y) ^ r' / (r'.factorial : ℝ) := by
    let T : ℕ → ℕ → ℝ := fun varsigma j ↦
      -(iteratedDeriv j g (-lam) / (j.factorial : ℝ)) *
        (y ^ (M - varsigma) / (((M - varsigma).factorial : ℝ) * lam ^ (varsigma - j))) *
        Real.exp (-lam * y)
    have hterm_rewrite : ∀ varsigma ∈ Finset.Icc 1 M,
        (ch.ccPoleAuxPhi l P lam varsigma (-lam) /
          (((M - varsigma).factorial : ℝ) * ((varsigma - 1).factorial : ℝ))) *
          y ^ (M - varsigma) * Real.exp (-lam * y) =
        ∑ j ∈ Finset.range varsigma, T varsigma j := by
      intro varsigma hvars
      have hv1 : 1 ≤ varsigma := (Finset.mem_Icc.mp hvars).1
      rw [hphi_eq varsigma hvars, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ varsigma - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have hchoose : ((varsigma - 1).choose j : ℝ) * ((varsigma - 1 - j).factorial : ℝ) /
          ((varsigma - 1).factorial : ℝ) = (j.factorial : ℝ)⁻¹ := by
        have hc := Nat.choose_mul_factorial_mul_factorial hj_le
        have hcR : ((varsigma - 1).choose j : ℝ) * (j.factorial : ℝ) *
            ((varsigma - 1 - j).factorial : ℝ) = ((varsigma - 1).factorial : ℝ) := by
          exact_mod_cast hc
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hvf : ((varsigma - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        linarith
      have hsign : (-1 : ℝ) ^ (varsigma - 1 - j) * (-lam)⁻¹ ^ (varsigma - j) =
          -(lam ^ (varsigma - j))⁻¹ := by
        have hsub : varsigma - j = (varsigma - 1 - j) + 1 := by omega
        have heven : (-1 : ℝ) ^ (varsigma - 1 - j) * (-1 : ℝ) ^ (varsigma - 1 - j) = 1 := by
          rw [← pow_add, ← two_mul]
          exact Even.neg_one_pow (even_two_mul _)
        rw [hsub, pow_succ, inv_neg]
        calc (-1 : ℝ) ^ (varsigma - 1 - j) * ((-lam⁻¹) ^ (varsigma - 1 - j) * -lam⁻¹)
            = ((-1 : ℝ) ^ (varsigma - 1 - j) * (-1 : ℝ) ^ (varsigma - 1 - j)) *
                (-((lam⁻¹) ^ (varsigma - 1 - j) * lam⁻¹)) := by
              rw [neg_pow]
              ring
          _ = 1 * (-(lam⁻¹) ^ (varsigma - 1 - j + 1)) := by rw [heven, ← pow_succ]
          _ = -(lam ^ (varsigma - 1 - j + 1))⁻¹ := by rw [one_mul, inv_pow]
      simp only [T]
      have hMv : ((M - varsigma).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hlam_pow : lam ^ (varsigma - j) ≠ 0 := pow_ne_zero _ hlam_pos.ne'
      have h1 : (((varsigma - 1).choose j : ℝ) *
            ((-1 : ℝ) ^ (varsigma - 1 - j) * ((varsigma - 1 - j).factorial : ℝ) *
              (-lam)⁻¹ ^ (varsigma - j)) * iteratedDeriv j g (-lam)) /
            (((M - varsigma).factorial : ℝ) * ((varsigma - 1).factorial : ℝ)) =
          (((varsigma - 1).choose j : ℝ) * ((varsigma - 1 - j).factorial : ℝ) /
            ((varsigma - 1).factorial : ℝ)) *
            ((-1 : ℝ) ^ (varsigma - 1 - j) * (-lam)⁻¹ ^ (varsigma - j)) *
            (iteratedDeriv j g (-lam) / ((M - varsigma).factorial : ℝ)) := by
        field_simp
      rw [h1, hchoose, hsign]
      field_simp
    rw [Finset.sum_congr rfl hterm_rewrite, Finset.sum_sigma']
    have hrhs_sigma :
        (-∑ k ∈ Finset.Icc 1 M,
          (iteratedDeriv (M - k) g (-lam) / ((M - k).factorial : ℝ) / lam ^ k) *
            Real.exp (-(lam * y)) *
            ∑ r' ∈ Finset.range k, (lam * y) ^ r' / (r'.factorial : ℝ)) =
        ∑ q ∈ (Finset.Icc 1 M).sigma (fun k ↦ Finset.range k),
          T (M - q.2) (M - q.1) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ⟨k, r'⟩ hq ↦ ?_
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
      have hsub1 : M - (M - r') = r' := by omega
      have hsub2 : (M - r') - (M - k) = k - r' := by omega
      simp only [T, hsub1, hsub2]
      have hpow_lam : lam ^ k = lam ^ (k - r') * lam ^ r' := by
        rw [← pow_add, Nat.sub_add_cancel hq.2.le]
      have hlam_kr : lam ^ (k - r') ≠ 0 := pow_ne_zero _ hlam_pos.ne'
      have hlam_r : lam ^ r' ≠ 0 := pow_ne_zero _ hlam_pos.ne'
      have hrf : (r'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r')
      have hMkf : ((M - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [mul_pow, hpow_lam]
      field_simp
    rw [hrhs_sigma]
    refine Finset.sum_bij (fun p _ ↦ ⟨M - p.2, M - p.1⟩)
      (fun p hp ↦ ?_) (fun a ha b hb h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      omega
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at ha hb
      simp only [Sigma.mk.inj_iff, heq_iff_eq] at h
      rcases a with ⟨v₁, j₁⟩
      rcases b with ⟨v₂, j₂⟩
      dsimp at ha hb h
      have hfst : M - j₁ = M - j₂ := h.1
      have hsnd : M - v₁ = M - v₂ := h.2
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · dsimp; omega
      · dsimp; omega
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
      refine ⟨⟨M - q.2, M - q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        omega
      · refine Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
      have hv : M - (M - p.1) = p.1 := by omega
      have hj : M - (M - p.2) = p.2 := by omega
      rw [hv, hj]
  have hlhs_rew :
      (∑ k ∈ Finset.Icc 1 M, ∑ r' ∈ Finset.range k,
        (-1 : ℝ) * (TauCeti.Probability.hypoexponentialCoeff r lam k / lam ^ k *
          Real.exp (-(lam * y)) * ((lam * y) ^ r' / (r'.factorial : ℝ)))) =
      (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
        (-∑ k ∈ Finset.Icc 1 M,
          (iteratedDeriv (M - k) g (-lam) / ((M - k).factorial : ℝ) / lam ^ k) *
            Real.exp (-(lam * y)) *
            ∑ r' ∈ Finset.range k, (lam * y) ^ r' / (r'.factorial : ℝ)) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.mul_sum, hcoeff_eq k hk]
    simp_rw [← Finset.mul_sum]
    ring
  rw [hlhs_rew, ← hinner_sum, Finset.mul_sum]

/-- Exact closed-form outage probability $p_{out,l}^{CC}$ for HARQ-CC when the fading order
$m \in \mathbb{N}_+$ is a positive integer (Theorem 2, Eq. (11)). -/
theorem ccOutage_eq_residue_sum {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {m : ℕ} (hm : ch.m = m) {R : ℝ} (hR : 0 < R) :
    ch.ccOutage l P R =
      1 + (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
        ∑ lam ∈ ch.ccDistinctPoles l P,
          ∑ varsigma ∈ Finset.Icc 1 (m * ch.ccPoleMult l P lam),
            (ch.ccPoleAuxPhi l P lam varsigma (-lam) /
              (((m * ch.ccPoleMult l P lam - varsigma).factorial : ℝ) *
                ((varsigma - 1).factorial : ℝ))) *
              (2 ^ R - 1) ^ (m * ch.ccPoleMult l P lam - varsigma) *
              Real.exp (-lam * (2 ^ R - 1)) := by
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR.le)
  rw [ch.ccOutage_eq_cdf l hP hR, ch.cdf_ccLaw_eq_residue_sum hl hP hm h2R]

/-! ### High-SNR asymptotic outage analysis for all real $m > 0$ (Theorem 2) -/

/-- High-SNR asymptotic outage probability of HARQ-CC (Eq. (12)):
$$\frac{m^{ml} \ell(l, \rho) (2^R - 1)^{ml}}{\Gamma(ml + 1)
\prod_{\iota=1}^l \Omega_\iota^m P_\iota^m}.$$ -/
def ccOutageAsym (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
    (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)

/-- Definitional equality for `NakagamiChannel.ccOutageAsym`. -/
lemma ccOutageAsym_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.ccOutageAsym l P R =
      ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := rfl

private lemma cdf_ccLaw_bounds (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {y : ℝ} (hy : 0 ≤ y) :
    (∏ ι : Fin l, Real.exp (-y / ch.ccEigenvalues l P ι)) *
        ((ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
          (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)) ≤
      ProbabilityTheory.cdf (ch.ccLaw l P) y ∧
    ProbabilityTheory.cdf (ch.ccLaw l P) y ≤
      (ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := by
  have hlaw : ch.ccLaw l P = gammaWeightedSumLaw ch.m l (ch.ccEigenvalues l P) :=
    ch.ccLaw_eq_map_sum_gamma l hP
  have hlead :
      y ^ (ch.m * l) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.ccEigenvalues l P ι ^ ch.m) =
      (ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ch.prod_rpow_neg_m_eq_rpow_neg_m l hP]
    ring
  rw [hlaw, ← hlead]
  exact cdf_gammaWeightedSumLaw_bounds ch.m_pos l (ch.ccEigenvalues l P)
    (ch.ccEigenvalues_pos l hP) hy

private lemma ccEigenvalues_ge_min_round (l : ℕ) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι) (ι : Fin l) :
    (Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩) fun j : Fin l ↦ 1 - ch.rhoSq j) *
      (Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩) fun j : Fin l ↦ ch.omega j * P j / ch.m) ≤
    ch.ccEigenvalues l P ι := by
  let c : ℝ := Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩) fun j : Fin l ↦ 1 - ch.rhoSq j
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ ch.one_sub_rhoSq_pos j
  change c * (Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩)
    fun j : Fin l ↦ ch.omega j * P j / ch.m) ≤ ch.ccEigenvalues l P ι
  let hH := ch.isHermitian_ccCovMatrix l P
  let v : Fin l → ℝ := fun j ↦ hH.eigenvectorBasis ι j
  have hv_norm : ∑ j : Fin l, v j ^ 2 = 1 := by
    have horth := hH.eigenvectorBasis.orthonormal.1 ι
    rw [EuclideanSpace.norm_eq] at horth
    simp only [Real.norm_eq_abs, sq_abs] at horth
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) horth
    simpa [v, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsq
  have heig : ch.ccEigenvalues l P ι =
      star v ⬝ᵥ (ch.ccCovMatrix l P) *ᵥ v := by
    have hmul : (ch.ccCovMatrix l P) *ᵥ v = ch.ccEigenvalues l P ι • v :=
      hH.mulVec_eigenvectorBasis ι
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hvv : star v ⬝ᵥ v = 1 := by
      simpa [dotProduct, star_trivial, sq] using hv_norm
    rw [hvv, mul_one]
  let w : Fin l → ℝ := fun j ↦ Real.sqrt (ch.omega j * P j / ch.m) * v j
  have hquad : star v ⬝ᵥ (ch.ccCovMatrix l P) *ᵥ v =
      star w ⬝ᵥ (ch.corrMatrix l) *ᵥ w := by
    have hw_eq : (ch.ccMatrixSqrt l P) *ᵥ v = w := by
      ext i
      simp [ccMatrixSqrt_def, Matrix.mulVec_diagonal, w]
    rw [ccCovMatrix_def, ← Matrix.mulVec_mulVec, hw_eq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ccMatrixSqrt_def,
      Matrix.diagonal_transpose, ← ccMatrixSqrt_def, star_trivial, star_trivial, hw_eq]
  rw [heig, hquad, ch.corrMatrix_eq_diagonal_add_vecMulVec l, Matrix.add_mulVec, dotProduct_add]
  have hdiag : c * (Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩)
      fun j : Fin l ↦ ch.omega j * P j / ch.m) ≤
      star w ⬝ᵥ (Matrix.diagonal fun j : Fin l ↦ 1 - ch.rhoSq j) *ᵥ w := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial, w]
    let pmin : ℝ := Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩)
      fun j : Fin l ↦ ch.omega j * P j / ch.m
    have hpmin_pos : 0 < pmin :=
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ div_pos (mul_pos (ch.omega_pos j) (hP j)) ch.m_pos
    calc c * pmin
        = (c * pmin) * ∑ j : Fin l, v j ^ 2 := by rw [hv_norm, mul_one]
      _ = ∑ j : Fin l, (c * pmin) * v j ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin l,
            (Real.sqrt (ch.omega j * P j / ch.m) * v j) *
              ((1 - ch.rhoSq j) * (Real.sqrt (ch.omega j * P j / ch.m) * v j)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsq : Real.sqrt (ch.omega j * P j / ch.m) ^ 2 = ch.omega j * P j / ch.m :=
            Real.sq_sqrt (div_nonneg (mul_nonneg (ch.omega_pos j).le (hP j).le) ch.m_pos.le)
          have hrew : (Real.sqrt (ch.omega j * P j / ch.m) * v j) *
              ((1 - ch.rhoSq j) * (Real.sqrt (ch.omega j * P j / ch.m) * v j)) =
              ((1 - ch.rhoSq j) * (ch.omega j * P j / ch.m)) * v j ^ 2 := by
            calc (Real.sqrt (ch.omega j * P j / ch.m) * v j) *
                  ((1 - ch.rhoSq j) * (Real.sqrt (ch.omega j * P j / ch.m) * v j))
                = (1 - ch.rhoSq j) * (Real.sqrt (ch.omega j * P j / ch.m) ^ 2) * v j ^ 2 := by ring
              _ = ((1 - ch.rhoSq j) * (ch.omega j * P j / ch.m)) * v j ^ 2 := by rw [hsq]
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ j))
            (Finset.inf'_le _ (Finset.mem_univ j)) hpmin_pos.le (ch.one_sub_rhoSq_pos j).le
  have hrank : 0 ≤ star w ⬝ᵥ
      Matrix.vecMulVec (fun j : Fin l ↦ ch.rhoPow j) (fun j : Fin l ↦ ch.rhoPow j) *ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial]
    have hsum : (∑ i : Fin l, w i * ∑ j : Fin l, ch.rhoPow i * ch.rhoPow j * w j) =
        (∑ i : Fin l, ch.rhoPow i * w i) ^ 2 := by
      calc (∑ i : Fin l, w i * ∑ j : Fin l, ch.rhoPow i * ch.rhoPow j * w j)
          = ∑ i : Fin l, ∑ j : Fin l, (ch.rhoPow i * w i) * (ch.rhoPow j * w j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin l, ch.rhoPow i * w i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum]
    exact sq_nonneg _
  linarith

private lemma tendsto_ccEigenvalues_atTop (l : ℕ) (ι : Fin l) :
    Filter.Tendsto (fun P : Fin l → ℝ ↦ ch.ccEigenvalues l P ι)
      (Filter.pi fun _ ↦ Filter.atTop) Filter.atTop := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  let c : ℝ := Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩) fun j : Fin l ↦ 1 - ch.rhoSq j
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun j _ ↦ ch.one_sub_rhoSq_pos j
  let g : (Fin l → ℝ) → ℝ := fun P ↦
    c * Finset.univ.inf' (⟨ι, Finset.mem_univ ι⟩) fun j : Fin l ↦ ch.omega j * P j / ch.m
  have hg_top : Filter.Tendsto g F Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop hc_pos ?_
    rw [Filter.tendsto_atTop]
    intro b
    have hj : ∀ j : Fin l, ∀ᶠ P in F, b ≤ ch.omega j * P j / ch.m := by
      intro j
      have hPj : Filter.Tendsto (fun P : Fin l → ℝ ↦ P j) F Filter.atTop :=
        Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) j
      have hscale : Filter.Tendsto (fun P : Fin l → ℝ ↦ ch.omega j * P j / ch.m) F Filter.atTop :=
        (hPj.const_mul_atTop (ch.omega_pos j)).atTop_div_const ch.m_pos
      exact hscale.eventually_ge_atTop b
    filter_upwards [Filter.eventually_all.mpr hj] with P hP
    exact (Finset.le_inf'_iff (⟨ι, Finset.mem_univ ι⟩)
      (fun j : Fin l ↦ ch.omega j * P j / ch.m)).mpr fun j _ ↦ hP j
  have hP_pos : ∀ᶠ P in F, ∀ j : Fin l, 0 < P j :=
    Filter.eventually_all.mpr fun j ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) j).eventually_gt_atTop 0
  refine Filter.tendsto_atTop_mono' F ?_ hg_top
  filter_upwards [hP_pos] with P hP
  exact ch.ccEigenvalues_ge_min_round l hP ι

/-- High-SNR Maclaurin / little-$o$ error estimate for `cdf (ch.ccLaw l P) y`
(Eq. (34) in Appendix A), valid for all real fading orders $m > 0$. -/
theorem isLittleO_cdf_ccLaw_sub (l : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (fun P : Fin l → ℝ ↦
      ProbabilityTheory.cdf (ch.ccLaw l P) y -
        (ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
          (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m))
      =o[Filter.pi fun _ ↦ Filter.atTop] fun P ↦ ∏ ι : Fin l, P ι ^ (-ch.m) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  let K : ℝ := ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l) /
    (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m)
  have hK_nonneg : 0 ≤ K := by
    refine div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ch.m_pos.le _)
      (ch.corrFactor_pos l).le) (Real.rpow_nonneg hy _)) ?_
    exact mul_nonneg
      (Real.Gamma_pos_of_pos
        (add_pos_of_nonneg_of_pos (mul_nonneg ch.m_pos.le (Nat.cast_nonneg l)) zero_lt_one)).le
      (Finset.prod_nonneg fun ι _ ↦ Real.rpow_nonneg (ch.omega_pos ι).le _)
  let eps : (Fin l → ℝ) → ℝ := fun P ↦
    K * (1 - ∏ ι : Fin l, Real.exp (-y / ch.ccEigenvalues l P ι))
  have heps_tendsto : Filter.Tendsto eps F (nhds 0) := by
    have hfac : ∀ ι : Fin l,
        Filter.Tendsto (fun P ↦ Real.exp (-y / ch.ccEigenvalues l P ι)) F (nhds 1) := by
      intro ι
      have hdiv : Filter.Tendsto (fun P ↦ -y / ch.ccEigenvalues l P ι) F (nhds 0) :=
        tendsto_const_nhds.div_atTop (ch.tendsto_ccEigenvalues_atTop l ι)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
    have hprod : Filter.Tendsto
        (fun P ↦ ∏ ι : Fin l, Real.exp (-y / ch.ccEigenvalues l P ι)) F (nhds 1) := by
      simpa using tendsto_finsetProd Finset.univ fun ι _ ↦ hfac ι
    simpa [eps] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod).const_mul K
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have heps_le : ∀ᶠ P in F, eps P ≤ c := heps_tendsto.eventually (Iic_mem_nhds hc)
  filter_upwards [hP_pos, heps_le] with P hP heps
  have hlead_eq :
      (ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) =
      K * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
    have hprod_eq : (∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) =
        (∏ ι : Fin l, ch.omega ι ^ ch.m) * (∏ ι : Fin l, P ι ^ (-ch.m))⁻¹ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      congr 1
      refine Finset.prod_congr rfl fun ι _ ↦ ?_
      rw [Real.rpow_neg (hP ι).le, inv_inv]
    rw [hprod_eq]
    have hPneg_ne : (∏ ι : Fin l, P ι ^ (-ch.m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).ne'
    simp only [K]
    field_simp [hPneg_ne]
  obtain ⟨hlow, hupp⟩ := ch.cdf_ccLaw_bounds l hP hy
  have hdiff_le :
      |ProbabilityTheory.cdf (ch.ccLaw l P) y - K * (∏ ι : Fin l, P ι ^ (-ch.m))| ≤
        eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
    rw [← hlead_eq]
    have h1 : -(K * (∏ ι : Fin l, P ι ^ (-ch.m)) *
          (1 - ∏ ι : Fin l, Real.exp (-y / ch.ccEigenvalues l P ι))) ≤
        ProbabilityTheory.cdf (ch.ccLaw l P) y -
          (ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
            (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := by
      rw [hlead_eq] at hlow ⊢
      linarith
    have h2 : ProbabilityTheory.cdf (ch.ccLaw l P) y -
          (ch.m ^ (ch.m * l) * ch.corrFactor l * y ^ (ch.m * l)) /
            (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) ≤
        eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
      have hpos_prod : 0 ≤ eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
        refine mul_nonneg (mul_nonneg hK_nonneg ?_)
          (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le)
        have hle1 : (∏ ι : Fin l, Real.exp (-y / ch.ccEigenvalues l P ι)) ≤ 1 := by
          have hprod_le : ∀ (k : ℕ) (f : Fin k → ℝ),
              (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → (∏ i : Fin k, f i) ≤ 1 := fun k f hf h1 ↦ by
            induction k with
            | zero => simp
            | succ j ihj =>
              rw [Fin.prod_univ_succ]
              have htail_nn : 0 ≤ ∏ i : Fin j, f i.succ := Finset.prod_nonneg fun i _ ↦ hf i.succ
              have htail_le := ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i ↦ h1 i.succ)
              calc f 0 * ∏ i : Fin j, f i.succ ≤ 1 * 1 :=
                    mul_le_mul (h1 0) htail_le htail_nn zero_le_one
                _ = 1 := mul_one 1
          refine hprod_le l _ (fun _ ↦ (Real.exp_pos _).le) fun ι ↦ ?_
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy)
            (ch.ccEigenvalues_pos l hP ι).le)
        linarith
      linarith
    have heq_eps : K * (∏ ι : Fin l, P ι ^ (-ch.m)) *
        (1 - ∏ ι : Fin l, Real.exp (-y / ch.ccEigenvalues l P ι)) =
        eps P * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
      simp only [eps]
      ring
    rw [heq_eps] at h1
    exact abs_le.mpr ⟨h1, h2⟩
  rw [← hlead_eq] at hdiff_le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le)]
  exact hdiff_le.trans (mul_le_mul_of_nonneg_right heps
    (Finset.prod_nonneg fun ι _ ↦ (Real.rpow_pos_of_pos (hP ι) _).le))

/-- High-SNR little-$o$ error estimate between `ccOutage` and `ccOutageAsym`
(Eq. (12) in Theorem 2), valid for all real fading orders $m > 0$. -/
theorem isLittleO_ccOutage_sub_ccOutageAsym (l : ℕ) (R : ℝ) (hR : 0 < R) :
    (fun P : Fin l → ℝ ↦ ch.ccOutage l P R - ch.ccOutageAsym l P R)
      =o[Filter.pi fun _ ↦ Filter.atTop] fun P ↦ ∏ ι : Fin l, P ι ^ (-ch.m) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR.le)
  have hbase := ch.isLittleO_cdf_ccLaw_sub l h2R
  refine hbase.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hP_pos] with P hP
  rw [ch.ccOutage_eq_cdf l hP hR, ccOutageAsym_def]

/-- High-SNR ratio convergence of the HARQ-CC outage probability to `ccOutageAsym`
(Eq. (12) in Theorem 2), valid for all real fading orders $m > 0$. -/
theorem tendsto_ccOutage_div_ccOutageAsym (l : ℕ) (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun P : Fin l → ℝ ↦ ch.ccOutage l P R / ch.ccOutageAsym l P R)
      (Filter.pi fun _ ↦ Filter.atTop) (nhds 1) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hlower_tendsto : Filter.Tendsto
      (fun P ↦ ∏ ι : Fin l, Real.exp (-((2 ^ R - 1) / ch.ccEigenvalues l P ι))) F (nhds 1) := by
    have hfac : ∀ ι : Fin l,
        Filter.Tendsto (fun P ↦ Real.exp (-((2 ^ R - 1) / ch.ccEigenvalues l P ι))) F (nhds 1) := by
      intro ι
      have hdiv : Filter.Tendsto (fun P ↦ -((2 ^ R - 1) / ch.ccEigenvalues l P ι)) F (nhds 0) := by
        simpa only [neg_zero] using
          (tendsto_const_nhds (x := (2 : ℝ) ^ R - 1).div_atTop
            (ch.tendsto_ccEigenvalues_atTop l ι)).neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
    simpa using tendsto_finsetProd Finset.univ fun ι _ ↦ hfac ι
  have hasym_pos : ∀ P : Fin l → ℝ, (∀ ι : Fin l, 0 < P ι) → 0 < ch.ccOutageAsym l P R := by
    intro P hP
    rw [ccOutageAsym_def]
    exact div_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos ch.m_pos _) (ch.corrFactor_pos l))
        (Real.rpow_pos_of_pos h2R _))
      (mul_pos (Real.Gamma_pos_of_pos
          (add_pos_of_nonneg_of_pos (mul_nonneg ch.m_pos.le (Nat.cast_nonneg l)) zero_lt_one))
        (Finset.prod_pos fun ι _ ↦
          mul_pos (Real.rpow_pos_of_pos (ch.omega_pos ι) _) (Real.rpow_pos_of_pos (hP ι) _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hP_pos] with P hP
    rw [ch.ccOutage_eq_cdf l hP hR, le_div_iff₀' (hasym_pos P hP), ccOutageAsym_def]
    have hlow := (ch.cdf_ccLaw_bounds l hP h2R.le).1
    simpa only [neg_div, mul_comm, mul_left_comm, mul_assoc] using hlow
  · filter_upwards [hP_pos] with P hP
    rw [ch.ccOutage_eq_cdf l hP hR, div_le_one (hasym_pos P hP), ccOutageAsym_def]
    exact (ch.cdf_ccLaw_bounds l hP h2R.le).2

end CCOutage

end NakagamiChannel

end Papers.arxiv_2209_14768

end
