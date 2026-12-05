module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08184.Defs
public import Papers.arxiv_2203_08184.ChannelGainAnalysis
public import PaperLib.Probability.Distributions.OrderStatistic.QuantileLimit

import PaperLib.Probability.Distributions.OrderStatistic.QuantileApproximation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Channel Gain Analysis ($N \to \infty$) (`arXiv:2203.08184v1`)

This module formalizes Section IV-C ("Channel Gain Analysis when $N \to \infty$",
`TAMS.tex:785–811`, eqs. `N_infty_1`–`N_infty_5`) and Appendix C (`TAMS.tex:1013–1029`) of
Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno
Clerckx, and Lajos Hanzo, *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift
Matrices* (`arXiv:2203.08184v1`).

## Main declarations

* Conventional diagonal RIS $N \to \infty$ limit (`N_infty_1`):
  `tendsto_avgDiagChannelGain_div_sq`, `tendsto_normalized_avgDiagChannelGain`,
  `tendsto_normalized_avgDiagChannelGain_rayleigh`.
* Finite-$N$ Cauchy-Schwarz upper bound (`N_infty_3`):
  `avgNonDiagChannelGain_le_los_upperBound`, `normalized_avgNonDiagChannelGain_le_one`.
* Exact proposed non-diagonal RIS $N \to \infty$ quantile inner-product limit (sharp repair of
  `N_infty_2`, `N_infty_4`, `N_infty_5`):
  `asymptoticNonDiagNormGain`, `asymptoticNonDiagNormGain_def`, `asymptoticNonDiagNormGain_nonneg`,
  `asymptoticNonDiagNormGain_le_one`, `tendsto_avgNonDiagChannelGain_div_sq`,
  `tendsto_normalized_avgNonDiagChannelGain`.
* Equal Rician factors $\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = \kappa$ (`N_infty_2` holds):
  `asymptoticNonDiagNormGain_self`, `tendsto_avgNonDiagChannelGain_div_sq_self`,
  `tendsto_normalized_avgNonDiagChannelGain_self`.
* Distinct Rician factors $\kappa_{\mathbf{g}} \neq \kappa_{\mathbf{h}}$ (`N_infty_2` / `N_infty_4`
  discrepancy): `ricianAmplitudeMeasure_ne_of_ne`, `asymptoticNonDiagNormGain_lt_one_of_ne`,
  `asymptoticNonDiagNormGain_eq_one_iff`,
  `not_tendsto_normalized_avgNonDiagChannelGain_one_of_ne`,
  `not_tendsto_normalized_avgNonDiagChannelGain_one_zero_one`.
* Asymptotic dominance and unconditional non-vacuity witness:
  `asymptotic_diag_le_nonDiag`, `asymptotic_diag_lt_nonDiag_rayleigh`,
  `asymptoticChannelGain_nonVacuity_witness`.

## Formalization Notes

* In `TAMS.tex:791–798` (`N_infty_2`) and `TAMS.tex:1013–1029` (Appendix C, `N_infty_4`–
  `N_infty_5`), the paper claims that as $N \to \infty$ the normalized non-diagonal RIS channel gain
  converges to $1$ for all Rician factors $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$, arguing
  in (`N_infty_4`) that $a_{(i)} = b_{(i)} = F_{a_i}^{-1}(i/N) = F_{b_i}^{-1}(i/N)$ so that the
  Cauchy-Schwarz inequality (`N_infty_3`) becomes an equality. That step only holds when the
  marginal laws coincide ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}}$): for general
  $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$, the exact limit of the normalized gain is
  $\left(\int_0^1 F_{\kappa_{\mathbf{g}}}^{-1}(u) F_{\kappa_{\mathbf{h}}}^{-1}(u)\,\mathrm{d}u
  \right)^2$ (`asymptoticNonDiagNormGain`), which equals $1$ if and only if
  $\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}}$ (`asymptoticNonDiagNormGain_eq_one_iff`) and is
  strictly less than $1$ whenever $\kappa_{\mathbf{g}} \neq \kappa_{\mathbf{h}}$
  (`not_tendsto_normalized_avgNonDiagChannelGain_one_of_ne`).
-/

public section

namespace Papers.arxiv_2203_08184

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ### 1. Conventional RIS $N \to \infty$ Limit (`N_infty_1`) -/

/-- Exact $N \to \infty$ quadratic scaling limit (`N_infty_1`) of the conventional diagonal RIS
average channel gain $\mathfrak{g}_{\mathrm{diag}} / N^2$ for $\kappa_{\mathbf{g}},
\kappa_{\mathbf{h}} \ge 0$. -/
theorem tendsto_avgDiagChannelGain_div_sq (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    Tendsto (fun N : ℕ ↦ avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h / (N : ℝ) ^ 2) atTop
      (𝓝 (ϱ_t * ϱ_r *
        (Real.pi ^ 2 / 16 *
          (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
            ((κ_g + 1) * (κ_h + 1)))))) := by
  let c : ℝ :=
    Real.pi ^ 2 / 16 *
      (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
        ((κ_g + 1) * (κ_h + 1)))
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim :
      Tendsto (fun N : ℕ ↦ ϱ_t * ϱ_r * ((N : ℝ)⁻¹ + (1 - (N : ℝ)⁻¹) * c)) atTop
        (𝓝 (ϱ_t * ϱ_r * c)) := by
    have h1 := (hinv.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hinv).mul_const c)).const_mul
      (ϱ_t * ϱ_r)
    simpa [zero_add, sub_zero, one_mul] using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgDiagChannelGain_eq N ϱ_t ϱ_r hκg hκh]
  change ϱ_t * ϱ_r * ((N : ℝ)⁻¹ + (1 - (N : ℝ)⁻¹) * c) =
    ϱ_t * ϱ_r * ((N : ℝ) + Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1) *
      (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
        ((κ_g + 1) * (κ_h + 1)))) / (N : ℝ) ^ 2
  dsimp only [c]
  field_simp [hNR]

/-- Normalized asymptotic channel gain (`N_infty_1`) of the conventional diagonal RIS for
$\varrho_t, \varrho_r > 0$ and $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$. -/
theorem tendsto_normalized_avgDiagChannelGain {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    Tendsto
      (fun N : ℕ ↦ normalizedChannelGain N ϱ_t ϱ_r (avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h))
      atTop
      (𝓝 (Real.pi ^ 2 / 16 *
        (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
          ((κ_g + 1) * (κ_h + 1))))) := by
  have hϱ : ϱ_t * ϱ_r ≠ 0 := (mul_pos hϱt hϱr).ne'
  have hdiv := (tendsto_avgDiagChannelGain_div_sq ϱ_t ϱ_r hκg hκh).div_const (ϱ_t * ϱ_r)
  rw [mul_div_cancel_left₀ _ hϱ] at hdiv
  refine hdiv.congr fun N ↦ ?_
  rw [normalizedChannelGain_def]
  ring

/-- Rayleigh specialization ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = 0$) of the normalized
conventional diagonal RIS asymptotic channel gain: the limit equals $\pi^2 / 16$. -/
theorem tendsto_normalized_avgDiagChannelGain_rayleigh {ϱ_t ϱ_r : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) :
    Tendsto
      (fun N : ℕ ↦ normalizedChannelGain N ϱ_t ϱ_r (avgDiagChannelGain N ϱ_t ϱ_r 0 0))
      atTop (𝓝 (Real.pi ^ 2 / 16)) := by
  have h := tendsto_normalized_avgDiagChannelGain hϱt hϱr le_rfl le_rfl
  simpa only [neg_zero, Real.laguerreHalf_zero, one_pow, mul_one, zero_add, div_one] using h

/-! ### 2. Finite-$N$ Cauchy-Schwarz Bound (`N_infty_3`) -/

private lemma integrable_eval_pi_rician_sq {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N) :
    Integrable (fun a : Fin N → ℝ ↦ a i ^ 2)
      (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ) i
  have hint_map : Integrable (fun x : ℝ ↦ x ^ 2)
      ((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact (memLp_id_two_ricianAmplitudeMeasure hκ).integrable_sq
  exact hint_map.comp_aemeasurable hmp.measurable.aemeasurable

private lemma integrable_sum_sq_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2)
      (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi_rician_sq hκ i

private lemma integral_sum_sq_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ a : Fin N → ℝ, (∑ i : Fin N, a i ^ 2)
      ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) = (N : ℝ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  rw [integral_finsetSum _ fun i _ ↦ integrable_eval_pi_rician_sq hκ i]
  have hev (i : Fin N) :
      ∫ a : Fin N → ℝ, a i ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) = 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ) i
    exact (integral_map hmp.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm.trans
      (by rw [hmp.map_eq, integral_sq_ricianAmplitudeMeasure hκ])
  simp only [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Finite-$N$ Cauchy-Schwarz upper bound (`N_infty_3`) on the proposed non-diagonal RIS average
channel gain: $\mathfrak{g}_{\mathrm{nond}} \le \varrho_t \varrho_r N^2$ for all $N \ge 0$,
$\varrho_t, \varrho_r \ge 0$, and $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$. -/
theorem avgNonDiagChannelGain_le_los_upperBound (N : ℕ) {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 ≤ ϱ_t) (hϱr : 0 ≤ ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h ≤ ϱ_t * ϱ_r * (N : ℝ) ^ 2 := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
  let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
  rw [avgNonDiagChannelGain_def, ricianAmplitudePairMeasure_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hϱt hϱr)
  have hpt :
      ∀ p : (Fin N → ℝ) × (Fin N → ℝ),
        (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2 ≤
          (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2) := fun p ↦ by
    calc (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2 ≤
          (∑ i : Fin N, TauCeti.orderStatistic i p.1 ^ 2) *
            (∑ i : Fin N, TauCeti.orderStatistic i p.2 ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2) := by
          rw [sum_comp_orderStatistic N (fun x : ℝ ↦ x ^ 2) p.1,
            sum_comp_orderStatistic N (fun x : ℝ ↦ x ^ 2) p.2]
  have hL_int :
      Integrable
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
          (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2)
        (μ_g.prod μ_h) := by
    refine (integrable_sum_sq_pi_rician hκg).mul_prod (integrable_sum_sq_pi_rician hκh) |>.mono'
      ?_ (.of_forall fun p ↦ ?_)
    · exact ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((TauCeti.measurable_orderStatistic i).comp measurable_fst).mul
          ((TauCeti.measurable_orderStatistic i).comp measurable_snd)).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt p
  have hR_int :
      Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2)) (μ_g.prod μ_h) :=
    (integrable_sum_sq_pi_rician hκg).mul_prod (integrable_sum_sq_pi_rician hκh)
  refine (integral_mono hL_int hR_int hpt).trans_eq ?_
  rw [integral_prod_mul (μ := μ_g) (ν := μ_h)
      (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2)
      (fun b : Fin N → ℝ ↦ ∑ i : Fin N, b i ^ 2),
    integral_sum_sq_pi_rician hκg, integral_sum_sq_pi_rician hκh, sq]

/-- For all $N \ge 0$, $\varrho_t, \varrho_r \ge 0$, and $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}}
\ge 0$, the normalized non-diagonal RIS channel gain is bounded above by $1$. -/
theorem normalized_avgNonDiagChannelGain_le_one (N : ℕ) {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 ≤ ϱ_t) (hϱr : 0 ≤ ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    normalizedChannelGain N ϱ_t ϱ_r (avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h) ≤ 1 := by
  rw [normalizedChannelGain_def]
  exact div_le_one_of_le₀ (avgNonDiagChannelGain_le_los_upperBound N hϱt hϱr hκg hκh)
    (by positivity)

/-! ### 3. Exact Proposed RIS $N \to \infty$ Limit (Sharp Repair of `N_infty_2`, `N_infty_4`,
`N_infty_5`) -/

/-- Exact asymptotic normalized channel gain of the proposed non-diagonal RIS as $N \to \infty$:
$$\left(\int_0^1 F_{\kappa_{\mathbf{g}}}^{-1}(u)\,F_{\kappa_{\mathbf{h}}}^{-1}(u)\,\mathrm{d}u
\right)^2.$$ -/
noncomputable def asymptoticNonDiagNormGain (κ_g κ_h : ℝ) : ℝ :=
  (∫ u in Set.Ioo (0 : ℝ) 1,
    (ricianAmplitudeMeasure κ_g).quantile u * (ricianAmplitudeMeasure κ_h).quantile u) ^ 2

theorem asymptoticNonDiagNormGain_def (κ_g κ_h : ℝ) :
    asymptoticNonDiagNormGain κ_g κ_h =
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (ricianAmplitudeMeasure κ_g).quantile u * (ricianAmplitudeMeasure κ_h).quantile u) ^ 2 := by
  rfl

theorem asymptoticNonDiagNormGain_nonneg (κ_g κ_h : ℝ) :
    0 ≤ asymptoticNonDiagNormGain κ_g κ_h :=
  sq_nonneg _

private lemma integral_sq_quantile_rician {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (ricianAmplitudeMeasure κ).quantile u ^ 2 = 1 := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  have hmp := (ricianAmplitudeMeasure κ).measurePreserving_quantile
  have heq :
      ∫ u in Set.Ioo (0 : ℝ) 1, (ricianAmplitudeMeasure κ).quantile u ^ 2 =
        ∫ x, x ^ 2 ∂ricianAmplitudeMeasure κ := by
    rw [← integral_map hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hmp.map_eq]
  exact heq.trans (integral_sq_ricianAmplitudeMeasure hκ)

private lemma sq_integral_mul_Ioo_le_mul {φ ψ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hψ : MemLp ψ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (∫ u in Set.Ioo (0 : ℝ) 1, φ u * ψ u) ^ 2 ≤
      (∫ u in Set.Ioo (0 : ℝ) 1, φ u ^ 2) * (∫ u in Set.Ioo (0 : ℝ) 1, ψ u ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let A : ℝ := ∫ u, φ u ^ 2 ∂ν
  let B : ℝ := ∫ u, ψ u ^ 2 ∂ν
  let C : ℝ := ∫ u, φ u * ψ u ∂ν
  have hA_int : Integrable (fun u ↦ φ u ^ 2) ν := hφ.integrable_sq
  have hB_int : Integrable (fun u ↦ ψ u ^ 2) ν := hψ.integrable_sq
  have hC_int : Integrable (fun u ↦ φ u * ψ u) ν := hφ.integrable_mul hψ
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hnn : 0 ≤ ∫ u, (t * φ u - ψ u) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : (fun u ↦ (t * φ u - ψ u) ^ 2) =
        fun u ↦ (t ^ 2 * φ u ^ 2 - 2 * t * (φ u * ψ u)) + ψ u ^ 2 := by ext u; ring
    have h1 : Integrable (fun u ↦ t ^ 2 * φ u ^ 2 - 2 * t * (φ u * ψ u)) ν :=
      (hA_int.const_mul (t ^ 2)).sub (hC_int.const_mul (2 * t))
    rw [hsub, integral_add h1 hB_int,
      integral_sub (hA_int.const_mul (t ^ 2)) (hC_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hAz : A = 0
  · by_cases hCz : C = 0
    · change C ^ 2 ≤ A * B; rw [hCz, hAz]; norm_num
    · exfalso
      have hq := hquad ((B + 1) / (2 * C))
      rw [hAz, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
  · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
    have hq := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp; ring
    rw [hsimp, le_div_iff₀ hAp, zero_mul] at hq
    linarith

/-- For all $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$, the exact asymptotic normalized gain
satisfies `asymptoticNonDiagNormGain κ_g κ_h ≤ 1`. -/
theorem asymptoticNonDiagNormGain_le_one {κ_g κ_h : ℝ} (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    asymptoticNonDiagNormGain κ_g κ_h ≤ 1 := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  rw [asymptoticNonDiagNormGain_def]
  have hcs := sq_integral_mul_Ioo_le_mul
    (memLp_quantile_Ioo (memLp_id_two_ricianAmplitudeMeasure hκg))
    (memLp_quantile_Ioo (memLp_id_two_ricianAmplitudeMeasure hκh))
  rwa [integral_sq_quantile_rician hκg, integral_sq_quantile_rician hκh, mul_one] at hcs

/-- Exact $N \to \infty$ limit of $\mathfrak{g}_{\mathrm{nond}} / N^2$ for all
$\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$. -/
theorem tendsto_avgNonDiagChannelGain_div_sq (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    Tendsto (fun N : ℕ ↦ avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h / (N : ℝ) ^ 2) atTop
      (𝓝 (ϱ_t * ϱ_r * asymptoticNonDiagNormGain κ_g κ_h)) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  have hlim :=
    (ProbabilityTheory.tendsto_integral_sq_orderStatistic_inner_prod
      (memLp_id_two_ricianAmplitudeMeasure hκg)
      (memLp_id_two_ricianAmplitudeMeasure hκh)).const_mul (ϱ_t * ϱ_r)
  rw [← asymptoticNonDiagNormGain_def] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgNonDiagChannelGain_def, ricianAmplitudePairMeasure_def]
  have hpull :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          ((N : ℝ)⁻¹ *
            ∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2
          ∂((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g).prod
            (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h))) =
        ((N : ℝ)⁻¹) ^ 2 *
          ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
            (∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2
            ∂((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g).prod
              (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [mul_pow]
  rw [hpull]
  field_simp [hNR]

/-- Exact $N \to \infty$ limit of the normalized non-diagonal RIS channel gain for
$\varrho_t, \varrho_r > 0$ and $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$. -/
theorem tendsto_normalized_avgNonDiagChannelGain {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    Tendsto
      (fun N : ℕ ↦ normalizedChannelGain N ϱ_t ϱ_r (avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h))
      atTop (𝓝 (asymptoticNonDiagNormGain κ_g κ_h)) := by
  have hϱ : ϱ_t * ϱ_r ≠ 0 := (mul_pos hϱt hϱr).ne'
  have hdiv := (tendsto_avgNonDiagChannelGain_div_sq ϱ_t ϱ_r hκg hκh).div_const (ϱ_t * ϱ_r)
  rw [mul_div_cancel_left₀ _ hϱ] at hdiv
  refine hdiv.congr fun N ↦ ?_
  rw [normalizedChannelGain_def]
  ring

/-! ### 4. Equal Rician Factors $\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = \kappa$ (`N_infty_2`
Holds) -/

/-- When the two link Rician factors are equal ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} =
\kappa \ge 0$), the exact asymptotic normalized gain equals $1$. -/
theorem asymptoticNonDiagNormGain_self {κ : ℝ} (hκ : 0 ≤ κ) :
    asymptoticNonDiagNormGain κ κ = 1 := by
  rw [asymptoticNonDiagNormGain_def]
  have hsq :
      (fun u : ℝ ↦ (ricianAmplitudeMeasure κ).quantile u * (ricianAmplitudeMeasure κ).quantile u) =
        fun u ↦ (ricianAmplitudeMeasure κ).quantile u ^ 2 := by
    ext u; ring
  rw [hsq, integral_sq_quantile_rician hκ, one_pow]

/-- Exact $N \to \infty$ limit (`N_infty_2`) of $\mathfrak{g}_{\mathrm{nond}} / N^2$ when
$\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = \kappa \ge 0$: the limit equals
$\varrho_t \varrho_r$. -/
theorem tendsto_avgNonDiagChannelGain_div_sq_self (ϱ_t ϱ_r : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun N : ℕ ↦ avgNonDiagChannelGain N ϱ_t ϱ_r κ κ / (N : ℝ) ^ 2) atTop
      (𝓝 (ϱ_t * ϱ_r)) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  have hself :=
    (ProbabilityTheory.tendsto_integral_sq_orderStatistic_inner_prod_self
      (memLp_id_two_ricianAmplitudeMeasure hκ)).const_mul (ϱ_t * ϱ_r)
  rw [integral_sq_ricianAmplitudeMeasure hκ, one_pow, mul_one] at hself
  refine hself.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgNonDiagChannelGain_def, ricianAmplitudePairMeasure_def]
  have hpull :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          ((N : ℝ)⁻¹ *
            ∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2
          ∂((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ).prod
            (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ))) =
        ((N : ℝ)⁻¹) ^ 2 *
          ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
            (∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2
            ∂((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ).prod
              (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [mul_pow]
  rw [hpull]
  field_simp [hNR]

/-- When $\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = \kappa \ge 0$ and $\varrho_t, \varrho_r > 0$,
the normalized channel gain of the proposed non-diagonal RIS converges to $1$ (`N_infty_2`). -/
theorem tendsto_normalized_avgNonDiagChannelGain_self {ϱ_t ϱ_r κ : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (hκ : 0 ≤ κ) :
    Tendsto
      (fun N : ℕ ↦ normalizedChannelGain N ϱ_t ϱ_r (avgNonDiagChannelGain N ϱ_t ϱ_r κ κ))
      atTop (𝓝 1) := by
  simpa only [asymptoticNonDiagNormGain_self hκ] using
    tendsto_normalized_avgNonDiagChannelGain hϱt hϱr hκ hκ

/-! ### 5. Distinct Rician Factors $\kappa_{\mathbf{g}} \neq \kappa_{\mathbf{h}}$ (`N_infty_2` /
`N_infty_4` Discrepancy) -/

private lemma strictAntiOn_rician_origin_slope :
    StrictAntiOn (fun κ : ℝ ↦ 2 * (1 + κ) * Real.exp (-κ)) (Set.Ici 0) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have h1κ₁ : 0 ≤ κ₁ := hκ₁
  have hpos : κ₂ - κ₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hexp : 1 + (κ₂ - κ₁) < Real.exp (κ₂ - κ₁) := by
    simpa [add_comm] using Real.add_one_lt_exp hpos
  have hmul_poly : 1 + κ₂ ≤ (1 + κ₁) * (1 + (κ₂ - κ₁)) := by
    have : 0 ≤ κ₁ * (κ₂ - κ₁) := mul_nonneg h1κ₁ (sub_nonneg.mpr hlt.le)
    linarith
  have hmul_exp : 1 + κ₂ < (1 + κ₁) * Real.exp (κ₂ - κ₁) :=
    hmul_poly.trans_lt (mul_lt_mul_of_pos_left hexp (by linarith))
  have hexp2 : 0 < Real.exp (-κ₂) := Real.exp_pos (-κ₂)
  have hstep : (1 + κ₂) * Real.exp (-κ₂) < (1 + κ₁) * Real.exp (-κ₁) := by
    calc (1 + κ₂) * Real.exp (-κ₂) <
          (1 + κ₁) * Real.exp (κ₂ - κ₁) * Real.exp (-κ₂) :=
        mul_lt_mul_of_pos_right hmul_exp hexp2
      _ = (1 + κ₁) * Real.exp (-κ₁) := by
        rw [mul_assoc, ← Real.exp_add, show κ₂ - κ₁ + -κ₂ = -κ₁ by ring]
  linarith

private lemma tendsto_ricianAmplitudePDFReal_div_self {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun x : ℝ ↦ ricianAmplitudePDFReal κ x / x) (𝓝[>] 0)
      (𝓝 (2 * (1 + κ) * Real.exp (-κ))) := by
  let g : ℝ → ℝ := fun x ↦
    2 * (1 + κ) * Real.exp (-(1 + κ) * x ^ 2 - κ) *
      Real.besselI 0 (2 * Real.sqrt (κ * (1 + κ)) * x)
  have hg_cont : Continuous g := by
    refine Continuous.mul (by fun_prop) ?_
    have hb : Continuous (fun t : ℝ ↦ Real.besselI 0 t) := by
      simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    exact hb.comp (by fun_prop)
  have hg_at0 : g 0 = 2 * (1 + κ) * Real.exp (-κ) := by
    simp [g, Real.besselI_zero]
  have htend : Tendsto g (𝓝[>] 0) (𝓝 (2 * (1 + κ) * Real.exp (-κ))) := by
    rw [← hg_at0]
    exact (hg_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  rw [ricePDFReal_ricianAmplitude hκ hx0]
  dsimp only [g]
  field_simp [hx0.ne']

/-- Distinct Rician factors $\kappa_{\mathbf{g}} \neq \kappa_{\mathbf{h}} \ge 0$ yield distinct
normalized Rician amplitude distributions (`ricianAmplitudeMeasure κ_g ≠
ricianAmplitudeMeasure κ_h`). -/
theorem ricianAmplitudeMeasure_ne_of_ne {κ_g κ_h : ℝ} (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h)
    (hne : κ_g ≠ κ_h) :
    ricianAmplitudeMeasure κ_g ≠ ricianAmplitudeMeasure κ_h := by
  intro heq
  have hrn_g :
      (ricianAmplitudeMeasure κ_g).rnDeriv volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (ricianAmplitudePDFReal κ_g x) := by
    rw [ricianAmplitudeMeasure_def]
    refine (rnDeriv_riceMeasure _ _).trans (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ricePDF_eq_ofReal, ← ricianAmplitudePDFReal_def]
  have hrn_h :
      (ricianAmplitudeMeasure κ_h).rnDeriv volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (ricianAmplitudePDFReal κ_h x) := by
    rw [ricianAmplitudeMeasure_def]
    refine (rnDeriv_riceMeasure _ _).trans (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ricePDF_eq_ofReal, ← ricianAmplitudePDFReal_def]
  have hae_enn :
      (fun x ↦ ENNReal.ofReal (ricianAmplitudePDFReal κ_g x)) =ᵐ[volume]
        (fun x ↦ ENNReal.ofReal (ricianAmplitudePDFReal κ_h x)) := by
    refine hrn_g.symm.trans ?_
    rw [heq]
    exact hrn_h
  have hae_real : ricianAmplitudePDFReal κ_g =ᵐ[volume] ricianAmplitudePDFReal κ_h := by
    filter_upwards [hae_enn] with x hx
    have h1 := congrArg ENNReal.toReal hx
    have hnn_g : 0 ≤ ricianAmplitudePDFReal κ_g x := by
      rw [ricianAmplitudePDFReal_def]; exact ricePDFReal_nonneg _ _ _
    have hnn_h : 0 ≤ ricianAmplitudePDFReal κ_h x := by
      rw [ricianAmplitudePDFReal_def]; exact ricePDFReal_nonneg _ _ _
    rwa [ENNReal.toReal_ofReal hnn_g, ENNReal.toReal_ofReal hnn_h] at h1
  have hcont_g : Continuous (ricianAmplitudePDFReal κ_g) := by
    have hfn : ricianAmplitudePDFReal κ_g =
        ricePDFReal (Real.sqrt (κ_g / (1 + κ_g))) (Real.sqrt (1 / (2 * (1 + κ_g)))) := by
      ext x; exact ricianAmplitudePDFReal_def κ_g x
    rw [hfn]; exact continuous_ricePDFReal _ _
  have hcont_h : Continuous (ricianAmplitudePDFReal κ_h) := by
    have hfn : ricianAmplitudePDFReal κ_h =
        ricePDFReal (Real.sqrt (κ_h / (1 + κ_h))) (Real.sqrt (1 / (2 * (1 + κ_h)))) := by
      ext x; exact ricianAmplitudePDFReal_def κ_h x
    rw [hfn]; exact continuous_ricePDFReal _ _
  have heq_fn : ricianAmplitudePDFReal κ_g = ricianAmplitudePDFReal κ_h :=
    (Continuous.ae_eq_iff_eq volume hcont_g hcont_h).mp hae_real
  have hlim_eq :
      2 * (1 + κ_g) * Real.exp (-κ_g) = 2 * (1 + κ_h) * Real.exp (-κ_h) := by
    have hg := tendsto_ricianAmplitudePDFReal_div_self hκg
    have hh := tendsto_ricianAmplitudePDFReal_div_self hκh
    rw [heq_fn] at hg
    exact tendsto_nhds_unique hg hh
  exact hne (strictAntiOn_rician_origin_slope.injOn hκg hκh hlim_eq)

/-- Whenever $\kappa_{\mathbf{g}} \neq \kappa_{\mathbf{h}} \ge 0$, the exact asymptotic
normalized non-diagonal RIS channel gain is strictly less than $1$. -/
theorem asymptoticNonDiagNormGain_lt_one_of_ne {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) (hne : κ_g ≠ κ_h) :
    asymptoticNonDiagNormGain κ_g κ_h < 1 := by
  refine lt_of_le_of_ne (asymptoticNonDiagNormGain_le_one hκg hκh) fun heq ↦ ?_
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let qa : ℝ → ℝ := (ricianAmplitudeMeasure κ_g).quantile
  let qb : ℝ → ℝ := (ricianAmplitudeMeasure κ_h).quantile
  have hqa_nonneg : ∀ᵐ u ∂ν, 0 ≤ qa u := by
    have hae_pos : ∀ᵐ x ∂ricianAmplitudeMeasure κ_g, x ∈ Set.Ioi (0 : ℝ) := by
      rw [ricianAmplitudeMeasure_def]; exact ae_pos_riceMeasure _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact le_of_lt (Set.ordConnected_Ioi.quantile_mem hae_pos hu.1 hu.2)
  have hqb_nonneg : ∀ᵐ u ∂ν, 0 ≤ qb u := by
    have hae_pos : ∀ᵐ x ∂ricianAmplitudeMeasure κ_h, x ∈ Set.Ioi (0 : ℝ) := by
      rw [ricianAmplitudeMeasure_def]; exact ae_pos_riceMeasure _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact le_of_lt (Set.ordConnected_Ioi.quantile_mem hae_pos hu.1 hu.2)
  have hI_nonneg : 0 ≤ ∫ u, qa u * qb u ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hqa_nonneg, hqb_nonneg] with u hua hub
    exact mul_nonneg hua hub
  have hI_sq : (∫ u, qa u * qb u ∂ν) ^ 2 = 1 := by
    simpa only [asymptoticNonDiagNormGain_def] using heq
  have hI_one : ∫ u, qa u * qb u ∂ν = 1 := by nlinarith
  have hqa_Lp : MemLp qa 2 ν := memLp_quantile_Ioo (memLp_id_two_ricianAmplitudeMeasure hκg)
  have hqb_Lp : MemLp qb 2 ν := memLp_quantile_Ioo (memLp_id_two_ricianAmplitudeMeasure hκh)
  have hdiff_int : Integrable (fun u ↦ (qa u - qb u) ^ 2) ν := (hqa_Lp.sub hqb_Lp).integrable_sq
  have hdiff_zero : ∫ u, (qa u - qb u) ^ 2 ∂ν = 0 := by
    have hexp : (fun u ↦ (qa u - qb u) ^ 2) =
        fun u ↦ (qa u ^ 2 - 2 * (qa u * qb u)) + qb u ^ 2 := by ext u; ring
    have hmul_int : Integrable (fun u ↦ 2 * (qa u * qb u)) ν :=
      (hqa_Lp.integrable_mul hqb_Lp).const_mul 2
    have h1 : Integrable (fun u ↦ qa u ^ 2 - 2 * (qa u * qb u)) ν :=
      hqa_Lp.integrable_sq.sub hmul_int
    rw [hexp, integral_add h1 hqb_Lp.integrable_sq,
      integral_sub hqa_Lp.integrable_sq hmul_int, integral_const_mul]
    have hqa1 : ∫ u, qa u ^ 2 ∂ν = 1 := integral_sq_quantile_rician hκg
    have hqb1 : ∫ u, qb u ^ 2 ∂ν = 1 := integral_sq_quantile_rician hκh
    linarith
  have hae_sq_zero : (fun u ↦ (qa u - qb u) ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hdiff_int).mp hdiff_zero
  have hae_eq : qa =ᵐ[ν] qb := by
    filter_upwards [hae_sq_zero] with u hu
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
  have hmeas_eq : ricianAmplitudeMeasure κ_g = ricianAmplitudeMeasure κ_h := by
    rw [← (ricianAmplitudeMeasure κ_g).map_quantile_volume_Ioo,
      ← (ricianAmplitudeMeasure κ_h).map_quantile_volume_Ioo]
    exact Measure.map_congr hae_eq
  exact ricianAmplitudeMeasure_ne_of_ne hκg hκh hne hmeas_eq

/-- For $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$, the exact asymptotic normalized
non-diagonal RIS channel gain equals $1$ if and only if $\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}}$.
-/
theorem asymptoticNonDiagNormGain_eq_one_iff {κ_g κ_h : ℝ} (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    asymptoticNonDiagNormGain κ_g κ_h = 1 ↔ κ_g = κ_h := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact asymptoticNonDiagNormGain_self hκg⟩
  by_contra hne
  exact (asymptoticNonDiagNormGain_lt_one_of_ne hκg hκh hne).ne h

/-- **Refutation of (`N_infty_2`) for distinct Rician factors**: when $\kappa_{\mathbf{g}} \neq
\kappa_{\mathbf{h}} \ge 0$ and $\varrho_t, \varrho_r > 0$, the normalized channel gain of the
proposed non-diagonal RIS does not converge to $1$ as $N \to \infty$. -/
theorem not_tendsto_normalized_avgNonDiagChannelGain_one_of_ne {ϱ_t ϱ_r κ_g κ_h : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) (hne : κ_g ≠ κ_h) :
    ¬ Tendsto
      (fun N : ℕ ↦ normalizedChannelGain N ϱ_t ϱ_r (avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h))
      atTop (𝓝 1) := by
  intro h1
  have hex := tendsto_normalized_avgNonDiagChannelGain hϱt hϱr hκg hκh
  exact (asymptoticNonDiagNormGain_lt_one_of_ne hκg hκh hne).ne (tendsto_nhds_unique hex h1)

/-- Concrete refutation of (`N_infty_2`) at $(\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}}) = (0, 1)$
for any $\varrho_t, \varrho_r > 0$. -/
theorem not_tendsto_normalized_avgNonDiagChannelGain_one_zero_one {ϱ_t ϱ_r : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) :
    ¬ Tendsto
      (fun N : ℕ ↦ normalizedChannelGain N ϱ_t ϱ_r (avgNonDiagChannelGain N ϱ_t ϱ_r 0 1))
      atTop (𝓝 1) :=
  not_tendsto_normalized_avgNonDiagChannelGain_one_of_ne hϱt hϱr le_rfl zero_le_one zero_ne_one

/-! ### 6. Asymptotic Dominance and Unconditional Non-Vacuity Witness -/

/-- Asymptotic dominance of the proposed non-diagonal RIS over the conventional diagonal RIS for
all $\kappa_{\mathbf{g}}, \kappa_{\mathbf{h}} \ge 0$. -/
theorem asymptotic_diag_le_nonDiag {κ_g κ_h : ℝ} (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    Real.pi ^ 2 / 16 *
        (Real.laguerreHalf (-κ_g) ^ 2 * Real.laguerreHalf (-κ_h) ^ 2 /
          ((κ_g + 1) * (κ_h + 1))) ≤
      asymptoticNonDiagNormGain κ_g κ_h := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_normalized_avgDiagChannelGain zero_lt_one zero_lt_one hκg hκh)
    (tendsto_normalized_avgNonDiagChannelGain zero_lt_one zero_lt_one hκg hκh) fun N ↦ ?_
  rw [normalizedChannelGain_def, normalizedChannelGain_def]
  exact div_le_div_of_nonneg_right
    (avgDiagChannelGain_le_avgNonDiagChannelGain N zero_le_one zero_le_one hκg hκh)
    (by positivity)

/-- Strict asymptotic dominance $\pi^2 / 16 < \mathrm{asymptoticNonDiagNormGain}\;0\;0 = 1$ in
Rayleigh fading ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = 0$). -/
theorem asymptotic_diag_lt_nonDiag_rayleigh :
    Real.pi ^ 2 / 16 < asymptoticNonDiagNormGain 0 0 := by
  rw [asymptoticNonDiagNormGain_self le_rfl]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  linarith

/-- Unconditional non-vacuity witness for $\varrho_t = 1$, $\varrho_r = 1$, equal Rayleigh
parameters $(0, 0)$, and distinct Rician parameters $(0, 1)$. -/
theorem asymptoticChannelGain_nonVacuity_witness :
    (0 < (1 : ℝ) ∧ 0 < (1 : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ normalizedChannelGain N 1 1 (avgDiagChannelGain N 1 1 0 0))
        atTop (𝓝 (Real.pi ^ 2 / 16)) ∧
      Tendsto (fun N : ℕ ↦ normalizedChannelGain N 1 1 (avgNonDiagChannelGain N 1 1 0 0))
        atTop (𝓝 1) ∧
      Real.pi ^ 2 / 16 < asymptoticNonDiagNormGain 0 0 ∧
      asymptoticNonDiagNormGain 0 1 < 1 ∧
      ¬ Tendsto (fun N : ℕ ↦ normalizedChannelGain N 1 1 (avgNonDiagChannelGain N 1 1 0 1))
        atTop (𝓝 1) :=
  ⟨⟨zero_lt_one, zero_lt_one⟩,
    tendsto_normalized_avgDiagChannelGain_rayleigh zero_lt_one zero_lt_one,
    tendsto_normalized_avgNonDiagChannelGain_self zero_lt_one zero_lt_one le_rfl,
    asymptotic_diag_lt_nonDiag_rayleigh,
    asymptoticNonDiagNormGain_lt_one_of_ne le_rfl zero_le_one zero_ne_one,
    not_tendsto_normalized_avgNonDiagChannelGain_one_zero_one zero_lt_one zero_lt_one⟩

end Papers.arxiv_2203_08184
