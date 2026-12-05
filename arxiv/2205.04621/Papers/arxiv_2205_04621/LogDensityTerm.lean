module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2205_04621.BetaRatioTail
public import Papers.arxiv_2205_04621.Defs
public import Papers.arxiv_2205_04621.QuantileCalculus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Log-Density Error Term `K₃` and `K₃ = O(1 / √n)`

Formalizes `klGapK3` from `arXiv:2205.04621v1` (Cardone--Dytso--Rush), building on the Beta ratio
and pointwise tail bounds in `Papers.«arxiv-2205.04621».BetaRatioTail`:
- Repaired `lem:Log_Term_bound` and `K₃ = O(1 / √n)` for `m ∈ [2, ∞]`:
  `memLp_two_of_memLp_ge_two`, `posPart_log_density_quantile_integral_le_finite`,
  `klGapK3_le_repaired_finite`, `posPart_log_density_quantile_integral_le_top`,
  `klGapK3_le_repaired_top`, `klGapK3_isBigO_of_bounded_offset`, `klGapK3_isBigO_floor`,
  `klGapK3_isBigO_rational`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_04621

private theorem betaPDFReal_of_notMem {α β u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    betaPDFReal α β u = 0 := by rw [betaPDFReal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu

private theorem beta_orderStat_sum_cast {k n : ℕ} (h : k ≤ n + 1) :
    (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_sub h]; push_cast; ring

private theorem sub_abs_le_abs_sub_of_notMem_Icc {p ε u₀ u : ℝ}
    (hu : u ∉ Icc (p - ε) (p + ε)) : ε - |p - u₀| ≤ |u - u₀| := by
  simp only [mem_Icc, not_and_or, not_le] at hu
  have hup : ε < |u - p| := by
    rcases hu with h | h
    · exact (by linarith : ε < p - u).trans_le
        (by rw [abs_sub_comm]; exact le_abs_self (p - u))
    · exact (by linarith : ε < u - p).trans_le (le_abs_self (u - p))
  have ht := abs_add_le (u - u₀) (u₀ - p)
  rw [show u - u₀ + (u₀ - p) = u - p by ring, abs_sub_comm u₀ p] at ht; linarith

/-! ### 3. Repaired `lem:Log_Term_bound` (Finite `q` and `q = ∞`) -/

/-- Interpolation `L¹(volume) ∩ Lᵐ(volume) ⊆ L²(volume)` for `2 ≤ m ≤ ∞`. -/
theorem memLp_two_of_memLp_ge_two {f : ℝ → ℝ} {m : ℝ≥0∞}
    (hm : 2 ≤ m) (hf1 : Integrable f volume) (hfm : MemLp f m volume) :
    MemLp f 2 volume :=
  (memLp_one_iff_integrable.mpr hf1).of_le_of_le hfm one_ne_zero one_le_two hm

private theorem ae_betaMeasure_of_ae_restrict_Ioo {α β : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), P u) : ∀ᵐ u ∂betaMeasure α β, P u := by
  rw [ae_iff] at hP ⊢
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null hP
  have hβ_ac : betaMeasure α β ≪ volume := by
    rw [betaMeasure_eq_withDensity_ofReal]; exact withDensity_absolutelyContinuous _ _
  have h1 := hβ_ac (by rwa [Measure.restrict_apply hs_meas] at hs_null :
    volume (s ∩ Ioo (0 : ℝ) 1) = 0)
  have h2 : betaMeasure α β (Ioo (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp (ae_mem_Ioo_betaMeasure α β)
  exact measure_mono_null (fun u hu ↦ by
    by_cases hu0 : u ∈ Ioo (0 : ℝ) 1
    · exact Or.inl ⟨hs_sub hu, hu0⟩
    · exact Or.inr hu0) (measure_union_null h1 h2)

private theorem ae_pos_density_betaMeasure {μ : Measure ℝ} {f : ℝ → ℝ} {α β : ℝ}
    (hprob : IsProbabilityMeasure μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEStronglyMeasurable f volume) :
    ∀ᵐ u ∂betaMeasure α β, 0 < f (μ.quantile u) := by
  let fPos : ℝ → ℝ := fun x ↦ max (hf_meas.mk f x) 0
  have hfPos_meas : Measurable fPos :=
    hf_meas.stronglyMeasurable_mk.measurable.max measurable_const
  have hf_ae : f =ᵐ[volume] fPos := by
    filter_upwards [hf_meas.ae_eq_mk] with x hx; rw [hx]; exact (max_eq_left (hx ▸ hf_nn x)).symm
  have hμ_ac : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hμ_Z : μ {x : ℝ | fPos x = 0} = 0 := by
    have hs0 : MeasurableSet {x : ℝ | fPos x = 0} := hfPos_meas (measurableSet_singleton 0)
    rw [hμ, withDensity_apply _ hs0, lintegral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hf_ae, ae_restrict_mem hs0] with x hx hmem
      change fPos x = 0 at hmem; rw [hx, hmem, ENNReal.ofReal_zero]), lintegral_zero]
  have hμ_pos : ∀ᵐ x ∂μ, 0 < f x := by
    have hZ_null : ∀ᵐ x ∂μ, fPos x ≠ 0 := by rw [ae_iff]; simpa using hμ_Z
    filter_upwards [hμ_ac.ae_eq hf_ae, hZ_null] with x hfx hne
    rw [hfx]; exact lt_of_le_of_ne (le_max_right _ _) hne.symm
  exact ae_betaMeasure_of_ae_restrict_Ioo
    ((μ.measurePreserving_quantile).quasiMeasurePreserving.ae hμ_pos)

private theorem aestronglyMeasurable_density_quantile_Ioo {μ : Measure ℝ} {f : ℝ → ℝ}
    (hprob : IsProbabilityMeasure μ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun u ↦ f (μ.quantile u)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hμ_ac : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hIoo_ae :=
    (μ.measurePreserving_quantile).quasiMeasurePreserving.ae (hμ_ac.ae_eq hf_meas.ae_eq_mk)
  exact ((hf_meas.stronglyMeasurable_mk.measurable.comp
    (Measure.measurable_quantile μ)).aestronglyMeasurable).congr (hIoo_ae.mono fun _ h ↦ h.symm)

private theorem setIntegral_quantile_rpow_eq {μ : Measure ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hprob : IsProbabilityMeasure μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hr : 0 < r) (hf_lp : MemLp f (ENNReal.ofReal (r + 1)) volume) :
    MemLp (fun u ↦ f (μ.quantile u)) (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∫ u in Ioo (0 : ℝ) 1, (f (μ.quantile u)) ^ r = ∫ x : ℝ, (f x) ^ (r + 1) := by
  have hf_meas := hf_lp.aestronglyMeasurable
  let fPos : ℝ → ℝ := fun x ↦ max (hf_meas.mk f x) 0
  have hfPos_meas : Measurable fPos :=
    hf_meas.stronglyMeasurable_mk.measurable.max measurable_const
  have hfPos_nn : ∀ x, 0 ≤ fPos x := fun x ↦ le_max_right _ _
  have hf_ae : f =ᵐ[volume] fPos := by
    filter_upwards [hf_meas.ae_eq_mk] with x hx; rw [hx]; exact (max_eq_left (hx ▸ hf_nn x)).symm
  have hμ_ac : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hIoo_ae := (μ.measurePreserving_quantile).quasiMeasurePreserving.ae (hμ_ac.ae_eq hf_ae)
  have hmp_lint : ∫⁻ u in Ioo (0 : ℝ) 1, ‖f (μ.quantile u)‖ₑ ^ r =
      ∫⁻ x : ℝ, ENNReal.ofReal (fPos x ^ r) ∂μ := by
    rw [lintegral_congr_ae (by
      filter_upwards [hIoo_ae] with u hu
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn _), hu,
        ENNReal.ofReal_rpow_of_nonneg (hfPos_nn _) hr.le])]
    exact (μ.measurePreserving_quantile).lintegral_comp (hfPos_meas.pow_const r).ennreal_ofReal
  have hdens_lint :
      ∫⁻ x : ℝ, ENNReal.ofReal (fPos x ^ r) ∂μ = ∫⁻ x : ℝ, ‖f x‖ₑ ^ (r + 1) ∂volume := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hf_meas.aemeasurable.ennreal_ofReal
      (hfPos_meas.pow_const r).ennreal_ofReal.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae] with x hx
    dsimp only [Pi.mul_apply]
    rw [hx, ← ENNReal.ofReal_mul (hfPos_nn x), ← ofReal_norm, Real.norm_of_nonneg (hfPos_nn x),
      ENNReal.ofReal_rpow_of_nonneg (hfPos_nn x) (by linarith)]
    congr 1; rcases (hfPos_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
    · rw [show r + 1 = 1 + r by ring, Real.rpow_add hpos, Real.rpow_one]
  have hlt_vol : ∫⁻ x : ℝ, ‖f x‖ₑ ^ (r + 1) ∂volume < ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp; linarith)
      ENNReal.ofReal_ne_top hf_meas).mp hf_lp.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hmem_u : MemLp (fun u ↦ f (μ.quantile u)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp; linarith)
      ENNReal.ofReal_ne_top (aestronglyMeasurable_density_quantile_Ioo hprob hμ hf_meas),
      ENNReal.toReal_ofReal hr.le, hmp_lint, hdens_lint]
    exact hlt_vol
  refine ⟨hmem_u, ?_⟩
  have h_enn : ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, (f (μ.quantile u)) ^ r) =
      ENNReal.ofReal (∫ x : ℝ, (f x) ^ (r + 1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (MemLp.integrable_rpow hr hmem_u)
        (ae_of_all _ fun u ↦ Real.rpow_nonneg (hf_nn _) r),
      ofReal_integral_eq_lintegral_ofReal (MemLp.integrable_rpow (by linarith) hf_lp)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nn _) (r + 1))]
    have h1 : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (f (μ.quantile u) ^ r) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ‖f (μ.quantile u)‖ₑ ^ r := lintegral_congr fun u ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (hf_nn _) hr.le, Real.eNorm_of_nonneg (hf_nn _)]
    have h2 : ∫⁻ x : ℝ, ENNReal.ofReal (f x ^ (r + 1)) =
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ (r + 1) := lintegral_congr fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (hf_nn _) (by linarith),
        Real.eNorm_of_nonneg (hf_nn _)]
    rw [h1, h2, hmp_lint, hdens_lint]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun u ↦ Real.rpow_nonneg (hf_nn _) r)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn _) (r + 1))).mp h_enn

private theorem betaPDFReal_mul_eq_indicator {α β : ℝ} (h : ℝ → ℝ) :
    (fun u ↦ betaPDFReal α β u * h u) =
      (Ioo (0 : ℝ) 1).indicator (fun u ↦ betaPDFReal α β u * h u) := by
  funext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu, betaPDFReal_of_notMem hu, zero_mul]

private theorem betaPDFReal_le_inv_beta {α β : ℝ} (hα : 2 ≤ α) (hβ : 2 ≤ β) (u : ℝ) :
    betaPDFReal α β u ≤ 1 / beta α β := by
  have hbp : 0 ≤ 1 / beta α β := one_div_nonneg.mpr (beta_pos (by linarith) (by linarith)).le
  by_cases hu : 0 < u ∧ u < 1
  · rw [betaPDFReal, ite_eq_left hu]
    have h1 := Real.rpow_le_one hu.1.le hu.2.le (by linarith : 0 ≤ α - 1)
    have h2 := Real.rpow_le_one (sub_nonneg.mpr hu.2.le) (by linarith) (by linarith : 0 ≤ β - 1)
    have h12 : u ^ (α - 1) * (1 - u) ^ (β - 1) ≤ 1 := (mul_le_mul h1 h2
      (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) zero_le_one).trans_eq (one_mul 1)
    calc 1 / beta α β * u ^ (α - 1) * (1 - u) ^ (β - 1)
        = 1 / beta α β * (u ^ (α - 1) * (1 - u) ^ (β - 1)) := by ring
      _ ≤ 1 / beta α β * 1 := mul_le_mul_of_nonneg_left h12 hbp
      _ = 1 / beta α β := mul_one _
  · rw [betaPDFReal_of_notMem hu]; exact hbp

/-- Exact second moment `E[(U_{(k)} - p)^2]` around `p` for `Beta(k, n + 1 - k)`. -/
theorem integral_sub_sq_betaMeasure_orderStat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (p : ℝ) :
    ∫ u : ℝ, (u - p) ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
      (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
        ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2 := by
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta hk_pos hnk_pos
  have hmem : MemLp id 2 ν :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure _ _) measurable_id.aestronglyMeasurable 2
  have h2 := integrable_pow_betaMeasure hk_pos hnk_pos 2
  have h1 : Integrable (fun u : ℝ ↦ u) ν := by
    simpa only [pow_one] using integrable_pow_betaMeasure hk_pos hnk_pos 1
  have h12 : Integrable (fun u : ℝ ↦ u ^ 2 - 2 * p * u) ν := h2.sub (h1.const_mul (2 * p))
  rw [show (fun u : ℝ ↦ (u - p) ^ 2) = fun u ↦ (u ^ 2 - 2 * p * u) + p ^ 2 by funext u; ring,
    integral_add h12 (integrable_const (p ^ 2)),
    integral_sub h2 (h1.const_mul (2 * p)), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  have hvar := variance_eq_sub hmem; simp only [Pi.pow_apply, id_eq] at hvar
  have hsq_eq : ∫ u : ℝ, u ^ 2 ∂ν = Var[id; ν] + (∫ u : ℝ, u ∂ν) ^ 2 := by linarith
  rw [hsq_eq, variance_id_betaMeasure_orderStat hk hkn, integral_id_betaMeasure_orderStat hk hkn]
  ring

/-- Mean absolute deviation bound `E[|U_{(k)} - p|]` for `Beta(k, n + 1 - k)`. -/
theorem integral_abs_sub_betaMeasure_orderStat_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (p : ℝ) :
    ∫ u : ℝ, |u - p| ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
        ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) := by
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta hk_pos hnk_pos
  have hmem_f : MemLp (fun u : ℝ ↦ |u - p|) (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine MemLp.of_bound (by fun_prop) (1 + |p|) ?_
    filter_upwards [ae_mem_Icc_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u ⟨hu0, _⟩
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hu0]; linarith)
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
    (ae_of_all _ fun u ↦ abs_nonneg (u - p)) (ae_of_all _ fun _ ↦ zero_le_one)
    hmem_f (memLp_const (1 : ℝ))
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, probReal_univ, one_smul]
    at hcs
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_one, mul_one,
    integral_sub_sq_betaMeasure_orderStat hk hkn p] at hcs

/-- Unconditional upper bound of `klGapK3` by its positive-part integral. -/
theorem klGapK3_le_integral_posPart (μ : Measure ℝ) (f : ℝ → ℝ) (n k : ℕ) (p : ℝ) :
    klGapK3 μ f n k p ≤
      ∫ u, max (Real.log (f (μ.quantile u) / f (μ.quantile p))) 0
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
  rw [klGapK3_def]
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  set g : ℝ → ℝ := fun u ↦ Real.log (f (μ.quantile u) / f (μ.quantile p))
  by_cases hg : Integrable g ν
  · have hpos_int : Integrable (fun u ↦ max (g u) 0) ν :=
      ((hg.add hg.abs).div_const 2).congr (Filter.Eventually.of_forall fun u ↦ by
        rcases le_total (g u) 0 with hu | hu
        · simp [abs_of_nonpos hu, max_eq_right hu]
        · simp [abs_of_nonneg hu, max_eq_left hu])
    exact integral_mono hg hpos_int fun u ↦ le_max_left _ _
  · rw [integral_undef hg]; exact integral_nonneg fun u ↦ le_max_right _ _

private theorem integral_betaMeasure_compl_Icc_eq_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (A : Set ℝ) (h : ℝ → ℝ) :
    ∫ u, Aᶜ.indicator h u ∂betaMeasure α β =
      ∫ u in Ioo (0 : ℝ) 1, betaPDFReal α β u * Aᶜ.indicator h u := by
  rw [integral_betaMeasure_eq hα hβ]; simp_rw [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioo, ← betaPDFReal_mul_eq_indicator]

private theorem integral_indicator_Icc_le_mvt {μ : Measure ℝ} {f : ℝ → ℝ} {p ε : ℝ}
    {n k : ℕ} {h : ℝ → ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t)
    (hbdd : BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
      Icc (p - ε) (p + ε)))
    (hε : 0 ≤ ε)
    (hh_int : Integrable ((Icc (p - ε) (p + ε)).indicator h)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)))
    (hh_le : ∀ u ∈ Icc (p - ε) (p + ε),
      h u ≤ |Real.log (f (μ.quantile u) / f (μ.quantile p))|) :
    ∫ u, (Icc (p - ε) (p + ε)).indicator h u ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      logDensityDerivSup μ f p ε *
        Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
          ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) := by
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta hk_pos hnk_pos
  have h1_int : Integrable (fun u : ℝ ↦ u) ν := by
    simpa only [pow_one] using integrable_pow_betaMeasure hk_pos hnk_pos 1
  have h1 := ((h1_int.sub (integrable_const p)).abs).const_mul (logDensityDerivSup μ f p ε)
  have hpt : ∀ u, (Icc (p - ε) (p + ε)).indicator h u ≤ logDensityDerivSup μ f p ε * |u - p| := by
    intro u; by_cases hu : u ∈ Icc (p - ε) (p + ε)
    · rw [indicator_of_mem hu]
      have hmvt := log_density_quantile_mvt_bound (M := logDensityDerivSup μ f p ε)
        (fun t ht ↦ (hderiv t ht).2)
        (fun t ht ↦ by rw [logDensityDerivSup_def]; exact le_csSup hbdd ⟨t, ht, rfl⟩) hu
      rw [← Real.log_div (hderiv u hu).1.ne' (hderiv p ⟨by linarith, by linarith⟩).1.ne'] at hmvt
      exact (hh_le u hu).trans hmvt
    · rw [indicator_of_notMem hu]
      exact mul_nonneg (logDensityDerivSup_nonneg μ f p ε) (abs_nonneg _)
  calc ∫ u, (Icc (p - ε) (p + ε)).indicator h u ∂ν
      ≤ ∫ u, logDensityDerivSup μ f p ε * |u - p| ∂ν := integral_mono hh_int h1 hpt
    _ = logDensityDerivSup μ f p ε * ∫ u, |u - p| ∂ν := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_abs_sub_betaMeasure_orderStat_le hk hkn p)
      (logDensityDerivSup_nonneg μ f p ε)

private theorem posPart_log_density_quantile_split_of_memLp {μ : Measure ℝ} {f : ℝ → ℝ}
    {p ε r : ℝ} {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n)
    (hreg : HasRegularQuantileDensity μ f p) (hr : 1 ≤ r)
    (hfm : MemLp f (ENNReal.ofReal (r + 1)) volume)
    (hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t)
    (hbdd : BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
      Icc (p - ε) (p + ε)))
    (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε) :
    MemLp (fun u ↦ f (μ.quantile u)) (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∫ u in Ioo (0 : ℝ) 1, (f (μ.quantile u)) ^ r = ∫ x : ℝ, (f x) ^ (r + 1)) ∧
      IntegrableOn (fun u ↦ f (μ.quantile u)) (Ioo (0 : ℝ) 1) volume ∧
      Integrable (fun u ↦ f (μ.quantile u)) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ∧
      ∫ u, max (Real.log (f (μ.quantile u) / f (μ.quantile p))) 0
          ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
        2 * |Real.log (f (μ.quantile p))| *
            Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
          logDensityDerivSup μ f p ε *
            Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
              ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
          ∫ u, (Icc (p - ε) (p + ε))ᶜ.indicator (fun u ↦ f (μ.quantile u)) u
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnk2 : (2 : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 - k)
  obtain ⟨hmem_u, hint_u_eq⟩ := setIntegral_quantile_rpow_eq hreg.isProb hreg.density_nonneg
    hreg.withDensity_eq (by linarith) hfm
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hint_Ioo : IntegrableOn (fun u ↦ f (μ.quantile u)) (Ioo (0 : ℝ) 1) volume :=
    memLp_one_iff_integrable.mp
      (hmem_u.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hr))
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  have hint_fq : Integrable (fun u ↦ f (μ.quantile u)) ν := by
    rw [integrable_betaMeasure_iff hk_pos hnk_pos]; simp_rw [smul_eq_mul]
    have hm_prod : AEStronglyMeasurable
        (fun u ↦ betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) u * f (μ.quantile u)) volume := by
      rw [betaPDFReal_mul_eq_indicator]
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        ((measurable_betaPDFReal _ _).aestronglyMeasurable.restrict.mul
          (aestronglyMeasurable_density_quantile_Ioo hreg.isProb hreg.withDensity_eq
            hfm.aestronglyMeasurable))
    refine (((integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo).const_mul
      (1 / beta (k : ℝ) ((n + 1 - k : ℕ) : ℝ))).mono' hm_prod (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (betaPDFReal_nonneg hk_pos hnk_pos u) (hreg.density_nonneg _))]
      exact mul_le_mul_of_nonneg_right (betaPDFReal_le_inv_beta hk2 hnk2 u)
        (hreg.density_nonneg _)
    · rw [indicator_of_notMem hu, betaPDFReal_of_notMem hu, zero_mul, norm_zero, mul_zero]
  refine ⟨hmem_u, hint_u_eq, hint_Ioo, hint_fq, ?_⟩
  set A : Set ℝ := Icc (p - ε) (p + ε)
  have hA_meas : MeasurableSet A := measurableSet_Icc
  set posPart : ℝ → ℝ := fun u ↦ max (Real.log (f (μ.quantile u) / f (μ.quantile p))) 0
  have hε : 0 ≤ ε := (abs_nonneg _).trans hcenter
  have hfp_pos : 0 < f (μ.quantile p) := (hderiv p ⟨by linarith, by linarith⟩).1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta hk_pos hnk_pos
  have hμ_ac : μ ≪ volume := by
    rw [hreg.withDensity_eq]; exact withDensity_absolutelyContinuous _ _
  have hβ_ae : (fun u ↦ f (μ.quantile u)) =ᵐ[ν]
      fun u ↦ hfm.aestronglyMeasurable.mk f (μ.quantile u) :=
    ae_betaMeasure_of_ae_restrict_Ioo ((μ.measurePreserving_quantile).quasiMeasurePreserving.ae
      (hμ_ac.ae_eq hfm.aestronglyMeasurable.ae_eq_mk))
  have hfq_meas : AEStronglyMeasurable (fun u ↦ f (μ.quantile u)) ν :=
    ((hfm.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      (Measure.measurable_quantile μ)).aestronglyMeasurable).congr (hβ_ae.mono fun _ h ↦ h.symm)
  have hpos_meas : AEStronglyMeasurable posPart ν :=
    ((hfq_meas.aemeasurable.div_const _).log.max aemeasurable_const).aestronglyMeasurable
  have hpos_le : ∀ u, posPart u ≤ f (μ.quantile u) + |Real.log (f (μ.quantile p))| := by
    intro u; refine max_le ?_ (add_nonneg (hreg.density_nonneg _) (abs_nonneg _))
    rcases (hreg.density_nonneg (μ.quantile u)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, Real.log_zero]; exact add_nonneg le_rfl (abs_nonneg _)
    · rw [Real.log_div hpos.ne' hfp_pos.ne']
      linarith [(Real.log_le_sub_one_of_pos hpos).trans (by linarith : f (μ.quantile u) - 1 ≤ _),
        neg_le_abs (Real.log (f (μ.quantile p)))]
  have hint_pos : Integrable posPart ν :=
    (hint_fq.add (integrable_const |Real.log (f (μ.quantile p))|)).mono' hpos_meas
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hpos_le u)
  have hint_A := hint_pos.indicator hA_meas
  have hint_Ac := hint_pos.indicator hA_meas.compl
  have hsplit : ∫ u, posPart u ∂ν =
      (∫ u, A.indicator posPart u ∂ν) + ∫ u, Aᶜ.indicator posPart u ∂ν := by
    rw [← integral_add hint_A hint_Ac]; congr 1; funext u; by_cases hu : u ∈ A <;> simp [hu]
  have hA_bound := integral_indicator_Icc_le_mvt (by omega) (by omega) hderiv hbdd hε hint_A
    fun u _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hAc_bound : ∫ u, Aᶜ.indicator posPart u ∂ν ≤ 2 * |Real.log (f (μ.quantile p))| *
        Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
      ∫ u, Aᶜ.indicator (fun u ↦ f (μ.quantile u)) u ∂ν := by
    have hint_Ac_fq := hint_fq.indicator hA_meas.compl
    have hint_Ac_c : Integrable (fun u ↦ |Real.log (f (μ.quantile p))| *
        Aᶜ.indicator (fun _ ↦ (1 : ℝ)) u) ν :=
      ((integrable_const (1 : ℝ)).indicator hA_meas.compl).const_mul _
    have hint_mono := integral_mono hint_Ac (hint_Ac_fq.fun_add hint_Ac_c) fun u ↦ by
      by_cases hu : u ∈ Aᶜ
      · rw [indicator_of_mem hu, indicator_of_mem hu, indicator_of_mem hu, mul_one]
        exact hpos_le u
      · simp [hu]
    have h_ind1 : ∫ u, Aᶜ.indicator (fun _ ↦ (1 : ℝ)) u ∂ν = ν.real Aᶜ := by
      rw [integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
    rw [integral_add hint_Ac_fq hint_Ac_c, integral_const_mul, h_ind1] at hint_mono
    have hsum := beta_orderStat_sum_cast (by omega : k ≤ n + 1)
    have hconc := betaMeasure_compl_Icc_le hk_pos hnk_pos hε (by rwa [hsum])
    rw [hsum, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hconc
    linarith only [hint_mono,
      mul_le_mul_of_nonneg_left hconc (abs_nonneg (Real.log (f (μ.quantile p))))]
  dsimp only [A] at hsplit hAc_bound
  linarith only [hsplit, hA_bound, hAc_bound]

/-- Repaired `lem:Log_Term_bound` (positive-part form, finite `1 < q < ∞`). -/
theorem posPart_log_density_quantile_integral_le_finite {μ : Measure ℝ} {f : ℝ → ℝ}
    {p ε q r : ℝ} {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (hreg : HasRegularQuantileDensity μ f p)
    (hqr : q.HolderConjugate r) (hfm : MemLp f (ENNReal.ofReal (r + 1)) volume)
    (hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t)
    (hbdd : BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
      Icc (p - ε) (p + ε)))
    (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hcenterStar : |p - (q * ((k : ℝ) - 1) + 1) / (q * ((n : ℝ) - 1) + 2)| ≤ ε) :
    ∫ u, max (Real.log (f (μ.quantile u) / f (μ.quantile p))) 0
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      2 * |Real.log (f (μ.quantile p))| *
          Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
        logDensityDerivSup μ f p ε *
          Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
            ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
        8 * logTermUnivConst q *
          (((k : ℝ) / (n : ℝ)) * (((n + 1 - k : ℕ) : ℝ) / (n : ℝ))) ^ (-(1 - 1 / q) / 2) *
          (n : ℝ) ^ ((1 - 1 / q) / 2) * (∫ x : ℝ, f x ^ (r + 1)) ^ (1 / r) *
          Real.exp (-2 * ((n : ℝ) + 2) / q *
            (ε - |p - (q * ((k : ℝ) - 1) + 1) / (q * ((n : ℝ) - 1) + 2)|) ^ 2) := by
  have hq1 : 1 < q := hqr.lt; have hr1 : 1 < r := hqr.symm.lt
  have hq_pos : 0 < q := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnk2 : (2 : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 - k)
  obtain ⟨hmem_u, hint_u_eq, _, _, hsplit⟩ := posPart_log_density_quantile_split_of_memLp
    hk hkn hreg hr1.le hfm hderiv hbdd hcenter
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ)
  set αStar : ℝ := q * (α - 1) + 1; set βStar : ℝ := q * (β - 1) + 1
  set A : Set ℝ := Icc (p - ε) (p + ε)
  have hαs_pos : 0 < αStar := by dsimp [αStar]; nlinarith
  have hβs_pos : 0 < βStar := by dsimp [βStar]; nlinarith
  have htail_rw : ∫ u, Aᶜ.indicator (fun u ↦ f (μ.quantile u)) u ∂betaMeasure α β =
      ∫ u in Ioo (0 : ℝ) 1, Aᶜ.indicator (betaPDFReal α β) u * f (μ.quantile u) := by
    rw [integral_betaMeasure_compl_Icc_eq_Ioo hk_pos hnk_pos]
    congr 1; funext u; by_cases hu : u ∈ Aᶜ <;> simp [hu]
  have hg1_mem : MemLp (Aᶜ.indicator (betaPDFReal α β)) (ENNReal.ofReal q)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound
      ((measurable_betaPDFReal α β).indicator measurableSet_Icc.compl).aestronglyMeasurable
      (1 / beta α β) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; by_cases hu : u ∈ Aᶜ
        · rw [indicator_of_mem hu, abs_of_nonneg (betaPDFReal_nonneg hk_pos hnk_pos u)]
          exact betaPDFReal_le_inv_beta hk2 hnk2 u
        · rw [indicator_of_notMem hu, abs_zero]
          exact one_div_nonneg.mpr (beta_pos hk_pos hnk_pos).le)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hqr
    (ae_of_all _ fun u ↦ indicator_nonneg (fun v _ ↦ betaPDFReal_nonneg hk_pos hnk_pos v) u)
    (ae_of_all _ fun u ↦ hreg.density_nonneg (μ.quantile u)) hg1_mem hmem_u
  have hpow_g1 : (∫ u in Ioo (0 : ℝ) 1, (Aᶜ.indicator (betaPDFReal α β) u) ^ q) ^ (1 / q) =
      ((beta αStar βStar) ^ (1 / q) / beta α β) *
        ((betaMeasure αStar βStar).real Aᶜ) ^ (1 / q) := by
    have hcongr : ∫ u in Ioo (0 : ℝ) 1, (Aᶜ.indicator (betaPDFReal α β) u) ^ q =
        (beta αStar βStar / (beta α β) ^ q) *
          ∫ u in Ioo (0 : ℝ) 1, betaPDFReal αStar βStar u * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
      by_cases huA : u ∈ Aᶜ
      · rw [indicator_of_mem huA, indicator_of_mem huA, mul_one, betaPDFReal,
          ite_eq_left ⟨hu0, hu1⟩, betaPDFReal, ite_eq_left ⟨hu0, hu1⟩,
          Real.mul_rpow (mul_nonneg (one_div_nonneg.mpr (beta_pos hk_pos hnk_pos).le)
            (Real.rpow_nonneg hu0.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu1.le) _),
          Real.mul_rpow (one_div_nonneg.mpr (beta_pos hk_pos hnk_pos).le)
            (Real.rpow_nonneg hu0.le _), ← Real.rpow_mul hu0.le,
          ← Real.rpow_mul (sub_nonneg.mpr hu1.le), one_div,
          Real.inv_rpow (beta_pos hk_pos hnk_pos).le,
          show (α - 1) * q = αStar - 1 by dsimp [αStar]; ring,
          show (β - 1) * q = βStar - 1 by dsimp [βStar]; ring]
        field_simp [(beta_pos hk_pos hnk_pos).ne', (beta_pos hαs_pos hβs_pos).ne']
      · rw [indicator_of_notMem huA, indicator_of_notMem huA, mul_zero, mul_zero,
          Real.zero_rpow hq_pos.ne']
    have hmeas_eq : ∫ u in Ioo (0 : ℝ) 1, betaPDFReal αStar βStar u * Aᶜ.indicator (fun _ ↦ 1) u =
        (betaMeasure αStar βStar).real Aᶜ := by
      rw [← integral_betaMeasure_compl_Icc_eq_Ioo hαs_pos hβs_pos,
        integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul, mul_one]
    rw [hcongr, hmeas_eq, Real.mul_rpow (div_nonneg (beta_pos hαs_pos hβs_pos).le
      (Real.rpow_nonneg (beta_pos hk_pos hnk_pos).le _)) measureReal_nonneg,
      Real.div_rpow (beta_pos hαs_pos hβs_pos).le
        (Real.rpow_nonneg (beta_pos hk_pos hnk_pos).le _),
      ← Real.rpow_mul (beta_pos hk_pos hnk_pos).le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hβ_ratio := beta_rpow_ratio_le_repaired hq1 hk2 hnk2
  have hsum_cast := beta_orderStat_sum_cast (by omega : k ≤ n + 1)
  change α + β = (n : ℝ) + 1 at hsum_cast
  rw [show α + β - 1 = (n : ℝ) by linarith] at hβ_ratio
  have hsum_star : αStar + βStar = q * ((n : ℝ) - 1) + 2 := by
    rw [show αStar + βStar = q * (α + β - 2) + 2 by dsimp [αStar, βStar]; ring, hsum_cast]; ring
  have hconc_star := betaMeasure_compl_Icc_le (p := p) (ε := ε) hαs_pos hβs_pos
    ((abs_nonneg _).trans hcenterStar) (by rwa [hsum_star])
  rw [hsum_star] at hconc_star
  set dSq : ℝ := (ε - |p - (q * ((k : ℝ) - 1) + 1) / (q * ((n : ℝ) - 1) + 2)|) ^ 2
  have hprob_rpow : ((betaMeasure αStar βStar).real Aᶜ) ^ (1 / q) ≤
      2 * Real.exp (-2 * ((n : ℝ) + 2) / q * dSq) := by
    have h1 := Real.rpow_le_rpow measureReal_nonneg hconc_star (by positivity : 0 ≤ 1 / q)
    rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg _), ← Real.exp_mul] at h1
    have h2_le : (2 : ℝ) ^ (1 / q) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        ((div_le_one hq_pos).mpr hq1.le)
      rwa [Real.rpow_one] at h
    have hexp_le : Real.exp (-2 * (q * ((n : ℝ) - 1) + 2 + 1) * dSq * (1 / q)) ≤
        Real.exp (-2 * ((n : ℝ) + 2) / q * dSq) := by
      refine Real.exp_le_exp.mpr ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith : (n : ℝ) + 2 ≤ q * ((n : ℝ) - 1) + 2 + 1)
        (sq_nonneg _ : 0 ≤ dSq)) hq_pos.le
      nlinarith [show -2 * (q * ((n : ℝ) - 1) + 2 + 1) * dSq * (1 / q) =
          -(2 * ((q * ((n : ℝ) - 1) + 2 + 1) * dSq / q)) by ring,
        show -2 * ((n : ℝ) + 2) / q * dSq = -(2 * (((n : ℝ) + 2) * dSq / q)) by ring]
    exact h1.trans (mul_le_mul h2_le hexp_le (Real.exp_nonneg _) (by positivity))
  have hf_int_nn : 0 ≤ (∫ x : ℝ, f x ^ (r + 1)) ^ (1 / r) :=
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hreg.density_nonneg x) _) _
  have hprod1 := mul_le_mul hβ_ratio hprob_rpow (Real.rpow_nonneg measureReal_nonneg _)
    (by have := logTermUnivConst_pos hq_pos; positivity)
  have htail_final : ∫ u, Aᶜ.indicator (fun u ↦ f (μ.quantile u)) u ∂betaMeasure α β ≤
      8 * logTermUnivConst q *
        (((k : ℝ) / (n : ℝ)) * (((n + 1 - k : ℕ) : ℝ) / (n : ℝ))) ^ (-(1 - 1 / q) / 2) *
        (n : ℝ) ^ ((1 - 1 / q) / 2) * (∫ x : ℝ, f x ^ (r + 1)) ^ (1 / r) *
        Real.exp (-2 * ((n : ℝ) + 2) / q * dSq) := by
    rw [htail_rw]
    calc ∫ a in Ioo (0 : ℝ) 1, Aᶜ.indicator (betaPDFReal α β) a * f (μ.quantile a) ≤ _ := hholder
      _ = ((beta αStar βStar) ^ (1 / q) / beta α β) * ((betaMeasure αStar βStar).real Aᶜ) ^
            (1 / q) * (∫ x : ℝ, f x ^ (r + 1)) ^ (1 / r) := by rw [hpow_g1, hint_u_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod1 hf_int_nn
      _ = _ := by ring
  linarith [hsplit, htail_final]

/-- Repaired `lem:Log_Term_bound` for `klGapK3` (finite `1 < q < ∞`). -/
theorem klGapK3_le_repaired_finite {μ : Measure ℝ} {f : ℝ → ℝ}
    {p ε q r : ℝ} {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (hreg : HasRegularQuantileDensity μ f p)
    (hqr : q.HolderConjugate r) (hfm : MemLp f (ENNReal.ofReal (r + 1)) volume)
    (hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t)
    (hbdd : BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
      Icc (p - ε) (p + ε)))
    (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hcenterStar : |p - (q * ((k : ℝ) - 1) + 1) / (q * ((n : ℝ) - 1) + 2)| ≤ ε)
    (_hlog : Integrable (fun u ↦ Real.log (f (μ.quantile u)))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ))) :
    klGapK3 μ f n k p ≤
      2 * |Real.log (f (μ.quantile p))| *
          Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
        logDensityDerivSup μ f p ε *
          Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
            ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
        8 * logTermUnivConst q *
          (((k : ℝ) / (n : ℝ)) * (((n + 1 - k : ℕ) : ℝ) / (n : ℝ))) ^ (-(1 - 1 / q) / 2) *
          (n : ℝ) ^ ((1 - 1 / q) / 2) * (∫ x : ℝ, f x ^ (r + 1)) ^ (1 / r) *
          Real.exp (-2 * ((n : ℝ) + 2) / q *
            (ε - |p - (q * ((k : ℝ) - 1) + 1) / (q * ((n : ℝ) - 1) + 2)|) ^ 2) :=
  (klGapK3_le_integral_posPart μ f n k p).trans
    (posPart_log_density_quantile_integral_le_finite hk hkn hreg hqr hfm hderiv hbdd hcenter
      hcenterStar)

/-- Repaired `lem:Log_Term_bound` (positive-part form, endpoint `q = ∞, r = 1`). -/
theorem posPart_log_density_quantile_integral_le_top {μ : Measure ℝ} {f : ℝ → ℝ}
    {p ε : ℝ} {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (hreg : HasRegularQuantileDensity μ f p)
    (hf2 : MemLp f 2 volume)
    (hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t)
    (hbdd : BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
      Icc (p - ε) (p + ε)))
    (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hmode : |p - ((k : ℝ) - 1) / ((n : ℝ) - 1)| ≤ ε) :
    ∫ u, max (Real.log (f (μ.quantile u) / f (μ.quantile p))) 0
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      2 * |Real.log (f (μ.quantile p))| *
          Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
        logDensityDerivSup μ f p ε *
          Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
            ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
        2 * (((k : ℝ) / (n : ℝ)) * (((n + 1 - k : ℕ) : ℝ) / (n : ℝ))) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (n : ℝ) * (∫ x : ℝ, f x ^ 2) *
          Real.exp (-2 * ((n : ℝ) - 1) * (ε - |p - ((k : ℝ) - 1) / ((n : ℝ) - 1)|) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnk2 : (2 : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 - k)
  obtain ⟨_, hint_u_eq, hint_Ioo, hint_fq, hsplit⟩ :=
    posPart_log_density_quantile_split_of_memLp hk hkn hreg le_rfl
      (by rwa [show ENNReal.ofReal ((1 : ℝ) + 1) = 2 by norm_num]) hderiv hbdd hcenter
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ); set A : Set ℝ := Icc (p - ε) (p + ε)
  set B : ℝ := 2 * ((α / (n : ℝ)) * (β / (n : ℝ))) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ) *
    Real.exp (-2 * ((n : ℝ) - 1) * (ε - |p - ((k : ℝ) - 1) / ((n : ℝ) - 1)|) ^ 2)
  have hsum_cast := beta_orderStat_sum_cast (by omega : k ≤ n + 1)
  change α + β = (n : ℝ) + 1 at hsum_cast
  have hsum1 : α + β - 1 = (n : ℝ) := by linarith
  have hsum2 : α + β - 2 = (n : ℝ) - 1 := by linarith
  have hpt : ∀ u, betaPDFReal α β u * Aᶜ.indicator (fun u ↦ f (μ.quantile u)) u ≤
      B * f (μ.quantile u) := fun u ↦ by
    by_cases hu : u ∈ Aᶜ
    · rw [indicator_of_mem hu]
      have hpdf := betaPDFReal_compl_Icc_le (p := p) (ε := ε) hk2 hnk2 (by rwa [hsum2]) hu
      rw [hsum1, hsum2] at hpdf; exact mul_le_mul_of_nonneg_right hpdf (hreg.density_nonneg _)
    · rw [indicator_of_notMem hu, mul_zero]
      exact mul_nonneg (by dsimp [B]; positivity) (hreg.density_nonneg _)
  have hint_lhs : IntegrableOn
      (fun u ↦ betaPDFReal α β u * Aᶜ.indicator (fun u ↦ f (μ.quantile u)) u)
      (Ioo (0 : ℝ) 1) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioo, ← betaPDFReal_mul_eq_indicator]
    simp_rw [← smul_eq_mul, ← integrable_betaMeasure_iff hk_pos hnk_pos]
    exact hint_fq.indicator measurableSet_Icc.compl
  have htail_rw : ∫ u, Aᶜ.indicator (fun u ↦ f (μ.quantile u)) u ∂betaMeasure α β ≤
      B * ∫ x : ℝ, f x ^ 2 := by
    rw [integral_betaMeasure_compl_Icc_eq_Ioo hk_pos hnk_pos]
    norm_num at hint_u_eq
    rw [← show ∫ u in Ioo (0 : ℝ) 1, f (μ.quantile u) = ∫ x : ℝ, f x ^ 2 by
      simpa [Real.rpow_one] using hint_u_eq, ← integral_const_mul]
    exact integral_mono hint_lhs (hint_Ioo.const_mul B) hpt
  have hB_eq : B * (∫ x : ℝ, f x ^ 2) =
      2 * (((k : ℝ) / (n : ℝ)) * (((n + 1 - k : ℕ) : ℝ) / (n : ℝ))) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (n : ℝ) * (∫ x : ℝ, f x ^ 2) *
        Real.exp (-2 * ((n : ℝ) - 1) * (ε - |p - ((k : ℝ) - 1) / ((n : ℝ) - 1)|) ^ 2) := by
    dsimp [B, α, β]; ring
  linarith [hsplit, htail_rw, hB_eq]

/-- Repaired `lem:Log_Term_bound` for `klGapK3` at endpoint `q = ∞, r = 1`. -/
theorem klGapK3_le_repaired_top {μ : Measure ℝ} {f : ℝ → ℝ}
    {p ε : ℝ} {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (hreg : HasRegularQuantileDensity μ f p)
    (hf2 : MemLp f 2 volume)
    (hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t)
    (hbdd : BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
      Icc (p - ε) (p + ε)))
    (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hmode : |p - ((k : ℝ) - 1) / ((n : ℝ) - 1)| ≤ ε)
    (_hlog : Integrable (fun u ↦ Real.log (f (μ.quantile u)))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ))) :
    klGapK3 μ f n k p ≤
      2 * |Real.log (f (μ.quantile p))| *
          Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
        logDensityDerivSup μ f p ε *
          Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
            ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
        2 * (((k : ℝ) / (n : ℝ)) * (((n + 1 - k : ℕ) : ℝ) / (n : ℝ))) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (n : ℝ) * (∫ x : ℝ, f x ^ 2) *
          Real.exp (-2 * ((n : ℝ) - 1) * (ε - |p - ((k : ℝ) - 1) / ((n : ℝ) - 1)|) ^ 2) :=
  (klGapK3_le_integral_posPart μ f n k p).trans
    (posPart_log_density_quantile_integral_le_top hk hkn hreg hf2 hderiv hbdd hcenter hmode)

/-! ### 4. `klGapK3 = O(1 / √n)` for All `m ∈ [2, ∞]` -/

private theorem sqrt_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    Real.sqrt x * Real.exp (-c * x) ≤ (1 / c) * (1 / Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have h1 : x * Real.exp (-c * x) ≤ 1 / c := by
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    have hexp := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * x)] :
      c * x ≤ Real.exp (c * x)) (by positivity : 0 ≤ 1 / c)
    rwa [← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at hexp
  calc Real.sqrt x * Real.exp (-c * x)
      = (Real.sqrt x * Real.sqrt x) * Real.exp (-c * x) * (1 / Real.sqrt x) := by
        field_simp [(Real.sqrt_pos.mpr hx0).ne']
    _ = x * Real.exp (-c * x) * (1 / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
    _ ≤ (1 / c) * (1 / Real.sqrt x) := mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem exp_neg_le_one_div_sqrt {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    Real.exp (-c * x) ≤ (1 / c) * (1 / Real.sqrt x) :=
  (le_mul_of_one_le_left (Real.exp_nonneg _)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx)).trans (sqrt_mul_exp_neg_le hc hx)

private theorem tendsto_shift_div_sub {n k : ℕ → ℕ} {p : ℝ} (a b : ℝ)
    (hn_lim : Tendsto n atTop atTop)
    (hratio : Tendsto (fun i : ℕ ↦ (k i : ℝ) / (n i : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun i : ℕ ↦ ((k i : ℝ) - a) / ((n i : ℝ) - b)) atTop (𝓝 p) := by
  have hn_r : Tendsto (fun i : ℕ ↦ (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_lim
  have hnum : Tendsto (fun i : ℕ ↦ ((k i : ℝ) - a) / (n i : ℝ)) atTop (𝓝 p) := by
    simpa [sub_div] using hratio.sub ((tendsto_const_nhds (x := a)).div_atTop hn_r)
  have hden : Tendsto (fun i : ℕ ↦ ((n i : ℝ) - b) / (n i : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun i : ℕ ↦ 1 - b / (n i : ℝ)) atTop (𝓝 1) := by
      simpa using
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := b)).div_atTop hn_r)
    refine hsub.congr' ?_
    filter_upwards [hn_lim.eventually (eventually_ge_atTop 1)] with i hi
    have hn_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hn_pos.ne']
  have hq : Tendsto (fun i : ℕ ↦ (((k i : ℝ) - a) / (n i : ℝ)) /
      (((n i : ℝ) - b) / (n i : ℝ))) atTop (𝓝 (p / 1)) := hnum.div hden one_ne_zero
  rw [div_one] at hq; refine hq.congr' ?_
  filter_upwards [hn_lim.eventually (eventually_gt_atTop (Nat.ceil |b| + 1))] with i hi
  have hn_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_r : (Nat.ceil |b| + 1 : ℝ) < (n i : ℝ) := by exact_mod_cast hi
  have hnb : (n i : ℝ) - b ≠ 0 := by linarith [Nat.le_ceil |b|, le_abs_self b, neg_le_abs b]
  field_simp [hn_pos.ne', hnb]

private theorem integrable_log_ratio_of_integrable {μ : Measure ℝ} {f : ℝ → ℝ} {p α β : ℝ}
    (hreg : HasRegularQuantileDensity μ f p) (hf_meas : AEStronglyMeasurable f volume)
    (hfp_pos : 0 < f (μ.quantile p)) (hα : 0 < α) (hβ : 0 < β)
    (hlog : Integrable (fun u ↦ Real.log (f (μ.quantile u))) (betaMeasure α β)) :
    Integrable (fun u ↦ Real.log (f (μ.quantile u) / f (μ.quantile p))) (betaMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hae := ae_pos_density_betaMeasure (α := α) (β := β) hreg.isProb hreg.density_nonneg
    hreg.withDensity_eq hf_meas
  refine (hlog.sub (integrable_const (Real.log (f (μ.quantile p))))).congr ?_
  filter_upwards [hae] with u hu; exact (Real.log_div hu.ne' hfp_pos.ne').symm

private theorem beta_orderStat_var_bias_le {n k : ℕ} {p C : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hn1 : 1 ≤ n) (hkn : k ≤ n + 1)
    (hC : |(k : ℝ) - (n : ℝ) * p| ≤ C) :
    Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
        ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) ≤
      Real.sqrt (1 + (C + 1) ^ 2) * (1 / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_le : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hkn
  have h1 : (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity,
      show (0 : ℝ) ≤ (n : ℝ) + 1 - (k : ℝ) by linarith]
  have hvar : (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) ≤
      1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have hbias_abs : |(k : ℝ) - ((n : ℝ) + 1) * p| ≤ C + 1 := by
    have h := abs_sub ((k : ℝ) - (n : ℝ) * p) p
    rw [abs_of_pos hp0,
      show (k : ℝ) - (n : ℝ) * p - p = (k : ℝ) - ((n : ℝ) + 1) * p by ring] at h
    linarith
  have hbias : ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2 ≤ (C + 1) ^ 2 / (n : ℝ) := by
    rw [show (k : ℝ) / ((n : ℝ) + 1) - p =
      ((k : ℝ) - ((n : ℝ) + 1) * p) / ((n : ℝ) + 1) by field_simp, div_pow,
      div_le_div_iff₀ (by positivity) hn_pos]
    have hsq : ((k : ℝ) - ((n : ℝ) + 1) * p) ^ 2 ≤ (C + 1) ^ 2 :=
      sq_abs ((k : ℝ) - ((n : ℝ) + 1) * p) ▸ pow_le_pow_left₀ (abs_nonneg _) hbias_abs 2
    exact mul_le_mul hsq (by nlinarith) hn_pos.le (sq_nonneg (C + 1))
  have hsum : (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) +
      ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2 ≤ (1 + (C + 1) ^ 2) / (n : ℝ) := by
    rw [add_div]; exact add_le_add hvar hbias
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_div (by positivity), div_eq_mul_one_div])

private theorem klGapK3_tail_betaPDF_le {α₀ β₀ α β p ε q₀ u : ℝ} {n N₀ : ℕ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 1 ≤ β₀) (ha_pos : 0 < α - α₀) (hb_pos : 0 < β - β₀)
    (hα2 : 2 ≤ α) (hβ2 : 2 ≤ β) (hsum : α + β - 1 = (n : ℝ))
    (hs_eq : (α - α₀) + (β - β₀) = (n : ℝ) - (N₀ : ℝ))
    (hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - (N₀ : ℝ)) (hq₀ : 0 < q₀)
    (hprod : q₀ ≤ (α / (n : ℝ)) * (β / (n : ℝ))) (hp0 : 0 < p) (hp1 : p < 1)
    (hu0_lo : p / 2 ≤ (α - α₀) / ((n : ℝ) - (N₀ : ℝ)))
    (hu0_hi : (α - α₀) / ((n : ℝ) - (N₀ : ℝ)) ≤ (1 + p) / 2)
    (hu0_c : |p - (α - α₀) / ((n : ℝ) - (N₀ : ℝ))| ≤ ε / 2)
    (hu : u ∈ Ioo (0 : ℝ) 1 ∩ (Icc (p - ε) (p + ε))ᶜ) :
    betaPDFReal α β u ≤ (beta α₀ β₀ * (p / 2) ^ (-(α₀ - 1)) * ((1 - p) / 2) ^ (-(β₀ - 1)) *
        (2 * q₀ ^ (-(1 / 2 : ℝ)))) *
        Real.sqrt (n : ℝ) * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) * betaPDFReal α₀ β₀ u := by
  set a := α - α₀; set b := β - β₀; set u₀ := a / (a + b)
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hα₀_pos : 0 < α₀ := by linarith
  have hβ₀_pos : 0 < β₀ := by linarith
  have hu0_eq : u₀ = (α - α₀) / ((n : ℝ) - (N₀ : ℝ)) := by dsimp [u₀, a, b]; rw [hs_eq]
  have hε : 0 ≤ ε := by linarith [abs_nonneg (p - (α - α₀) / ((n : ℝ) - (N₀ : ℝ)))]
  have hu0_pos : 0 < u₀ := by rw [hu0_eq]; linarith
  have hu0_lt1 : u₀ < 1 := by rw [hu0_eq]; linarith
  have h1u0 : 0 < 1 - u₀ := sub_pos.mpr hu0_lt1
  have hdist : ε / 2 ≤ |u - u₀| := by
    have h := sub_abs_le_abs_sub_of_notMem_Icc (u₀ := u₀) hu.2; rw [← hu0_eq] at hu0_c; linarith
  have hsq : ε ^ 2 / 4 ≤ (u - u₀) ^ 2 :=
    (by ring : ε ^ 2 / 4 = (ε / 2) ^ 2) ▸
      sq_abs (u - u₀) ▸ pow_le_pow_left₀ (by linarith) hdist 2
  have hm_tail :=
    mul_le_mul (by linarith : (n : ℝ) / 2 ≤ a + b) hsq (by positivity) (by positivity)
  have hker := (rpow_one_sub_rpow_le_mode_mul_exp ha_pos hb_pos hu.1.1 hu.1.2).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hm_tail] :
      -2 * (a + b) * (u - u₀) ^ 2 ≤ -(ε ^ 2 / 4) * (n : ℝ))) (by positivity))
  have h1' : u₀ ^ (-(α₀ - 1)) ≤ (p / 2) ^ (-(α₀ - 1)) := by
    rw [Real.rpow_neg hu0_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (hu0_eq ▸ hu0_lo) (by linarith))
  have h2' : (1 - u₀) ^ (-(β₀ - 1)) ≤ ((1 - p) / 2) ^ (-(β₀ - 1)) := by
    rw [Real.rpow_neg h1u0.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by rw [hu0_eq]; linarith) (by linarith))
  have hu0_pow : u₀ ^ a * (1 - u₀) ^ b ≤ (p / 2) ^ (-(α₀ - 1)) *
      ((1 - p) / 2) ^ (-(β₀ - 1)) * (u₀ ^ (α - 1) * (1 - u₀) ^ (β - 1)) := by
    have heq : u₀ ^ a * (1 - u₀) ^ b =
        u₀ ^ (-(α₀ - 1)) * (1 - u₀) ^ (-(β₀ - 1)) * (u₀ ^ (α - 1) * (1 - u₀) ^ (β - 1)) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hu0_pos, ← Real.rpow_add h1u0]
      congr 2 <;> [ (dsimp [a]; ring); (dsimp [b]; ring) ]
    exact heq.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h1' h2' (Real.rpow_nonneg h1u0.le _) (by positivity))
      (mul_nonneg (Real.rpow_nonneg hu0_pos.le _) (Real.rpow_nonneg h1u0.le _)))
  have hpdf_u0 : betaPDFReal α β u₀ ≤ 2 * q₀ ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ) := by
    have hm1 := betaPDFReal_le_mode_mul_exp (by linarith : 1 < α) (by linarith : 1 < β) (u := u₀)
    have hm2 := betaPDFReal_mode_le hα2 hβ2; dsimp only at hm1 hm2; rw [hsum] at hm2
    have hexp1 : Real.exp (-2 * (α + β - 2) * (u₀ - (α - 1) / (α + β - 2)) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hpr : ((α / (n : ℝ)) * (β / (n : ℝ))) ^ (-(1 / 2 : ℝ)) ≤ q₀ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hq₀ hprod (by norm_num)
    calc betaPDFReal α β u₀
        ≤ betaPDFReal α β ((α - 1) / (α + β - 2)) * 1 :=
          hm1.trans (mul_le_mul_of_nonneg_left hexp1 (betaPDFReal_nonneg hα_pos hβ_pos _))
      _ ≤ 2 * q₀ ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ) := by
          rw [mul_one]; exact hm2.trans (by gcongr)
  have hpdf_eq : betaPDFReal α β u =
      beta α₀ β₀ * betaPDFReal α₀ β₀ u * (u ^ a * (1 - u) ^ b / beta α β) := by
    rw [betaPDFReal, ite_eq_left ⟨hu.1.1, hu.1.2⟩, betaPDFReal, ite_eq_left ⟨hu.1.1, hu.1.2⟩,
      show u ^ (α - 1) = u ^ (α₀ - 1) * u ^ a by
        rw [← Real.rpow_add hu.1.1]; congr 1; dsimp [a]; ring,
      show (1 - u) ^ (β - 1) = (1 - u) ^ (β₀ - 1) * (1 - u) ^ b by
        rw [← Real.rpow_add (sub_pos.mpr hu.1.2)]; congr 1; dsimp [b]; ring]
    field_simp [(beta_pos hα₀_pos hβ₀_pos).ne', (beta_pos hα_pos hβ_pos).ne']
  have hstep2 : u₀ ^ a * (1 - u₀) ^ b / beta α β ≤
      (p / 2) ^ (-(α₀ - 1)) * ((1 - p) / 2) ^ (-(β₀ - 1)) *
        (2 * q₀ ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ)) :=
    ((div_le_div_of_nonneg_right hu0_pow (beta_pos hα_pos hβ_pos).le).trans_eq
      (by rw [betaPDFReal, ite_eq_left ⟨hu0_pos, hu0_lt1⟩]; ring)).trans
      (mul_le_mul_of_nonneg_left hpdf_u0 (by positivity))
  have hchain := ((div_le_div_of_nonneg_right hker (beta_pos hα_pos hβ_pos).le).trans_eq
    (by dsimp [u₀]; ring)).trans (mul_le_mul_of_nonneg_right hstep2 (Real.exp_nonneg _))
  rw [hpdf_eq]
  exact (mul_le_mul_of_nonneg_left hchain (mul_nonneg (beta_pos hα₀_pos hβ₀_pos).le
    (betaPDFReal_nonneg hα₀_pos hβ₀_pos u))).trans_eq (by ring)

private theorem klGapK3_isBigO_aux {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ} {m : ℝ≥0∞}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume) {n k : ℕ → ℕ} (hn_lim : Tendsto n atTop atTop)
    (hk_off : ∃ C : ℝ, ∀ᶠ i in atTop, |(k i : ℝ) - (n i : ℝ) * p| ≤ C)
    (hlog : ∀ᶠ i in atTop, Integrable (fun u ↦ Real.log (f (μ.quantile u)))
      (betaMeasure (k i : ℝ) ((n i + 1 - k i : ℕ) : ℝ))) :
    (fun i : ℕ ↦ klGapK3 μ f (n i) (k i) p) =O[atTop] (fun i : ℕ ↦ 1 / Real.sqrt (n i : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  have hf2 : MemLp f 2 volume := memLp_two_of_memLp_ge_two hm
    (integrable_of_eq_withDensity hreg.withDensity_eq
      hfm.aestronglyMeasurable.aemeasurable (ae_of_all _ hreg.density_nonneg)) hfm
  obtain ⟨ε, hε_pos, _, hreg_int, _, hbdd⟩ := exists_regular_quantile_interval hp0 hp1 hreg
  have hderiv : ∀ t ∈ Icc (p - ε) (p + ε), 0 < f (μ.quantile t) ∧
      HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t :=
    fun t ht ↦ ⟨(hreg_int t ht).1, (hreg_int t ht).2.2.2.2⟩
  obtain ⟨C, hC_ev⟩ := hk_off
  have hn_r : Tendsto (fun i : ℕ ↦ (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_lim
  have hratio_lim : Tendsto (fun i : ℕ ↦ (k i : ℝ) / (n i : ℝ)) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop hn_r)
    filter_upwards [hC_ev, hn_lim.eventually (eventually_ge_atTop 1)] with i hi hn1
    have hn_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, show (k i : ℝ) / (n i : ℝ) - p =
      ((k i : ℝ) - (n i : ℝ) * p) / (n i : ℝ) by field_simp [hn_pos.ne'], abs_div,
      abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hi hn_pos.le
  have hk_ev : ∀ᶠ i in atTop, 2 ≤ k i ∧ k i + 1 ≤ n i := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    filter_upwards [hn_r.eventually (eventually_ge_atTop (max (4 / p) (4 / (1 - p)))),
      hratio_lim.eventually
        (Ioo_mem_nhds (by linarith : p / 2 < p) (by linarith : p < (1 + p) / 2))] with i hn4 hr
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by
      linarith [le_max_left (4 / p) (4 / (1 - p)), show (0 : ℝ) < 4 / p by positivity]
    have h1 := (div_le_iff₀ hp0).mp ((le_max_left _ _).trans hn4)
    have h2 := (div_le_iff₀ h1p).mp ((le_max_right _ _).trans hn4)
    have h3 := (lt_div_iff₀ hn_pos).mp hr.1; have h4 := (div_lt_iff₀ hn_pos).mp hr.2
    exact ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ (k i : ℝ)),
      by exact_mod_cast (by linarith : (k i : ℝ) + 1 ≤ (n i : ℝ))⟩
  obtain ⟨i₀, ⟨hk0_2, hk0_n1⟩, hlog0⟩ := (hk_ev.and hlog).exists
  set α₀ : ℝ := (k i₀ : ℝ); set β₀ : ℝ := ((n i₀ + 1 - k i₀ : ℕ) : ℝ); set N₀ : ℕ := n i₀
  have hα₀_pos : 0 < α₀ := by change (0 : ℝ) < (k i₀ : ℝ); positivity
  have hβ₀_pos : 0 < β₀ := Nat.cast_pos.mpr (by omega)
  have hαβ₀ := beta_orderStat_sum_cast (by omega : k i₀ ≤ n i₀ + 1)
  set g : ℝ → ℝ := fun u ↦ Real.log (f (μ.quantile u) / f (μ.quantile p))
  have hfp_pos : 0 < f (μ.quantile p) := (hderiv p ⟨by linarith, by linarith⟩).1
  have hg_int0 := integrable_log_ratio_of_integrable hreg hfm.aestronglyMeasurable hfp_pos
    hα₀_pos hβ₀_pos hlog0
  set M₀ : ℝ := ∫ u, |g u| ∂betaMeasure α₀ β₀
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hmean_lim := tendsto_shift_div_sub 0 (-1) hn_lim hratio_lim
  simp only [sub_zero, sub_neg_eq_add] at hmean_lim
  have hmode_lim := tendsto_shift_div_sub 1 1 hn_lim hratio_lim
  have hu0_lim := tendsto_shift_div_sub α₀ (N₀ : ℝ) hn_lim hratio_lim
  set q₀ : ℝ := (p / 2) * ((1 - p) / 2); set c_exp : ℝ := ε ^ 2 / 4
  have hq₀_pos : 0 < q₀ := by positivity
  have hc_exp_pos : 0 < c_exp := by positivity
  set C_top : ℝ := 2 * |Real.log (f (μ.quantile p))| * (1 / (ε ^ 2 / 2)) +
    logDensityDerivSup μ f p ε * Real.sqrt (1 + (C + 1) ^ 2) +
    2 * q₀ ^ (-(1 / 2 : ℝ)) * (∫ x : ℝ, f x ^ 2) * (1 / (ε ^ 2 / 4))
  set C_tail_pdf : ℝ := beta α₀ β₀ * (p / 2) ^ (-(α₀ - 1)) * ((1 - p) / 2) ^ (-(β₀ - 1)) *
    (2 * q₀ ^ (-(1 / 2 : ℝ)))
  have hC_tail_nn : 0 ≤ C_tail_pdf := mul_nonneg (mul_nonneg (mul_nonneg
    (beta_pos hα₀_pos hβ₀_pos).le (by positivity)) (by positivity)) (by positivity)
  set C_bot : ℝ := logDensityDerivSup μ f p ε * Real.sqrt (1 + (C + 1) ^ 2) +
    C_tail_pdf * M₀ * (1 / c_exp)
  refine IsBigO.of_bound (max C_top C_bot) ?_
  filter_upwards [hk_ev, hC_ev, hlog,
    hratio_lim.eventually
      (Icc_mem_nhds (by linarith : p / 2 < p) (by linarith : p < (1 + p) / 2)),
    hmean_lim.eventually (Metric.closedBall_mem_nhds p (by positivity : 0 < ε / 2)),
    hmode_lim.eventually (Metric.closedBall_mem_nhds p (by positivity : 0 < ε / 2)),
    hu0_lim.eventually (Icc_mem_nhds (by linarith : p / 2 < p) (by linarith : p < (1 + p) / 2)),
    hu0_lim.eventually (Metric.closedBall_mem_nhds p (by positivity : 0 < ε / 2)),
    hn_lim.eventually (eventually_ge_atTop (2 * N₀ + 4)),
    hn_r.eventually (eventually_ge_atTop (2 * (α₀ + 1) / p)),
    hn_r.eventually (eventually_ge_atTop (2 * (β₀ + 1) / (1 - p)))] with
    i ⟨hk2, hkn1⟩ hCi hlogi hr1 hr2 hr3 hr4 hr5 hn_big hnb1 hnb2
  have hn1 : 1 ≤ n i := by omega
  have hn_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsqrt_pos : 0 < Real.sqrt (n i : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hcast := beta_orderStat_sum_cast (by omega : k i ≤ n i + 1)
  have hrnk_lo : (1 - p) / 2 ≤ ((n i + 1 - k i : ℕ) : ℝ) / (n i : ℝ) := by
    rw [show ((n i + 1 - k i : ℕ) : ℝ) = (n i : ℝ) + 1 - (k i : ℝ) by linarith,
      le_div_iff₀ hn_pos]
    linarith [(div_le_iff₀ hn_pos).mp hr1.2]
  have hα_ge : α₀ + 1 ≤ (k i : ℝ) := by
    have := (div_le_iff₀ hp0).mp hnb1; have := (le_div_iff₀ hn_pos).mp hr1.1; linarith
  have hβ_ge : β₀ + 1 ≤ ((n i + 1 - k i : ℕ) : ℝ) := by
    have := (div_le_iff₀ h1p).mp hnb2; have := (le_div_iff₀ hn_pos).mp hrnk_lo; linarith
  simp only [Real.dist_eq] at hr2 hr3 hr5; rw [abs_sub_comm] at hr2 hr3 hr5
  have hprod_lo : q₀ ≤ ((k i : ℝ) / (n i : ℝ)) * (((n i + 1 - k i : ℕ) : ℝ) / (n i : ℝ)) :=
    mul_le_mul hr1.1 hrnk_lo (by positivity) (by positivity)
  have hprod_rpow : (((k i : ℝ) / (n i : ℝ)) * (((n i + 1 - k i : ℕ) : ℝ) / (n i : ℝ))) ^
      (-(1 / 2 : ℝ)) ≤ q₀ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hq₀_pos hprod_lo (by norm_num)
  have hsqrt_vb := beta_orderStat_var_bias_le hp0 hp1 hn1 (by omega) hCi
  have hexp1 : Real.exp (-2 * ((n i : ℝ) + 2) * (ε - |p - (k i : ℝ) / ((n i : ℝ) + 1)|) ^ 2) ≤
      (1 / (ε ^ 2 / 2)) * (1 / Real.sqrt (n i : ℝ)) := by
    have hm := mul_le_mul (by linarith : (n i : ℝ) ≤ (n i : ℝ) + 2) (pow_le_pow_left₀
      (by positivity) (by linarith : ε / 2 ≤ ε - |p - (k i : ℝ) / ((n i : ℝ) + 1)|) 2)
      (by positivity) (by positivity)
    exact (Real.exp_le_exp.mpr (by linarith)).trans
      (exp_neg_le_one_div_sqrt (by positivity) hn_ge1)
  have hexp2 : Real.sqrt (n i : ℝ) *
      Real.exp (-2 * ((n i : ℝ) - 1) * (ε - |p - ((k i : ℝ) - 1) / ((n i : ℝ) - 1)|) ^ 2) ≤
      (1 / (ε ^ 2 / 4)) * (1 / Real.sqrt (n i : ℝ)) := by
    have hm := mul_le_mul (by linarith : (n i : ℝ) / 2 ≤ (n i : ℝ) - 1) (pow_le_pow_left₀
      (by positivity) (by linarith : ε / 2 ≤ ε - |p - ((k i : ℝ) - 1) / ((n i : ℝ) - 1)|) 2)
      (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (Real.sqrt_nonneg _)).trans (sqrt_mul_exp_neg_le (by positivity) hn_ge1)
  have hupper : klGapK3 μ f (n i) (k i) p ≤ C_top * (1 / Real.sqrt (n i : ℝ)) := by
    have hrep := klGapK3_le_repaired_top hk2 hkn1 hreg hf2 hderiv hbdd
      (by linarith) (by linarith) hlogi
    have ht1 := mul_le_mul_of_nonneg_left hexp1
      (by positivity : 0 ≤ 2 * |Real.log (f (μ.quantile p))|)
    have ht2 := mul_le_mul_of_nonneg_left hsqrt_vb (logDensityDerivSup_nonneg μ f p ε)
    have hsq_nn : 0 ≤ ∫ x : ℝ, f x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    set p_i := ((k i : ℝ) / (n i : ℝ)) * (((n i + 1 - k i : ℕ) : ℝ) / (n i : ℝ))
    set e_i :=
      Real.exp (-2 * ((n i : ℝ) - 1) * (ε - |p - ((k i : ℝ) - 1) / ((n i : ℝ) - 1)|) ^ 2)
    have hrem : 2 * p_i ^ (-(1 / 2 : ℝ)) * Real.sqrt (n i : ℝ) * (∫ x : ℝ, f x ^ 2) * e_i ≤
        2 * q₀ ^ (-(1 / 2 : ℝ)) * (∫ x : ℝ, f x ^ 2) * (1 / (ε ^ 2 / 4)) *
          (1 / Real.sqrt (n i : ℝ)) := by
      calc 2 * p_i ^ (-(1 / 2 : ℝ)) * Real.sqrt (n i : ℝ) * (∫ x : ℝ, f x ^ 2) * e_i
          = 2 * p_i ^ (-(1 / 2 : ℝ)) * (∫ x : ℝ, f x ^ 2) * (Real.sqrt (n i : ℝ) * e_i) := by
            ring
        _ ≤ 2 * q₀ ^ (-(1 / 2 : ℝ)) * (∫ x : ℝ, f x ^ 2) *
              ((1 / (ε ^ 2 / 4)) * (1 / Real.sqrt (n i : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_rpow zero_le_two) hsq_nn)
              hexp2 (by positivity) (by positivity)
        _ = _ := by ring
    dsimp [C_top]; linarith
  set α : ℝ := (k i : ℝ); set β : ℝ := ((n i + 1 - k i : ℕ) : ℝ)
  set A : Set ℝ := Icc (p - ε) (p + ε)
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα_pos hβ_pos
  have hg_abs_int : Integrable (fun u ↦ |g u|) (betaMeasure α β) :=
    (integrable_log_ratio_of_integrable hreg hfm.aestronglyMeasurable hfp_pos
      hα_pos hβ_pos hlogi).abs
  have hA_g : ∫ u, A.indicator (fun u ↦ |g u|) u ∂betaMeasure α β ≤
      logDensityDerivSup μ f p ε * Real.sqrt (1 + (C + 1) ^ 2) * (1 / Real.sqrt (n i : ℝ)) :=
    (integral_indicator_Icc_le_mvt (by omega) (by omega) hderiv hbdd hε_pos.le
      (hg_abs_int.indicator measurableSet_Icc) (fun _ _ ↦ le_rfl)).trans
      ((mul_le_mul_of_nonneg_left hsqrt_vb (logDensityDerivSup_nonneg μ f p ε)).trans_eq
        (by ring))
  have hAc_g : ∫ u, Aᶜ.indicator (fun u ↦ |g u|) u ∂betaMeasure α β ≤
      C_tail_pdf * M₀ * (1 / c_exp) * (1 / Real.sqrt (n i : ℝ)) := by
    have hn_half : (n i : ℝ) / 2 ≤ (n i : ℝ) - (N₀ : ℝ) := by
      have h : (2 * N₀ + 4 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn_big
      linarith
    have hpdf_pt : ∀ u ∈ Ioo (0 : ℝ) 1 ∩ Aᶜ, betaPDFReal α β u ≤
        C_tail_pdf * Real.sqrt (n i : ℝ) * Real.exp (-c_exp * (n i : ℝ)) * betaPDFReal α₀ β₀ u :=
      fun u hu ↦ klGapK3_tail_betaPDF_le
        (by change (1 : ℝ) ≤ (k i₀ : ℝ); exact_mod_cast (by omega : 1 ≤ k i₀))
        (by change (1 : ℝ) ≤ ((n i₀ + 1 - k i₀ : ℕ) : ℝ); exact_mod_cast
          (by omega : 1 ≤ n i₀ + 1 - k i₀))
        (by linarith) (by linarith) (by change (2 : ℝ) ≤ (k i : ℝ); exact_mod_cast hk2)
        (by change (2 : ℝ) ≤ ((n i + 1 - k i : ℕ) : ℝ); exact_mod_cast
          (by omega : 2 ≤ n i + 1 - k i))
        (by dsimp [α, β]; linarith) (by dsimp [α, β]; linarith) hn_half hq₀_pos hprod_lo hp0 hp1
        hr4.1 hr4.2 hr5 hu
    have hint_lhs : Integrable (fun u ↦ betaPDFReal α β u * Aᶜ.indicator (fun u ↦ |g u|) u)
        volume := by
      simp_rw [← smul_eq_mul, ← integrable_betaMeasure_iff hα_pos hβ_pos]
      exact hg_abs_int.indicator measurableSet_Icc.compl
    have hint_rhs : Integrable (fun u ↦ C_tail_pdf * Real.sqrt (n i : ℝ) *
        Real.exp (-c_exp * (n i : ℝ)) * (betaPDFReal α₀ β₀ u * |g u|)) volume :=
      ((integrable_betaMeasure_iff hα₀_pos hβ₀_pos).mp hg_int0.abs).const_mul _
    have hint_Ac_g : ∫ u, Aᶜ.indicator (fun u ↦ |g u|) u ∂betaMeasure α β ≤
        C_tail_pdf * Real.sqrt (n i : ℝ) * Real.exp (-c_exp * (n i : ℝ)) * M₀ := by
      rw [integral_betaMeasure_eq hα_pos hβ_pos]; simp_rw [smul_eq_mul]
      calc ∫ u, betaPDFReal α β u * Aᶜ.indicator (fun u ↦ |g u|) u
          ≤ ∫ u, C_tail_pdf * Real.sqrt (n i : ℝ) * Real.exp (-c_exp * (n i : ℝ)) *
              (betaPDFReal α₀ β₀ u * |g u|) := integral_mono hint_lhs hint_rhs fun u ↦ by
            have hr_nn : 0 ≤ C_tail_pdf * Real.sqrt (n i : ℝ) * Real.exp (-c_exp * (n i : ℝ)) *
                (betaPDFReal α₀ β₀ u * |g u|) :=
              mul_nonneg (by positivity)
                (mul_nonneg (betaPDFReal_nonneg hα₀_pos hβ₀_pos u) (abs_nonneg _))
            by_cases hu : u ∈ Ioo (0 : ℝ) 1
            · by_cases huA : u ∈ Aᶜ
              · rw [indicator_of_mem huA]
                exact (mul_le_mul_of_nonneg_right (hpdf_pt u ⟨hu, huA⟩)
                  (abs_nonneg _)).trans_eq (by ring)
              · rwa [indicator_of_notMem huA, mul_zero]
            · rwa [betaPDFReal_of_notMem hu, zero_mul]
        _ = C_tail_pdf * Real.sqrt (n i : ℝ) * Real.exp (-c_exp * (n i : ℝ)) * M₀ := by
            rw [integral_const_mul]; simp_rw [← smul_eq_mul]
            rw [← integral_betaMeasure_eq hα₀_pos hβ₀_pos]
    linarith [hint_Ac_g, mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_le hc_exp_pos hn_ge1)
      (mul_nonneg hC_tail_nn hM₀_nn)]
  have hlower : -(C_bot * (1 / Real.sqrt (n i : ℝ))) ≤ klGapK3 μ f (n i) (k i) p := by
    have habs_int : |klGapK3 μ f (n i) (k i) p| ≤ ∫ u, |g u| ∂betaMeasure α β := by
      rw [klGapK3_def]; exact abs_integral_le_integral_abs
    have hsplit_abs : ∫ u, |g u| ∂betaMeasure α β =
        (∫ u, A.indicator (fun u ↦ |g u|) u ∂betaMeasure α β) +
          ∫ u, Aᶜ.indicator (fun u ↦ |g u|) u ∂betaMeasure α β := by
      have hA_meas : MeasurableSet A := measurableSet_Icc
      rw [← integral_add (hg_abs_int.indicator hA_meas) (hg_abs_int.indicator hA_meas.compl)]
      congr 1; funext u; by_cases hu : u ∈ A <;> simp [hu]
    have hle_bot : ∫ u, |g u| ∂betaMeasure α β ≤ C_bot * (1 / Real.sqrt (n i : ℝ)) := by
      dsimp [C_bot]; linarith [hsplit_abs, hA_g, hAc_g]
    linarith [(abs_le.mp (habs_int.trans hle_bot)).1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsqrt_pos), abs_le]
  have h1 := mul_le_mul_of_nonneg_right (le_max_right C_top C_bot)
    (by positivity : 0 ≤ 1 / Real.sqrt (n i : ℝ))
  have h2 := mul_le_mul_of_nonneg_right (le_max_left C_top C_bot)
    (by positivity : 0 ≤ 1 / Real.sqrt (n i : ℝ))
  exact ⟨by linarith, by linarith⟩

/-- `klGapK3 = O(1 / √n)` for any bounded-offset central sequence `k n = n * p + O(1)` and any
`m ∈ [2, ∞]` with `MemLp f m volume` (`lem:Log_Term_bound`, `ISIT_2021_Extended_v4.tex:468`). -/
theorem klGapK3_isBigO_of_bounded_offset {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ} {m : ℝ≥0∞}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume)
    {k : ℕ → ℕ} (hk_off : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C)
    (hlog : ∀ᶠ n : ℕ in atTop,
      Integrable (fun u ↦ Real.log (f (μ.quantile u)))
        (betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ))) :
    (fun n : ℕ ↦ klGapK3 μ f n (k n) p) =O[atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) :=
  klGapK3_isBigO_aux hp0 hp1 hreg hm hfm tendsto_id hk_off hlog

/-- `klGapK3 = O(1 / √n)` along the floor quantile sequence `k n = ⌊n * p⌋₊`. -/
theorem klGapK3_isBigO_floor {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ} {m : ℝ≥0∞}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume)
    (hlog : ∀ᶠ n : ℕ in atTop,
      Integrable (fun u ↦ Real.log (f (μ.quantile u)))
        (betaMeasure (⌊(n : ℝ) * p⌋₊ : ℝ) ((n + 1 - ⌊(n : ℝ) * p⌋₊ : ℕ) : ℝ))) :
    (fun n : ℕ ↦ klGapK3 μ f n ⌊(n : ℝ) * p⌋₊ p) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  refine klGapK3_isBigO_of_bounded_offset hp0 hp1 hreg hm hfm ⟨1, ?_⟩ hlog
  filter_upwards with n
  have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0.le)
  have hlt := Nat.lt_floor_add_one ((n : ℝ) * p)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- `klGapK3 = O(1 / √n)` along rational subsequences `n = m * b`, `k = m * a` (`0 < a < b`). -/
theorem klGapK3_isBigO_rational {μ : Measure ℝ} {f : ℝ → ℝ} {a b : ℕ} {m_lp : ℝ≥0∞}
    (ha : 0 < a) (hab : a < b) (hreg : HasRegularQuantileDensity μ f ((a : ℝ) / (b : ℝ)))
    (hm : 2 ≤ m_lp) (hfm : MemLp f m_lp volume)
    (hlog : ∀ᶠ m : ℕ in atTop,
      Integrable (fun u ↦ Real.log (f (μ.quantile u)))
        (betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ))) :
    (fun m : ℕ ↦ klGapK3 μ f (m * b) (m * a) ((a : ℝ) / (b : ℝ))) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt ((m * b : ℕ) : ℝ)) := by
  have hb : 0 < b := lt_trans ha hab
  have hp0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
  have hp1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hab)
  have ht : Tendsto (fun m : ℕ ↦ m * b) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_right m hb)⟩
  refine klGapK3_isBigO_aux hp0 hp1 hreg hm hfm ht ⟨0, ?_⟩ hlog
  filter_upwards with m
  have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  rw [show ((m * a : ℕ) : ℝ) - ((m * b : ℕ) : ℝ) * ((a : ℝ) / (b : ℝ)) = 0 by
    push_cast; field_simp [hb_ne]; ring, abs_zero]

end Papers.arxiv_2205_04621
