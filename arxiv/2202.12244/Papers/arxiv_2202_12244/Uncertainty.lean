module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, Carlo Cattani,
   "Linear canonical wavelet transform and the associated uncertainty principles",
   arXiv:2202.12244 (v1), https://arxiv.org/abs/2202.12244. Original paper copyright (c) 2022
   Bivek Gupta, Amit K. Verma, Carlo Cattani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2202_12244.Basic

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Uncertainty Principles for the Linear Canonical Wavelet Transform

Formalization of Section 4 of Bivek Gupta, Amit K. Verma, and Carlo Cattani,
*Linear canonical wavelet transform and the associated uncertainty principles*
(`arXiv:2202.12244v1`):

* `eLpNorm_lcwt_top_le`, `memLp_lcwt_top`, `memLp_lcwt_of_ge_two`,
  `integral_norm_rpow_lcwt_le`, `eLpNorm_lcwt_le`: `Lᵖ(ℝ⁺ × ℝ)` bounds for `p ∈ [2, ∞]`
  (Lemma 4.1, Equations `(4.1)`–`(4.2)`).
* `donoho_stark_lcwt`, `donoho_stark_lcwt_real`: Donoho–Stark uncertainty principle for the
  LCWT (Theorem 4.1).
* `one_sub_sq_mul_norm_sq_le_volume_rpow_mul_eLpNorm_four`,
  `one_sub_sq_mul_norm_sq_le_volume_mul_eLpNorm_top`, `donoho_stark_lcwt_L4`,
  `donoho_stark_lcwt_LTop`: joint time and LCWT-domain Donoho–Stark uncertainty bounds
  (Corollaries 4.1 and 4.2).
* `lieb_lcwt`, `lieb_lcwt_real`, `lieb_lcwt_L4`, `lieb_lcwt_LTop`: Lieb's uncertainty principle
  for the LCWT and its `L⁴` and `L^∞` time-domain corollaries (Theorem 4.2, Corollaries 4.3
  and 4.4).

-/

public section
noncomputable section

namespace Papers.arxiv_2202_12244

open MeasureTheory Set
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Real

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Private measure and `Lᵖ` helpers -/

private lemma ae_fst_pos_lcwtMeasure : ∀ᵐ q : ℝ × ℝ ∂lcwtMeasure, 0 < q.1 := by
  rw [lcwtMeasure_eq_restrict_volume]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod .univ)] with q hq
  exact hq.1

private lemma integral_norm_sq_lp_lcwt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ∫ x : α, ‖(g : α → ℂ) x‖ ^ 2 ∂μ = ‖g‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) g, L2.inner_def]
  have hcongr : (fun x : α ↦ ⟪(g : α → ℂ) x, (g : α → ℂ) x⟫_ℂ) =
      fun x : α ↦ ((‖(g : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hcongr]
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
    (congr_arg Complex.re (integral_complex_ofReal (f := fun x : α ↦ ‖(g : α → ℂ) x‖ ^ 2))).symm

private lemma integrable_norm_sq_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    Integrable (fun q : ℝ × ℝ ↦ ‖lcwt M ψ f q.1 q.2‖ ^ 2) lcwtMeasure :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_lcwt M ψ f)).mp
    (memLp_lcwt hB hψ f)

private lemma integral_norm_sq_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    ∫ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ ^ 2 ∂lcwtMeasure =
      (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ 2 := by
  have hcongr : ∫ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ ^ 2 ∂lcwtMeasure =
      ∫ q : ℝ × ℝ, ‖(lcwtLp M ψ f : ℝ × ℝ → ℂ) q‖ ^ 2 ∂lcwtMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lcwtLp hB hψ f] with q hq
    rw [hq]
  have hc_nonneg : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have hpos := hψ.waveletConst_pos
    positivity
  rw [hcongr, integral_norm_sq_lp_lcwt, norm_lcwtLp hB hψ f, mul_pow, Real.sq_sqrt hc_nonneg]

private lemma eLpNorm_toReal_ofReal_eq_integral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g μ) {p : ℝ} (hp : 0 < p)
    (hint : Integrable (fun x : α ↦ ‖g x‖ ^ p) μ) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal = (∫ x : α, ‖g x‖ ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]
  have hlint : ∫⁻ x : α, ‖g x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x : α, ‖g x‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hint0 : 0 ≤ ∫ x : α, ‖g x‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint0]

private lemma rpow_le_mul_sq_of_le {x C p : ℝ} (hx0 : 0 ≤ x) (hxC : x ≤ C) (hp : 2 ≤ p) :
    x ^ p ≤ C ^ (p - 2) * x ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hp_pos.ne', zero_pow two_ne_zero, mul_zero]
  · have hsplit : x ^ p = x ^ (p - 2) * x ^ 2 := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos, Nat.cast_ofNat, sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx_pos.le hxC hp2) (sq_nonneg x)

/-! ### Lemma 4.1: `Lᵖ(ℝ⁺ × ℝ)` bounds for `p ∈ [2, ∞]` -/

section LpBounds

/-- Uniform `L^∞(ℝ⁺ × ℝ)` bound `‖W^M_ψ f‖_∞ ≤ ‖ψ‖ ‖f‖` (Lemma 4.1, Equation `(4.2)`). -/
theorem eLpNorm_lcwt_top_le (M : SL(2, ℝ)) (ψ f : L2R) :
    eLpNorm (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) ⊤ lcwtMeasure ≤
      ENNReal.ofReal (‖ψ‖ * ‖f‖) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_lcwt M ψ f)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_fst_pos_lcwtMeasure] with q hq
  exact norm_lcwt_le M ψ f hq q.2

/-- Membership of `W^M_ψ f` in `L^∞(ℝ⁺ × ℝ, dadb)` (Lemma 4.1). -/
theorem memLp_lcwt_top (M : SL(2, ℝ)) (ψ f : L2R) :
    MemLp (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) ⊤ lcwtMeasure := by
  refine memLp_top_of_bound (aestronglyMeasurable_lcwt M ψ f) (‖ψ‖ * ‖f‖) ?_
  filter_upwards [ae_fst_pos_lcwtMeasure] with q hq
  exact norm_lcwt_le M ψ f hq q.2

/-- Integrability of `‖(W^M_ψ f)(a, b)‖^p` with respect to `lcwtMeasure` for `2 ≤ p`. -/
theorem integrable_norm_rpow_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun q : ℝ × ℝ ↦ ‖lcwt M ψ f q.1 q.2‖ ^ p) lcwtMeasure := by
  have hasm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ‖lcwt M ψ f q.1 q.2‖ ^ p) lcwtMeasure :=
    ((aestronglyMeasurable_lcwt M ψ f).norm.aemeasurable.pow_const p).aestronglyMeasurable
  refine ((integrable_norm_sq_lcwt hB hψ f).const_mul ((‖ψ‖ * ‖f‖) ^ (p - 2))).mono' hasm ?_
  filter_upwards [ae_fst_pos_lcwtMeasure] with q hq
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact rpow_le_mul_sq_of_le (norm_nonneg _) (norm_lcwt_le M ψ f hq q.2) hp

/-- Membership of `W^M_ψ f` in `Lᵖ(ℝ⁺ × ℝ, dadb)` for all `p ∈ [2, ∞]` (Lemma 4.1). -/
theorem memLp_lcwt_of_ge_two {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    MemLp (fun q : ℝ × ℝ ↦ lcwt M ψ f q.1 q.2) p lcwtMeasure := by
  by_cases hptop : p = ⊤
  · rw [hptop]
    exact memLp_lcwt_top M ψ f
  · have hr : 2 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hptop hp
    have hr_pos : 0 < p.toReal := by linarith
    have hint := integrable_norm_rpow_lcwt hB hψ f hr
    rw [← ENNReal.ofReal_toReal hptop]
    unfold MemLp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_lcwt M ψ f),
      ENNReal.toReal_ofReal hr_pos.le]
    have hlint : ∫⁻ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ₑ ^ p.toReal ∂lcwtMeasure =
        ENNReal.ofReal (∫ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ ^ p.toReal ∂lcwtMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun q ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
    rw [hlint]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- `p`-th moment bound `∫ ‖W^M_ψ f‖^p dadb ≤ (2π |B| C_{ψ,M}) ‖f‖^p ‖ψ‖^{p-2}` for `2 ≤ p`. -/
theorem integral_norm_rpow_lcwt_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) {p : ℝ} (hp : 2 ≤ p) :
    ∫ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ ^ p ∂lcwtMeasure ≤
      (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ p * ‖ψ‖ ^ (p - 2) := by
  have hp_pos : 0 < p := by linarith
  have hint_mono : ∫ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ ^ p ∂lcwtMeasure ≤
      (‖ψ‖ * ‖f‖) ^ (p - 2) * ∫ q : ℝ × ℝ, ‖lcwt M ψ f q.1 q.2‖ ^ 2 ∂lcwtMeasure := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_norm_rpow_lcwt hB hψ f hp)
      ((integrable_norm_sq_lcwt hB hψ f).const_mul _) ?_
    filter_upwards [ae_fst_pos_lcwtMeasure] with q hq
    exact rpow_le_mul_sq_of_le (norm_nonneg _) (norm_lcwt_le M ψ f hq q.2) hp
  refine hint_mono.trans ?_
  rw [integral_norm_sq_lcwt hB hψ f, Real.mul_rpow (norm_nonneg ψ) (norm_nonneg f)]
  by_cases hf : f = 0
  · simp [hf, hp_pos.ne']
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hf_pow : ‖f‖ ^ (p - 2) * ‖f‖ ^ 2 = ‖f‖ ^ p := by
      rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_add hf_pos, Nat.cast_ofNat, sub_add_cancel]
    calc
      ‖ψ‖ ^ (p - 2) * ‖f‖ ^ (p - 2) *
          ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ 2)
        = (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) *
            (‖f‖ ^ (p - 2) * ‖f‖ ^ 2) * ‖ψ‖ ^ (p - 2) := by ring
      _ ≤ (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ p * ‖ψ‖ ^ (p - 2) := by
          rw [hf_pow]

/-- `Lᵖ(ℝ⁺ × ℝ)` norm bound `‖W^M_ψ f‖_p ≤ (2π |B| C_{ψ,M})^{1/p} ‖f‖ ‖ψ‖^{1 - 2/p}` for `2 ≤ p`
(Lemma 4.1, Equation `(4.1)`). -/
theorem eLpNorm_lcwt_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (fun q : ℝ × ℝ ↦ lcwt M ψ f q.1 q.2) (ENNReal.ofReal p) lcwtMeasure).toReal ≤
      (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) ^ (1 / p) * ‖f‖ * ‖ψ‖ ^ (1 - 2 / p) := by
  have hp_pos : 0 < p := by linarith
  have hc_nonneg : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have hpos := hψ.waveletConst_pos
    positivity
  rw [eLpNorm_toReal_ofReal_eq_integral_rpow (aestronglyMeasurable_lcwt M ψ f) hp_pos
    (integrable_norm_rpow_lcwt hB hψ f hp)]
  refine (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (integral_norm_rpow_lcwt_le hB hψ f hp) (by positivity)).trans ?_
  rw [Real.mul_rpow (mul_nonneg hc_nonneg (Real.rpow_nonneg (norm_nonneg f) p))
      (Real.rpow_nonneg (norm_nonneg ψ) (p - 2)),
    Real.mul_rpow hc_nonneg (Real.rpow_nonneg (norm_nonneg f) p),
    ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul (norm_nonneg ψ),
    show (p - 2) * (1 / p) = 1 - 2 / p by field_simp [hp_pos.ne']]

end LpBounds

/-! ### Theorem 4.1 and Corollaries 4.1–4.2: Donoho–Stark Uncertainty Principle -/

section DonohoStark

private lemma one_sub_sq_mul_lcwt_energy_le_setIntegral {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0)
    {ψ : L2R} (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) {ε : ℝ} {Ω : Set (ℝ × ℝ)}
    (hconc : IsEpsConcentrated lcwtMeasure ε Ω (lcwtLp M ψ f)) :
    (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε ^ 2)) * ‖f‖ ^ 2 ≤
      ∫ q in Ω, ‖lcwt M ψ f q.1 q.2‖ ^ 2 ∂lcwtMeasure := by
  have h1 := hconc.one_sub_sq_mul_norm_sq_le_integral
  have hc_nonneg : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have hpos := hψ.waveletConst_pos
    positivity
  rw [norm_lcwtLp hB hψ f, mul_pow, Real.sq_sqrt hc_nonneg] at h1
  have hcongr : ∫ q in Ω, ‖(lcwtLp M ψ f : ℝ × ℝ → ℂ) q‖ ^ 2 ∂lcwtMeasure =
      ∫ q in Ω, ‖lcwt M ψ f q.1 q.2‖ ^ 2 ∂lcwtMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_lcwtLp hB hψ f)] with q hq
    rw [hq]
  linarith [h1, hcongr]

/-- Real-valued Donoho–Stark uncertainty principle on finite-measure `Ω` (Theorem 4.1). -/
theorem donoho_stark_lcwt_real {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {f : L2R} (hf : f ≠ 0) {ε : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : lcwtMeasure Ω ≠ ⊤)
    (hconc : IsEpsConcentrated lcwtMeasure ε Ω (lcwtLp M ψ f)) :
    2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε ^ 2) ≤
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 := by
  have : IsFiniteMeasure (lcwtMeasure.restrict Ω) := ⟨by simpa using hΩ.lt_top⟩
  have hbound : ∫ q in Ω, ‖lcwt M ψ f q.1 q.2‖ ^ 2 ∂lcwtMeasure ≤
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := by
    have hint_lhs : Integrable (fun q : ℝ × ℝ ↦ ‖lcwt M ψ f q.1 q.2‖ ^ 2)
        (lcwtMeasure.restrict Ω) := (integrable_norm_sq_lcwt hB hψ f).integrableOn
    have hle := integral_mono_ae hint_lhs (integrable_const (‖ψ‖ ^ 2 * ‖f‖ ^ 2)) (by
      filter_upwards [ae_restrict_of_ae ae_fst_pos_lcwtMeasure] with q hq
      calc
        ‖lcwt M ψ f q.1 q.2‖ ^ 2 ≤ (‖ψ‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_lcwt_le M ψ f hq q.2) 2
        _ = ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := by ring)
    simpa [Measure.real_def, mul_assoc] using hle
  have hcomb := (one_sub_sq_mul_lcwt_energy_le_setIntegral hB hψ f hconc).trans hbound
  have hf_sq_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  exact le_of_mul_le_mul_right hcomb hf_sq_pos

/-- Donoho–Stark uncertainty principle for the LCWT (Theorem 4.1, Equation `(4.4)`):
`2π |B| C_{ψ,M} (1 - ε²) ≤ |Ω| ‖ψ‖²`. -/
theorem donoho_stark_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {f : L2R} (hf : f ≠ 0) {ε : ℝ} {Ω : Set (ℝ × ℝ)}
    (hconc : IsEpsConcentrated lcwtMeasure ε Ω (lcwtLp M ψ f)) :
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε ^ 2)) ≤
      lcwtMeasure Ω * ENNReal.ofReal (‖ψ‖ ^ 2) := by
  by_cases hΩ : lcwtMeasure Ω = ⊤
  · have hψ_ne : ENNReal.ofReal (‖ψ‖ ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hψ.ne_zero))).ne'
    rw [hΩ, ENNReal.top_mul hψ_ne]
    exact le_top
  · refine (ENNReal.ofReal_le_ofReal (donoho_stark_lcwt_real hB hψ hf hΩ hconc)).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΩ]

/-- Time-domain `L⁴` concentration bound `(1 - ε_E²) ‖f‖² ≤ m(E)^{1/2} ‖f‖_{L⁴}²`
(Equation `(4.7)`). -/
theorem one_sub_sq_mul_norm_sq_le_volume_rpow_mul_eLpNorm_four {εE : ℝ} {E : Set ℝ} {f : L2R}
    (hconc : IsEpsConcentrated volume εE E f) (hf4 : MemLp f 4 volume) :
    ENNReal.ofReal ((1 - εE ^ 2) * ‖f‖ ^ 2) ≤
      volume E ^ (1 / 2 : ℝ) * eLpNorm f 4 volume ^ 2 := by
  have hint_sq : Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h1 : ENNReal.ofReal ((1 - εE ^ 2) * ‖f‖ ^ 2) ≤
      ∫⁻ x in E, ‖(f : ℝ → ℂ) x‖ₑ ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal hconc.one_sub_sq_mul_norm_sq_le_integral).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E)
    ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
    (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) _)
    ((Lp.aestronglyMeasurable f).restrict.eNorm.pow_const 2)
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] at hholder
  have h4 : (∫⁻ x in E, (‖(f : ℝ → ℂ) x‖ₑ ^ 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      eLpNorm f 4 volume ^ 2 := by
    have hmono : ∫⁻ x in E, (‖(f : ℝ → ℂ) x‖ₑ ^ 2) ^ (2 : ℝ) ≤
        ∫⁻ x : ℝ, ‖(f : ℝ → ℂ) x‖ₑ ^ (4 : ℝ) := by
      refine (setLIntegral_le_lintegral E _).trans_eq ?_
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
      norm_num
    refine (ENNReal.rpow_le_rpow hmono (by positivity)).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf4.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  exact h1.trans (hholder.trans (by gcongr))

/-- Time-domain `L^∞` concentration bound `(1 - ε_E²) ‖f‖² ≤ m(E) ‖f‖_{L^∞}²`
(Equation `(4.9)`). -/
theorem one_sub_sq_mul_norm_sq_le_volume_mul_eLpNorm_top {εE : ℝ} {E : Set ℝ} {f : L2R}
    (hconc : IsEpsConcentrated volume εE E f) (hftop : MemLp f ⊤ volume) :
    ENNReal.ofReal ((1 - εE ^ 2) * ‖f‖ ^ 2) ≤ volume E * eLpNorm f ⊤ volume ^ 2 := by
  have hint_sq : Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h1 : ENNReal.ofReal ((1 - εE ^ 2) * ‖f‖ ^ 2) ≤
      ∫⁻ x in E, ‖(f : ℝ → ℂ) x‖ₑ ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal hconc.one_sub_sq_mul_norm_sq_le_integral).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hae : ∀ᵐ x ∂volume.restrict E,
      ‖(f : ℝ → ℂ) x‖ₑ ^ 2 ≤ eLpNorm f ⊤ volume ^ 2 := by
    filter_upwards [ae_restrict_of_ae (eNorm_ae_le_eLpNormEssSup (f : ℝ → ℂ) volume)] with x hx
    rw [eLpNorm_exponent_top hftop.aestronglyMeasurable]
    exact pow_le_pow_left' hx 2
  refine h1.trans ((lintegral_mono_ae hae).trans_eq ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

private lemma one_sub_sq_mul_norm_sq_sq_le_volume_mul_eLpNorm_four_pow_four {εE : ℝ} {E : Set ℝ}
    {f : L2R} (hconc : IsEpsConcentrated volume εE E f) (hf4 : MemLp f 4 volume) :
    ENNReal.ofReal (((1 - εE ^ 2) * ‖f‖ ^ 2) ^ 2) ≤ volume E * eLpNorm f 4 volume ^ 4 := by
  have heps : 0 ≤ (1 - εE ^ 2) * ‖f‖ ^ 2 :=
    mul_nonneg (by nlinarith [hconc.eps_nonneg, hconc.eps_lt_one]) (sq_nonneg ‖f‖)
  rw [ENNReal.ofReal_pow heps]
  refine (pow_le_pow_left'
    (one_sub_sq_mul_norm_sq_le_volume_rpow_mul_eLpNorm_four hconc hf4) 2).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

/-- Joint `L⁴` Donoho–Stark uncertainty inequality (Corollary 4.1, `\label{P3D1}`). -/
theorem donoho_stark_lcwt_L4 {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) (hf4 : MemLp f 4 volume)
    {εE εΩ : ℝ} {E : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hconcE : IsEpsConcentrated volume εE E f)
    (hconcΩ : IsEpsConcentrated lcwtMeasure εΩ Ω (lcwtLp M ψ f)) :
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
      (1 - εΩ ^ 2) * (1 - εE ^ 2) ^ 2 * ‖f‖ ^ 4) ≤
      lcwtMeasure Ω * volume E * ENNReal.ofReal (‖ψ‖ ^ 2) * eLpNorm f 4 volume ^ 4 := by
  by_cases hf : f = 0
  · simp [hf]
  · have hc1 : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * (1 - εΩ ^ 2) := by
      have hc := hψ.waveletConst_pos
      have : 0 < 1 - εΩ ^ 2 := by nlinarith [hconcΩ.eps_nonneg, hconcΩ.eps_lt_one]
      positivity
    have hprod := mul_le_mul' (donoho_stark_lcwt hB hψ hf hconcΩ)
      (one_sub_sq_mul_norm_sq_sq_le_volume_mul_eLpNorm_four_pow_four hconcE hf4)
    rw [← ENNReal.ofReal_mul hc1] at hprod
    refine (le_of_eq ?_).trans (hprod.trans_eq ?_)
    · congr 1
      ring
    · ring

/-- Joint `L^∞` Donoho–Stark uncertainty inequality (Corollary 4.2, `\label{P3D2}`). -/
theorem donoho_stark_lcwt_LTop {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) (hftop : MemLp f ⊤ volume)
    {εE εΩ : ℝ} {E : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hconcE : IsEpsConcentrated volume εE E f)
    (hconcΩ : IsEpsConcentrated lcwtMeasure εΩ Ω (lcwtLp M ψ f)) :
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
      (1 - εΩ ^ 2) * (1 - εE ^ 2) * ‖f‖ ^ 2) ≤
      lcwtMeasure Ω * volume E * ENNReal.ofReal (‖ψ‖ ^ 2) * eLpNorm f ⊤ volume ^ 2 := by
  by_cases hf : f = 0
  · simp [hf]
  · have hc1 : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * (1 - εΩ ^ 2) := by
      have hc := hψ.waveletConst_pos
      have : 0 < 1 - εΩ ^ 2 := by nlinarith [hconcΩ.eps_nonneg, hconcΩ.eps_lt_one]
      positivity
    have hprod := mul_le_mul' (donoho_stark_lcwt hB hψ hf hconcΩ)
      (one_sub_sq_mul_norm_sq_le_volume_mul_eLpNorm_top hconcE hftop)
    rw [← ENNReal.ofReal_mul hc1] at hprod
    refine (le_of_eq ?_).trans (hprod.trans_eq ?_)
    · congr 1
      ring
    · ring

end DonohoStark

/-! ### Theorem 4.2 and Corollaries 4.3–4.4: Lieb's Uncertainty Principle -/

section Lieb

/-- Real-valued Lieb uncertainty principle on finite-measure `Ω` (Theorem 4.2). -/
theorem lieb_lcwt_real {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {f : L2R} (hf : f ≠ 0) {ε p : ℝ} (hp : 2 < p)
    {Ω : Set (ℝ × ℝ)} (hΩ : lcwtMeasure Ω ≠ ⊤)
    (hconc : IsEpsConcentrated lcwtMeasure ε Ω (lcwtLp M ψ f)) :
    2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε ^ 2) ^ (p / (p - 2)) ≤
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp
  let q : ℝ := p / (p - 2)
  let r : ℝ := p / 2
  have hq_pos : 0 < q := div_pos hp_pos hp2_pos
  have hr_pos : 0 < r := by positivity
  have hq_gt_one : 1 < q := (one_lt_div hp2_pos).mpr (by linarith)
  have hconj : q.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨hq_gt_one, by
    dsimp only [q, r]
    field_simp [hp_pos.ne', hp2_pos.ne']
    ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (lcwtMeasure.restrict Ω) hconj
    (aemeasurable_const : AEMeasurable (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) _)
    ((aestronglyMeasurable_lcwt M ψ f).restrict.eNorm.pow_const (2 : ℝ))
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] at hholder
  have hlhs_lint : ∫⁻ z in Ω, ‖lcwt M ψ f z.1 z.2‖ₑ ^ (2 : ℝ) ∂lcwtMeasure =
      ENNReal.ofReal (∫ z in Ω, ‖lcwt M ψ f z.1 z.2‖ ^ 2 ∂lcwtMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_lcwt hB hψ f).integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hrhs_lint : (∫⁻ z in Ω, (‖lcwt M ψ f z.1 z.2‖ₑ ^ (2 : ℝ)) ^ r ∂lcwtMeasure) ^ (1 / r) ≤
      ENNReal.ofReal (∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure) ^ (1 / r) := by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine (setLIntegral_le_lintegral Ω _).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_lcwt hB hψ f hp.le)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.rpow_mul, ← ofReal_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    congr 1
    dsimp only [r]
    ring
  have henn : ENNReal.ofReal (∫ z in Ω, ‖lcwt M ψ f z.1 z.2‖ ^ 2 ∂lcwtMeasure) ≤
      lcwtMeasure Ω ^ (1 / q) *
        ENNReal.ofReal (∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure) ^ (1 / r) := by
    rw [← hlhs_lint]
    exact hholder.trans (by gcongr)
  have hreal_holder : ∫ z in Ω, ‖lcwt M ψ f z.1 z.2‖ ^ 2 ∂lcwtMeasure ≤
      (lcwtMeasure Ω).toReal ^ (1 / q) *
        (∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure) ^ (1 / r) := by
    have hfin : lcwtMeasure Ω ^ (1 / q) *
        ENNReal.ofReal (∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure) ^ (1 / r) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have hto := ENNReal.toReal_mono hfin henn
    have hint2_nn : 0 ≤ ∫ z in Ω, ‖lcwt M ψ f z.1 z.2‖ ^ 2 ∂lcwtMeasure :=
      setIntegral_nonneg_of_ae (.of_forall fun _ ↦ sq_nonneg _)
    have hintp_nn : 0 ≤ ∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rwa [ENNReal.toReal_ofReal hint2_nn, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hintp_nn] at hto
  set C : ℝ := 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ
  have hC_pos : 0 < C := by
    have hpos := hψ.waveletConst_pos
    positivity
  have hupper_p : (∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure) ^ (1 / r) ≤
      C ^ (2 / p) * ‖f‖ ^ 2 * ‖ψ‖ ^ (2 * (p - 2) / p) := by
    have h1r : 1 / r = 2 / p := by dsimp only [r]; field_simp [hp_pos.ne']
    rw [h1r]
    refine (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (integral_norm_rpow_lcwt_le hB hψ f hp.le) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg f) p))
        (Real.rpow_nonneg (norm_nonneg ψ) (p - 2)),
      Real.mul_rpow hC_pos.le (Real.rpow_nonneg (norm_nonneg f) p),
      ← Real.rpow_mul (norm_nonneg f), ← Real.rpow_mul (norm_nonneg ψ),
      show p * (2 / p) = (2 : ℕ) by norm_num; field_simp [hp_pos.ne'],
      Real.rpow_natCast,
      show (p - 2) * (2 / p) = 2 * (p - 2) / p by ring]
  have hchain : (C * (1 - ε ^ 2)) * ‖f‖ ^ 2 ≤
      ((lcwtMeasure Ω).toReal ^ (1 / q) * C ^ (2 / p) * ‖ψ‖ ^ (2 * (p - 2) / p)) * ‖f‖ ^ 2 := by
    calc
      (C * (1 - ε ^ 2)) * ‖f‖ ^ 2
        ≤ ∫ z in Ω, ‖lcwt M ψ f z.1 z.2‖ ^ 2 ∂lcwtMeasure :=
          one_sub_sq_mul_lcwt_energy_le_setIntegral hB hψ f hconc
      _ ≤ (lcwtMeasure Ω).toReal ^ (1 / q) *
            (∫ z : ℝ × ℝ, ‖lcwt M ψ f z.1 z.2‖ ^ p ∂lcwtMeasure) ^ (1 / r) := hreal_holder
      _ ≤ (lcwtMeasure Ω).toReal ^ (1 / q) *
            (C ^ (2 / p) * ‖f‖ ^ 2 * ‖ψ‖ ^ (2 * (p - 2) / p)) :=
          mul_le_mul_of_nonneg_left hupper_p (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = ((lcwtMeasure Ω).toReal ^ (1 / q) * C ^ (2 / p) * ‖ψ‖ ^ (2 * (p - 2) / p)) *
            ‖f‖ ^ 2 := by ring
  have hcancel_f := le_of_mul_le_mul_right hchain (sq_pos_of_pos (norm_pos_iff.mpr hf))
  have hC_split : C = C ^ ((p - 2) / p) * C ^ (2 / p) := by
    rw [← Real.rpow_add hC_pos,
      show (p - 2) / p + 2 / p = 1 by field_simp [hp_pos.ne']; ring, Real.rpow_one]
  have hcancel_C : C ^ ((p - 2) / p) * (1 - ε ^ 2) ≤
      ((lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2) ^ ((p - 2) / p) := by
    have hmul : (C ^ ((p - 2) / p) * (1 - ε ^ 2)) * C ^ (2 / p) ≤
        (((lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2) ^ ((p - 2) / p)) * C ^ (2 / p) := by
      have h1q : 1 / q = (p - 2) / p := by dsimp only [q]; field_simp [hp_pos.ne', hp2_pos.ne']
      rw [Real.mul_rpow ENNReal.toReal_nonneg (sq_nonneg ‖ψ‖),
        ← Real.rpow_natCast ‖ψ‖ 2, ← Real.rpow_mul (norm_nonneg ψ),
        show ((2 : ℕ) : ℝ) * ((p - 2) / p) = 2 * (p - 2) / p by norm_num; ring, ← h1q]
      calc
        C ^ (1 / q) * (1 - ε ^ 2) * C ^ (2 / p)
          = (C ^ ((p - 2) / p) * C ^ (2 / p)) * (1 - ε ^ 2) := by rw [h1q]; ring
        _ = C * (1 - ε ^ 2) := by rw [← hC_split]
        _ ≤ (lcwtMeasure Ω).toReal ^ (1 / q) * C ^ (2 / p) * ‖ψ‖ ^ (2 * (p - 2) / p) :=
            hcancel_f
        _ = (lcwtMeasure Ω).toReal ^ (1 / q) * ‖ψ‖ ^ (2 * (p - 2) / p) * C ^ (2 / p) := by ring
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hC_pos _)
  have heps_nn : 0 ≤ 1 - ε ^ 2 := by
    have h0 := hconc.eps_nonneg
    have h1 := hconc.eps_lt_one
    nlinarith
  have hraise := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hC_pos.le _) heps_nn) hcancel_C hq_pos.le
  have hexp_inv : ((p - 2) / p) * q = 1 := by
    dsimp only [q]
    field_simp [hp_pos.ne', hp2_pos.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) heps_nn,
    ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖ψ‖)),
    hexp_inv, Real.rpow_one, Real.rpow_one] at hraise
  exact hraise

/-- Lieb's uncertainty principle for the LCWT (Theorem 4.2, Equation `(4.10)`):
`2π |B| C_{ψ,M} (1 - ε²)^{p/(p-2)} ≤ |Ω| ‖ψ‖²` for `p > 2`. -/
theorem lieb_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {f : L2R} (hf : f ≠ 0) {ε p : ℝ} (hp : 2 < p)
    {Ω : Set (ℝ × ℝ)} (hconc : IsEpsConcentrated lcwtMeasure ε Ω (lcwtLp M ψ f)) :
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
      (1 - ε ^ 2) ^ (p / (p - 2))) ≤
      lcwtMeasure Ω * ENNReal.ofReal (‖ψ‖ ^ 2) := by
  by_cases hΩ : lcwtMeasure Ω = ⊤
  · have hψ_ne : ENNReal.ofReal (‖ψ‖ ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hψ.ne_zero))).ne'
    rw [hΩ, ENNReal.top_mul hψ_ne]
    exact le_top
  · refine (ENNReal.ofReal_le_ofReal (lieb_lcwt_real hB hψ hf hp hΩ hconc)).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΩ]

/-- Joint `L⁴` Lieb uncertainty inequality (Corollary 4.3). -/
theorem lieb_lcwt_L4 {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) (hf4 : MemLp f 4 volume)
    {εE εΩ p : ℝ} (hp : 2 < p) {E : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hconcE : IsEpsConcentrated volume εE E f)
    (hconcΩ : IsEpsConcentrated lcwtMeasure εΩ Ω (lcwtLp M ψ f)) :
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
      (1 - εΩ ^ 2) ^ (p / (p - 2)) * (1 - εE ^ 2) ^ 2 * ‖f‖ ^ 4) ≤
      lcwtMeasure Ω * volume E * ENNReal.ofReal (‖ψ‖ ^ 2) * eLpNorm f 4 volume ^ 4 := by
  by_cases hf : f = 0
  · simp [hf]
  · have hc1 : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
        (1 - εΩ ^ 2) ^ (p / (p - 2)) := by
      have hc := hψ.waveletConst_pos
      have : 0 ≤ 1 - εΩ ^ 2 := by nlinarith [hconcΩ.eps_nonneg, hconcΩ.eps_lt_one]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg this _)
    have hprod := mul_le_mul' (lieb_lcwt hB hψ hf hp hconcΩ)
      (one_sub_sq_mul_norm_sq_sq_le_volume_mul_eLpNorm_four_pow_four hconcE hf4)
    rw [← ENNReal.ofReal_mul hc1] at hprod
    refine (le_of_eq ?_).trans (hprod.trans_eq ?_)
    · congr 1
      ring
    · ring

/-- Joint `L^∞` Lieb uncertainty inequality (Corollary 4.4). -/
theorem lieb_lcwt_LTop {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) (hftop : MemLp f ⊤ volume)
    {εE εΩ p : ℝ} (hp : 2 < p) {E : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hconcE : IsEpsConcentrated volume εE E f)
    (hconcΩ : IsEpsConcentrated lcwtMeasure εΩ Ω (lcwtLp M ψ f)) :
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
      (1 - εΩ ^ 2) ^ (p / (p - 2)) * (1 - εE ^ 2) * ‖f‖ ^ 2) ≤
      lcwtMeasure Ω * volume E * ENNReal.ofReal (‖ψ‖ ^ 2) * eLpNorm f ⊤ volume ^ 2 := by
  by_cases hf : f = 0
  · simp [hf]
  · have hc1 : 0 ≤ 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ *
        (1 - εΩ ^ 2) ^ (p / (p - 2)) := by
      have hc := hψ.waveletConst_pos
      have : 0 ≤ 1 - εΩ ^ 2 := by nlinarith [hconcΩ.eps_nonneg, hconcΩ.eps_lt_one]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg this _)
    have hprod := mul_le_mul' (lieb_lcwt hB hψ hf hp hconcΩ)
      (one_sub_sq_mul_norm_sq_le_volume_mul_eLpNorm_top hconcE hftop)
    rw [← ENNReal.ofReal_mul hc1] at hprod
    refine (le_of_eq ?_).trans (hprod.trans_eq ?_)
    · congr 1
      ring
    · ring

end Lieb

/-! ### Non-vacuity checks on canonical witnesses -/

section NonVacuity

private lemma isEpsConcentrated_zero_univ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : Lp ℂ 2 μ) : IsEpsConcentrated μ 0 Set.univ g :=
  isEpsConcentrated_iff.mpr ⟨le_rfl, zero_lt_one, by simp⟩

/-- Concrete non-vacuity check instantiating `donoho_stark_lcwt` and `donoho_stark_lcwt_L4`
on `canonicalSL2Matrix` and `canonicalLCWavelet canonicalSL2Matrix`. -/
theorem donoho_stark_lcwt_L4_canonical_nonvacuous :
    let M := canonicalSL2Matrix
    let ψ := canonicalLCWavelet M
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * ‖ψ‖ ^ 4) ≤
      lcwtMeasure Set.univ * volume (Set.univ : Set ℝ) *
        ENNReal.ofReal (‖ψ‖ ^ 2) * eLpNorm ψ 4 volume ^ 4 := by
  have _ := canonicalLCWavelet_ne_zero canonicalSL2Matrix
  simpa using donoho_stark_lcwt_L4 canonicalSL2Matrix_zero_one_ne_zero
    (isAdmissibleLCWavelet_canonicalLCWavelet canonicalSL2Matrix)
    (canonicalLCWavelet canonicalSL2Matrix)
    (memLp_canonicalLCWavelet_four canonicalSL2Matrix)
    (isEpsConcentrated_zero_univ volume (canonicalLCWavelet canonicalSL2Matrix))
    (isEpsConcentrated_zero_univ lcwtMeasure
      (lcwtLp canonicalSL2Matrix (canonicalLCWavelet canonicalSL2Matrix)
        (canonicalLCWavelet canonicalSL2Matrix)))

/-- Concrete non-vacuity check instantiating `lieb_lcwt` and `lieb_lcwt_L4` (`p = 4`)
on `canonicalSL2Matrix` and `canonicalLCWavelet canonicalSL2Matrix`. -/
theorem lieb_lcwt_L4_canonical_nonvacuous :
    let M := canonicalSL2Matrix
    let ψ := canonicalLCWavelet M
    ENNReal.ofReal (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ * ‖ψ‖ ^ 4) ≤
      lcwtMeasure Set.univ * volume (Set.univ : Set ℝ) *
        ENNReal.ofReal (‖ψ‖ ^ 2) * eLpNorm ψ 4 volume ^ 4 := by
  have _ := canonicalLCWavelet_ne_zero canonicalSL2Matrix
  have h := lieb_lcwt_L4 canonicalSL2Matrix_zero_one_ne_zero
    (isAdmissibleLCWavelet_canonicalLCWavelet canonicalSL2Matrix)
    (canonicalLCWavelet canonicalSL2Matrix)
    (memLp_canonicalLCWavelet_four canonicalSL2Matrix)
    (by norm_num : (2 : ℝ) < 4)
    (isEpsConcentrated_zero_univ volume (canonicalLCWavelet canonicalSL2Matrix))
    (isEpsConcentrated_zero_univ lcwtMeasure
      (lcwtLp canonicalSL2Matrix (canonicalLCWavelet canonicalSL2Matrix)
        (canonicalLCWavelet canonicalSL2Matrix)))
  simpa [show (4 : ℝ) / (4 - 2) = (2 : ℕ) by norm_num] using h

/-- Concrete counterexample disproving the unchirped dilation covariance formula on intended-domain
inputs (`M = canonicalSL2Matrix`, `ψ = canonicalLCWavelet canonicalSL2Matrix`, `λ = 2`,
`(a, b) = (2, 0)`). -/
theorem lcwt_dilate_right_counterexample :
    let M : SL(2, ℝ) := canonicalSL2Matrix
    let ψ : L2R := canonicalLCWavelet M
    have hlam : (0 : ℝ) < 2 := by norm_num
    ∃ g : L2R,
      lcwt M ψ (lpUnitaryDilate 2 hlam g) 2 0 ≠
        lcwt (dilatedSL2Matrix M hlam.ne') ψ g (2 / 2) (0 * 2) := by
  intro M ψ hlam
  by_contra! hall
  have hc : -(M 0 0 * (1 - (2 : ℝ) ^ 2) / ((2 : ℝ) ^ 2 * M 0 1)) = 3 / 2 := by
    simp only [M, canonicalSL2Matrix_zero_zero, canonicalSL2Matrix_zero_one]; norm_num
  have hatom : lcwtAtom (dilatedSL2Matrix M hlam.ne') (chirpMulLIE (3 / 2) ψ) 1 0 =
      lcwtAtom (dilatedSL2Matrix M hlam.ne') ψ 1 0 := by
    refine ext_inner_right ℂ fun g ↦ ?_
    have hd := (lcwt_dilate_right M ψ g hlam 2 0).symm.trans (hall g)
    rw [hc, lcwt_def, lcwt_def, div_self two_ne_zero, zero_mul] at hd
    exact hd
  have hchirp : chirpMulLIE (3 / 2) ψ = ψ := by
    apply Lp.ext
    filter_upwards [Lp.ext_iff.mp hatom,
      coeFn_lcwtAtom (dilatedSL2Matrix M hlam.ne') (chirpMulLIE (3 / 2) ψ) zero_lt_one 0,
      coeFn_lcwtAtom (dilatedSL2Matrix M hlam.ne') ψ zero_lt_one 0] with t h1 h2 h3
    rw [h2, h3] at h1
    simpa only [zero_pow two_ne_zero, sub_zero, one_mul, mul_zero, zero_mul, zero_div, sub_self,
      neg_zero, Complex.ofReal_zero, Complex.exp_zero, Real.sqrt_one, Complex.ofReal_one] using h1
  let S : Set ℝ := {t : ℝ | Complex.exp (((3 / 2 * t ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 1}
  have hS_null : volume S = 0 := by
    refine Set.Countable.measure_zero (Set.Countable.mono (fun t ht ↦ ?_)
      ((Set.countable_range (fun k : ℤ ↦ Real.sqrt ((k : ℝ) * (8 * Real.pi / 3)))).union
       (Set.countable_range (fun k : ℤ ↦ -Real.sqrt ((k : ℝ) * (8 * Real.pi / 3)))))) volume
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp ht
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hsq : t ^ 2 = (k : ℝ) * (8 * Real.pi / 3) := by linarith
    rcases le_total 0 t with ht0 | ht0
    · left; refine ⟨k, ?_⟩; dsimp only; rw [← hsq, Real.sqrt_sq ht0]
    · right; refine ⟨k, ?_⟩; dsimp only; rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos ht0, neg_neg]
  have hae_not : ∀ᵐ t : ℝ, t ∉ S := ae_iff.mpr (by simpa [S] using hS_null)
  have hψ0 : ψ = 0 := by
    apply Lp.ext
    filter_upwards [Lp.ext_iff.mp hchirp, coeFn_chirpMulLIE (3 / 2) ψ,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hae_not] with t h1 h2 h3 htS
    rw [h2] at h1
    rw [h3]
    by_contra hne
    exact htS (mul_right_cancel₀ hne (h1.trans (one_mul _).symm))
  exact canonicalLCWavelet_ne_zero M hψ0

end NonVacuity

end Papers.arxiv_2202_12244

end
