module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuity Properties of Discrete Mixture Representations (`arxiv-2206.11094`, Section 3)

Formalization of Section 3 (Eqs. `\label{eq:chinrepr}` and `\label{eq:ell}`, the $C_b(\mathbb{R}_+)$
and $C_b([\varepsilon, \infty))$ instantiations, Proposition 6, Remark 7(a), Example 8, and
Example 9) and the proof of Proposition 6 in the Appendix of Ludwig Baringhaus and Rudolf Grübel,
*Discrete mixture representations of parametric distribution families: geometry and statistics*
(`BaringhausGruebelEJSfinal.tex`, lines 512–641 and 1455–1465).

## Main declarations

* **Continuity and Lipschitz criteria for discrete mixtures**:
  `norm_sub_le_of_discreteMixture`, `continuous_of_discreteMixture`,
  `lipschitzWith_of_discreteMixture`, `continuous_of_rescaled_discreteMixture`,
  `continuous_of_weighted_discreteMixture`.
* **Noncentral chi-squared mixtures in $C_b(\mathbb{R}_+)$ and $C_b([\varepsilon, \infty))$**:
  `noncentralChiSquaredMeasure_eq_poisson_sum`, `poissonWeightsLp`, `poissonWeightsLp_apply`,
  `poissonWeightsLp_nonneg`, `hasSum_poissonWeightsLp`, `norm_poissonWeightsLp`,
  `continuous_poissonWeightsLp`, `chiSquaredPDFReal_le_half`, `chiSquaredBCF`,
  `chiSquaredBCF_apply`, `norm_chiSquaredBCF_le`, `isBounded_range_chiSquaredBCF`,
  `noncentralChiSqBCF`, `hasSum_noncentralChiSqBCF`, `noncentralChiSqBCF_apply`,
  `noncentralChiSqBCF_eq_noncentralChiSquaredPDFReal`, `continuous_noncentralChiSqBCF`,
  `chiSquaredOneBCFIci`, `chiSquaredOneBCFIci_apply`, `norm_chiSquaredOneBCFIci_le`,
  `chiSquaredOddBCFIci`, `chiSquaredOddBCFIci_zero`, `chiSquaredOddBCFIci_apply`,
  `noncentralChiSqOneBCFIci`, `hasSum_noncentralChiSqOneBCFIci`,
  `noncentralChiSqOneBCFIci_apply`,
  `noncentralChiSqOneBCFIci_eq_noncentralChiSquaredPDFReal`,
  `continuous_noncentralChiSqOneBCFIci`.
* **Shifted uniform distributions in $L_\infty(\mathbb{R})$**:
  `memLp_uniformPDFReal_shift`, `uniformShiftLinfty`, `uniformShiftLinfty_ae`,
  `norm_uniformShiftLinfty`, `isBounded_range_uniformShiftLinfty`,
  `norm_uniformShiftLinfty_sub_ge_one`, `norm_uniformShiftLinfty_sub_inv_ge_one`,
  `not_continuous_uniformShiftLinfty`,
  `not_exists_continuous_bounded_discreteMixture_uniformShift`.
* **Noncentral double exponential distributions in $L_\infty(\mathbb{R}_+)$**:
  `noncentralDexpPDF`, `noncentralDexpPDFCont`, `noncentralDexpDeriv`,
  `noncentralDexp_eq_withDensity`, `noncentralDexpPDFCont_eq_integral`,
  `hasDerivAt_noncentralDexpPDFCont`, `tendsto_noncentralDexpDeriv_nhdsLT`,
  `tendsto_noncentralDexpDeriv_nhdsGT`, `memLp_noncentralDexpDeriv`,
  `noncentralDexpDerivLinfty`, `noncentralDexpDerivLinfty_ae`,
  `norm_noncentralDexpDerivLinfty_le`, `exp_sub_le_norm_noncentralDexpDerivLinfty_sub`,
  `not_continuous_noncentralDexpDerivLinfty`,
  `not_exists_continuous_bounded_discreteMixture_noncentralDexp`.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (arXiv:2206.11094v1):
* Eq. `(12)` (`\label{eq:chinrepr}`, lines 512–524):
  `noncentralChiSquaredMeasure_eq_poisson_sum`.
* Eq. `(13)` (`\label{eq:ell}`, lines 529–538):
  `poissonWeightsLp`, `continuous_poissonWeightsLp`.
* $C_b(\mathbb{R}_+)$ and $C_b([\varepsilon, \infty))$ instantiation (lines 540–558):
  `chiSquaredBCF`, `isBounded_range_chiSquaredBCF`, `noncentralChiSqBCF`,
  `hasSum_noncentralChiSqBCF`, `continuous_noncentralChiSqBCF`, `chiSquaredOneBCFIci`,
  `chiSquaredOddBCFIci`, `noncentralChiSqOneBCFIci`, `hasSum_noncentralChiSqOneBCFIci`,
  `continuous_noncentralChiSqOneBCFIci`.
* Proposition 6 (`\label{prop:cont}`, lines 559–566) and its proof (lines 1455–1465):
  `norm_sub_le_of_discreteMixture`, `continuous_of_discreteMixture`.
* Remark 7(a) (`\label{rem:cont}`, lines 569–575):
  `lipschitzWith_of_discreteMixture`, `continuous_of_rescaled_discreteMixture`,
  `continuous_of_weighted_discreteMixture`.
* Example 8 (`\label{ex:irreg1}`, lines 601–613):
  `uniformShiftLinfty`, `norm_uniformShiftLinfty`, `isBounded_range_uniformShiftLinfty`,
  `norm_uniformShiftLinfty_sub_ge_one`, `norm_uniformShiftLinfty_sub_inv_ge_one`,
  `not_continuous_uniformShiftLinfty`,
  `not_exists_continuous_bounded_discreteMixture_uniformShift`.
* Example 9 (`\label{ex:irreg2}`, lines 615–640):
  `noncentralDexpPDF`, `noncentralDexpPDFCont`, `noncentralDexpDeriv`,
  `noncentralDexp_eq_withDensity`, `noncentralDexpPDFCont_eq_integral`,
  `hasDerivAt_noncentralDexpPDFCont`, `tendsto_noncentralDexpDeriv_nhdsLT`,
  `tendsto_noncentralDexpDeriv_nhdsGT`, `noncentralDexpDerivLinfty`,
  `norm_noncentralDexpDerivLinfty_le`, `exp_sub_le_norm_noncentralDexpDerivLinfty_sub`,
  `not_continuous_noncentralDexpDerivLinfty`,
  `not_exists_continuous_bounded_discreteMixture_noncentralDexp`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Continuity and Lipschitz estimates for discrete mixtures -/

section DiscreteMixture

variable {Θ E B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Quantitative norm-difference estimate for discrete mixtures: if `P θ = ∑' i, w θ i • Q i`
with `w θ ∈ ℓ¹(E, ℝ)` and `‖Q i‖ ≤ C` for all `i`, then `‖P θ - P η‖ ≤ C * ‖w θ - w η‖`. -/
theorem norm_sub_le_of_discreteMixture
    {w : Θ → lp (fun _ : E ↦ ℝ) 1} {Q : E → B} {P : Θ → B}
    (hP : ∀ θ, HasSum (fun i ↦ w θ i • Q i) (P θ))
    {C : ℝ} (hC : 0 ≤ C) (hQ : ∀ i, ‖Q i‖ ≤ C) (θ η : Θ) :
    ‖P θ - P η‖ ≤ C * ‖w θ - w η‖ := by
  have hsub : HasSum (fun i ↦ w θ i • Q i - w η i • Q i) (P θ - P η) :=
    (hP θ).sub (hP η)
  have htend : Tendsto (fun s : Finset E ↦ ‖∑ i ∈ s, (w θ i • Q i - w η i • Q i)‖)
      atTop (𝓝 ‖P θ - P η‖) :=
    hsub.norm
  refine le_of_tendsto htend (Eventually.of_forall fun s ↦ ?_)
  have h1 : ‖∑ i ∈ s, (w θ i • Q i - w η i • Q i)‖ ≤
      ∑ i ∈ s, ‖w θ i • Q i - w η i • Q i‖ :=
    norm_sum_le s _
  have h2 : ∑ i ∈ s, ‖w θ i • Q i - w η i • Q i‖ ≤
      C * ∑ i ∈ s, ‖(w θ - w η) i‖ ^ (1 : ℝ≥0∞).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sub_smul, norm_smul, lp.coeFn_sub, Pi.sub_apply, ENNReal.toReal_one, Real.rpow_one,
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (hQ i) (norm_nonneg _)
  have h3 : ∑ i ∈ s, ‖(w θ - w η) i‖ ^ (1 : ℝ≥0∞).toReal ≤
      ‖w θ - w η‖ ^ (1 : ℝ≥0∞).toReal :=
    lp.sum_rpow_le_norm_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) (w θ - w η) s
  rw [ENNReal.toReal_one, Real.rpow_one] at h3
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC))

/-- A discrete mixture representation `P θ = ∑' i, w θ i • Q i` in a real normed space `B` with
`ℓ¹`-continuous weights `w : Θ → ℓ¹(E, ℝ)` and bounded mixing elements `Q : E → B` yields a
continuous map `P : Θ → B`. -/
theorem continuous_of_discreteMixture [TopologicalSpace Θ]
    {w : Θ → lp (fun _ : E ↦ ℝ) 1} {Q : E → B} {P : Θ → B}
    (hP : ∀ θ, HasSum (fun i ↦ w θ i • Q i) (P θ))
    (hw : Continuous w) (hQ : Bornology.IsBounded (Set.range Q)) :
    Continuous P := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hQ
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hQC : ∀ i, ‖Q i‖ ≤ C := fun i ↦ (hC₀ (Q i) ⟨i, rfl⟩).trans (le_max_left C₀ 0)
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
  change Tendsto P (𝓝 θ₀) (𝓝 (P θ₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw0 : Tendsto (fun θ ↦ ‖w θ - w θ₀‖) (𝓝 θ₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hw.continuousAt.tendsto)
  have hmul : Tendsto (fun θ ↦ C * ‖w θ - w θ₀‖) (𝓝 θ₀) (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul hw0
  rw [mul_zero] at hmul
  exact squeeze_zero (fun θ ↦ norm_nonneg _)
    (fun θ ↦ norm_sub_le_of_discreteMixture hP hC hQC θ θ₀) hmul

/-- Lipschitz variation of the discrete mixture continuity theorem: if the `ℓ¹`-weights
`w : Θ → ℓ¹(E, ℝ)` are `K`-Lipschitz and `‖Q i‖ ≤ C` for all `i` with `0 ≤ C`, then `P` is
`(⟨C, hC⟩ * K)`-Lipschitz. -/
theorem lipschitzWith_of_discreteMixture [PseudoEMetricSpace Θ]
    {w : Θ → lp (fun _ : E ↦ ℝ) 1} {Q : E → B} {P : Θ → B}
    (hP : ∀ θ, HasSum (fun i ↦ w θ i • Q i) (P θ))
    {K : ℝ≥0} (hw : LipschitzWith K w)
    {C : ℝ} (hC : 0 ≤ C) (hQ : ∀ i, ‖Q i‖ ≤ C) :
    LipschitzWith (⟨C, hC⟩ * K) P := by
  intro θ η
  let c : ℝ≥0 := ⟨C, hC⟩
  rw [edist_dist, dist_eq_norm]
  calc
    ENNReal.ofReal ‖P θ - P η‖
        ≤ ENNReal.ofReal (C * ‖w θ - w η‖) :=
      ENNReal.ofReal_le_ofReal (norm_sub_le_of_discreteMixture hP hC hQ θ η)
    _ = ENNReal.ofReal C * ENNReal.ofReal ‖w θ - w η‖ :=
      ENNReal.ofReal_mul hC
    _ = (c : ℝ≥0∞) * edist (w θ) (w η) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hC, edist_dist, dist_eq_norm]
      rfl
    _ ≤ (c : ℝ≥0∞) * (K * edist θ η) := by
      gcongr
      exact hw θ η
    _ = ↑(c * K) * edist θ η := by
      rw [ENNReal.coe_mul, mul_assoc]

/-- Exponentially rescaled discrete mixture continuity on `ℕ`: if
`P θ = ∑' k, (ρ ^ k * w θ k) • Q k` with `w : Θ → ℓ¹(ℕ, ℝ)` continuous and `k ↦ ρ ^ k • Q k`
bounded in `B`, then `P` is continuous. -/
theorem continuous_of_rescaled_discreteMixture [TopologicalSpace Θ]
    {w : Θ → lp (fun _ : ℕ ↦ ℝ) 1} {Q : ℕ → B} {P : Θ → B} {ρ : ℝ}
    (hP : ∀ θ, HasSum (fun k : ℕ ↦ (ρ ^ k * w θ k) • Q k) (P θ))
    (hw : Continuous w) (hQ : Bornology.IsBounded (Set.range (fun k : ℕ ↦ ρ ^ k • Q k))) :
    Continuous P := by
  refine continuous_of_discreteMixture (Q := fun k : ℕ ↦ ρ ^ k • Q k) ?_ hw hQ
  intro θ
  have hrewrite : (fun k : ℕ ↦ w θ k • (ρ ^ k • Q k)) =
      fun k : ℕ ↦ (ρ ^ k * w θ k) • Q k := by
    ext k
    rw [smul_smul, mul_comm (w θ k) (ρ ^ k)]
  rw [hrewrite]
  exact hP θ

/-- Weighted discrete mixture continuity on `ℕ`: for `0 < ρ`, if `P θ = ∑' k, w θ k • Q k`, the
rescaled weights `w' θ k = ρ⁻¹ ^ k * w θ k` define a continuous map `w' : Θ → ℓ¹(ℕ, ℝ)`, and
`k ↦ ρ ^ k • Q k` is bounded in `B`, then `P` is continuous. -/
theorem continuous_of_weighted_discreteMixture [TopologicalSpace Θ]
    {w : Θ → ℕ → ℝ} {w' : Θ → lp (fun _ : ℕ ↦ ℝ) 1} {Q : ℕ → B} {P : Θ → B} {ρ : ℝ}
    (hρ : 0 < ρ) (hw' : ∀ θ k, w' θ k = ρ⁻¹ ^ k * w θ k)
    (hP : ∀ θ, HasSum (fun k : ℕ ↦ w θ k • Q k) (P θ))
    (hw : Continuous w') (hQ : Bornology.IsBounded (Set.range (fun k : ℕ ↦ ρ ^ k • Q k))) :
    Continuous P := by
  refine continuous_of_rescaled_discreteMixture (w := w') (Q := Q) (ρ := ρ) ?_ hw hQ
  intro θ
  have hrewrite : (fun k : ℕ ↦ (ρ ^ k * w' θ k) • Q k) = fun k : ℕ ↦ w θ k • Q k := by
    ext k
    rw [hw' θ k, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
  rw [hrewrite]
  exact hP θ

end DiscreteMixture

/-! ### Noncentral chi-squared mixtures in $C_b(\mathbb{R}_+)$ and $C_b([\varepsilon, \infty))$ -/

section NoncentralChiSqContinuity

/-- Discrete mixture representation of the noncentral chi-squared distribution with `n` degrees of
freedom and noncentrality `θ ^ 2` as a Poisson-weighted mixture of central chi-squared
distributions with `2 * k + n` degrees of freedom. -/
theorem noncentralChiSquaredMeasure_eq_poisson_sum (n : ℕ) (θ : ℝ) :
    TauCeti.Probability.noncentralChiSquaredMeasure n (Real.toNNReal (θ ^ 2)) =
      Measure.sum fun k : ℕ ↦
        poissonMeasure (Real.toNNReal (θ ^ 2 / 2)) {k} •
          TauCeti.Probability.chiSquaredMeasure (2 * k + n) := by
  rw [TauCeti.Probability.noncentralChiSquaredMeasure_eq_sum (Nat.cast_nonneg n)]
  have hrate : Real.toNNReal (θ ^ 2) / 2 = Real.toNNReal (θ ^ 2 / 2) := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_two, Real.coe_toNNReal _ (sq_nonneg θ),
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg θ) zero_le_two)]
  congr 1
  funext k
  rw [hrate]
  congr 2
  ring

/-- The Poisson mixing weights `k ↦ Po(θ ^ 2 / 2)({k})` viewed in `ℓ¹(ℕ, ℝ)`. -/
def poissonWeightsLp (θ : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ⟨fun k ↦ (poissonMeasure (Real.toNNReal (θ ^ 2 / 2))).real {k},
    (memℓp_gen_iff (by norm_num)).mpr <| by
      have hsum : HasSum
          (fun k : ℕ ↦ (poissonMeasure (Real.toNNReal (θ ^ 2 / 2))).real {k}) 1 := by
        simpa only [poissonMeasure_real_singleton] using
          hasSum_one_poissonMeasure (Real.toNNReal (θ ^ 2 / 2))
      refine hsum.summable.congr fun k ↦ ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg measureReal_nonneg]⟩

/-- Evaluation of `poissonWeightsLp θ` at index `k`. -/
@[simp]
theorem poissonWeightsLp_apply (θ : ℝ) (k : ℕ) :
    poissonWeightsLp θ k = (poissonMeasure (Real.toNNReal (θ ^ 2 / 2))).real {k} :=
  rfl

/-- Every coordinate of `poissonWeightsLp θ` is nonnegative. -/
theorem poissonWeightsLp_nonneg (θ : ℝ) (k : ℕ) : 0 ≤ poissonWeightsLp θ k :=
  measureReal_nonneg

/-- The Poisson mixing weights `poissonWeightsLp θ` have sum `1`. -/
theorem hasSum_poissonWeightsLp (θ : ℝ) : HasSum (poissonWeightsLp θ) 1 := by
  convert hasSum_one_poissonMeasure (Real.toNNReal (θ ^ 2 / 2)) using 1
  funext k
  rw [poissonWeightsLp_apply, poissonMeasure_real_singleton]

/-- The `ℓ¹`-norm of `poissonWeightsLp θ` equals `1`. -/
theorem norm_poissonWeightsLp (θ : ℝ) : ‖poissonWeightsLp θ‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.norm_eq_abs]
  have htsum : (∑' k : ℕ, |poissonWeightsLp θ k|) = ∑' k : ℕ, poissonWeightsLp θ k :=
    tsum_congr fun k ↦ abs_of_nonneg (poissonWeightsLp_nonneg θ k)
  rw [htsum, (hasSum_poissonWeightsLp θ).tsum_eq]

/-- The `ℓ¹(ℕ, ℝ)`-valued Poisson mixing weight map `θ ↦ poissonWeightsLp θ` is continuous on `ℝ`.
-/
theorem continuous_poissonWeightsLp : Continuous poissonWeightsLp := by
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
  change Tendsto poissonWeightsLp (𝓝 θ₀) (𝓝 (poissonWeightsLp θ₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let d : ℝ → ℕ → ℝ := fun θ k ↦ max (poissonWeightsLp θ₀ k - poissonWeightsLp θ k) 0
  have hnorm : ∀ θ : ℝ, ‖poissonWeightsLp θ - poissonWeightsLp θ₀‖ = 2 * ∑' k : ℕ, d θ k := by
    intro θ
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, lp.coeFn_sub,
      Pi.sub_apply, Real.norm_eq_abs]
    have hpt : ∀ k : ℕ, |poissonWeightsLp θ k - poissonWeightsLp θ₀ k| =
        (poissonWeightsLp θ k - poissonWeightsLp θ₀ k) + 2 * d θ k := by
      intro k
      rcases le_total (poissonWeightsLp θ k) (poissonWeightsLp θ₀ k) with hle | hle
      · have h1 : poissonWeightsLp θ k - poissonWeightsLp θ₀ k ≤ 0 := sub_nonpos.mpr hle
        have h2 : 0 ≤ poissonWeightsLp θ₀ k - poissonWeightsLp θ k := sub_nonneg.mpr hle
        simp only [d, abs_of_nonpos h1, max_eq_left h2]
        ring
      · have h1 : 0 ≤ poissonWeightsLp θ k - poissonWeightsLp θ₀ k := sub_nonneg.mpr hle
        have h2 : poissonWeightsLp θ₀ k - poissonWeightsLp θ k ≤ 0 := sub_nonpos.mpr hle
        simp only [d, abs_of_nonneg h1, max_eq_right h2]
        ring
    have hs1 : Summable fun k : ℕ ↦ poissonWeightsLp θ k - poissonWeightsLp θ₀ k :=
      (hasSum_poissonWeightsLp θ).summable.sub (hasSum_poissonWeightsLp θ₀).summable
    have hs2 : Summable (d θ) := by
      refine Summable.of_nonneg_of_le (fun k ↦ le_max_right _ _) (fun k ↦ ?_)
        (hasSum_poissonWeightsLp θ₀).summable
      exact max_le (sub_le_self _ (poissonWeightsLp_nonneg θ k))
        (poissonWeightsLp_nonneg θ₀ k)
    have hsum1 : (∑' k : ℕ, (poissonWeightsLp θ k - poissonWeightsLp θ₀ k)) = 0 := by
      rw [((hasSum_poissonWeightsLp θ).sub (hasSum_poissonWeightsLp θ₀)).tsum_eq, sub_self]
    simp_rw [hpt]
    rw [Summable.tsum_add hs1 (hs2.mul_left 2), hsum1, zero_add, tsum_mul_left]
  simp_rw [hnorm]
  have htend : Tendsto (fun θ : ℝ ↦ ∑' k : ℕ, d θ k) (𝓝 θ₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (hasSum_poissonWeightsLp θ₀).summable
      (fun k ↦ ?_) (Eventually.of_forall fun θ k ↦ ?_)
    · have hcont_w : Continuous fun θ : ℝ ↦ poissonWeightsLp θ k := by
        have heq : (fun θ : ℝ ↦ poissonWeightsLp θ k) =
            fun θ : ℝ ↦ Real.exp (-(θ ^ 2 / 2)) * (θ ^ 2 / 2) ^ k / (Nat.factorial k : ℝ) := by
          funext θ
          rw [poissonWeightsLp_apply, poissonMeasure_real_singleton,
            Real.coe_toNNReal _ (div_nonneg (sq_nonneg θ) zero_le_two)]
        rw [heq]
        fun_prop
      have hcont_d : Continuous fun θ : ℝ ↦ d θ k :=
        (continuous_const.sub hcont_w).max continuous_const
      have hd0 : d θ₀ k = 0 := by simp [d]
      simpa only [hd0] using (hcont_d.continuousAt (x := θ₀)).tendsto
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (poissonWeightsLp_nonneg θ k))
        (poissonWeightsLp_nonneg θ₀ k)
  rw [tsum_zero] at htend
  simpa only [mul_zero] using tendsto_const_nhds.mul htend

private lemma rpow_mul_exp_neg_le_self {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ a * Real.exp (-u) ≤ a ^ a * Real.exp (-a) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.zero_rpow ha.ne', zero_mul]
    positivity
  · have hexp_arg : u / a ≤ Real.exp (u / a - 1) := by
      have h := Real.add_one_le_exp (u / a - 1)
      linarith
    have hrpow : (u / a) ^ a ≤ Real.exp (u / a - 1) ^ a :=
      Real.rpow_le_rpow (div_nonneg hu ha.le) hexp_arg ha.le
    have hrpow_exp : Real.exp (u / a - 1) ^ a = Real.exp u * Real.exp (-a) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        show (u / a - 1) * a = u - a by field_simp, sub_eq_add_neg, Real.exp_add]
    rw [Real.div_rpow hu ha.le, hrpow_exp] at hrpow
    have hmul := mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg ha.le a)
    have ha_pow_ne : a ^ a ≠ 0 := (Real.rpow_pos_of_pos ha a).ne'
    rw [div_mul_cancel₀ _ ha_pow_ne] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u)).le
    rw [show Real.exp u * Real.exp (-a) * a ^ a * Real.exp (-u) =
        a ^ a * Real.exp (-a) * (Real.exp u * Real.exp (-u)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul2
    exact hmul2

private lemma gamma_peak_antitone_step {a : ℝ} (ha : 0 < a) :
    (a + 1) ^ (a + 1) * Real.exp (-(a + 1)) / Real.Gamma (a + 2) ≤
      a ^ a * Real.exp (-a) / Real.Gamma (a + 1) := by
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have hgamma : Real.Gamma (a + 2) = (a + 1) * Real.Gamma (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by ring]
    exact Real.Gamma_add_one ha1.ne'
  have hrpow1 : (a + 1) ^ (a + 1) = (a + 1) ^ a * (a + 1) :=
    Real.rpow_add_one ha1.ne' a
  have hexp_arg : (a + 1) / a ≤ Real.exp (1 / a) := by
    have h := Real.add_one_le_exp (1 / a)
    have heq : 1 / a + 1 = (a + 1) / a := by field_simp; ring
    linarith
  have hrpow_step : ((a + 1) / a) ^ a ≤ Real.exp 1 := by
    have h1 := Real.rpow_le_rpow (div_nonneg ha1.le ha.le) hexp_arg ha.le
    have h2 : Real.exp (1 / a) ^ a = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        show 1 / a * a = 1 by field_simp]
    exact h1.trans_eq h2
  have hpow_le : (a + 1) ^ a * Real.exp (-1) ≤ a ^ a := by
    rw [Real.div_rpow ha1.le ha.le] at hrpow_step
    have hmul := mul_le_mul_of_nonneg_right hrpow_step (Real.rpow_nonneg ha.le a)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha a).ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-1)).le
    rw [show Real.exp 1 * a ^ a * Real.exp (-1) = a ^ a * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul2
    exact hmul2
  have hgam_pos : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos ha1
  rw [hgamma, hrpow1]
  have hlhs : (a + 1) ^ a * (a + 1) * Real.exp (-(a + 1)) / ((a + 1) * Real.Gamma (a + 1)) =
      (a + 1) ^ a * Real.exp (-1) * Real.exp (-a) / Real.Gamma (a + 1) := by
    rw [show -(a + 1) = -1 + -a by ring, Real.exp_add]
    have hne : a + 1 ≠ 0 := ha1.ne'
    have hgne : Real.Gamma (a + 1) ≠ 0 := hgam_pos.ne'
    field_simp
  rw [hlhs]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-a)).le) hgam_pos.le

private lemma peak_ratio_le_one : ∀ m : ℕ, 3 ≤ m →
    ((m : ℝ) / 2 - 1) ^ ((m : ℝ) / 2 - 1) * Real.exp (-((m : ℝ) / 2 - 1)) /
      Real.Gamma ((m : ℝ) / 2) ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases eq_or_lt_of_le hm with rfl | hm3
    · have hhalf_le : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt Real.pi) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow,
            Real.sq_sqrt Real.pi_pos.le]
          linarith [Real.pi_gt_three]
        exact le_of_sq_le_sq hsq (by positivity)
      have hgam : Real.Gamma ((3 : ℕ) / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [show ((3 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hnum : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤
          Real.Gamma ((3 : ℕ) / 2 : ℝ) := by
        rw [hgam]
        calc (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))
            ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by norm_num) _)
          _ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := mul_one _
          _ ≤ (1 / 2 : ℝ) * Real.sqrt Real.pi := hhalf_le
      have harg : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
      rw [harg]
      exact (div_le_one (Real.Gamma_pos_of_pos (by norm_num))).mpr hnum
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm3) with rfl | hm4
      · norm_num [Real.Gamma_two]
      · have hm2 : 3 ≤ m - 2 := by omega
        have hlt : m - 2 < m := by omega
        have ih2 := ih (m - 2) hlt hm2
        let a : ℝ := ((m - 2 : ℕ) : ℝ) / 2 - 1
        have ha_pos : 0 < a := by
          dsimp only [a]
          have : (3 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hm2
          linarith
        have hstep := gamma_peak_antitone_step ha_pos
        have ha1 : a + 1 = (m : ℝ) / 2 - 1 := by
          dsimp only [a]
          have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]
            norm_num
          rw [hcast]
          ring
        have ha2 : a + 2 = (m : ℝ) / 2 := by linarith
        have ha_gam : a + 1 = ((m - 2 : ℕ) : ℝ) / 2 := by dsimp only [a]; ring
        have hgam_eq : Real.Gamma ((m : ℝ) / 2 - 1) = Real.Gamma (((m - 2 : ℕ) : ℝ) / 2) := by
          congr 1
          linarith [ha1, ha_gam]
        rw [ha1, ha2, hgam_eq] at hstep
        exact hstep.trans ih2

/-- For all `m ≥ 2` and `x ≥ 0`, the central chi-squared density is bounded above by `1 / 2`. -/
theorem chiSquaredPDFReal_le_half {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Probability.chiSquaredPDFReal m x ≤ 1 / 2 := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx]
  rcases eq_or_lt_of_le hm with rfl | hm3
  · norm_num [Real.Gamma_one]
    have hexp : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · let a : ℝ := (m : ℝ) / 2 - 1
    have ha_pos : 0 < a := by
      dsimp only [a]
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hm2 : (m : ℝ) / 2 = a + 1 := by dsimp only [a]; ring
    have hx2 : x ^ a = 2 ^ a * (x / 2) ^ a := by
      rw [← Real.mul_rpow (by norm_num) (div_nonneg hx zero_le_two),
        show 2 * (x / 2) = x by ring]
    have h2pow : (2 : ℝ) ^ ((m : ℝ) / 2) = 2 ^ a * 2 := by
      rw [hm2, Real.rpow_add_one two_ne_zero a]
    have hrewrite : x ^ a * Real.exp (-x / 2) / (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2)) =
        (1 / 2) * ((x / 2) ^ a * Real.exp (-(x / 2)) / Real.Gamma ((m : ℝ) / 2)) := by
      rw [hx2, h2pow]
      have h2a_ne : (2 : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos two_pos a).ne'
      have hgam_ne : Real.Gamma ((m : ℝ) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [show -x / 2 = -(x / 2) by ring]
      field_simp
    rw [show (m : ℝ) / 2 - 1 = a from rfl, hrewrite]
    have h1 : (x / 2) ^ a * Real.exp (-(x / 2)) ≤ a ^ a * Real.exp (-a) :=
      rpow_mul_exp_neg_le_self ha_pos (div_nonneg hx zero_le_two)
    have hgam_pos : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : (x / 2) ^ a * Real.exp (-(x / 2)) / Real.Gamma ((m : ℝ) / 2) ≤
        a ^ a * Real.exp (-a) / Real.Gamma ((m : ℝ) / 2) :=
      div_le_div_of_nonneg_right h1 hgam_pos.le
    have h3 : a ^ a * Real.exp (-a) / Real.Gamma ((m : ℝ) / 2) ≤ 1 :=
      peak_ratio_le_one m hm3
    linarith [h2.trans h3]

/-- The central chi-squared density with `m ≥ 2` degrees of freedom as a bounded continuous
function on `[0, ∞)`. -/
def chiSquaredBCF (m : ℕ) (hm : 2 ≤ m) : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Set.Ici (0 : ℝ) ↦ TauCeti.Probability.chiSquaredPDFReal m x.1)
    (by
      have heq : (fun x : Set.Ici (0 : ℝ) ↦ TauCeti.Probability.chiSquaredPDFReal m x.1) =
          fun x : Set.Ici (0 : ℝ) ↦
            x.1 ^ ((m : ℝ) / 2 - 1) * Real.exp (-x.1 / 2) /
              (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2)) := by
        funext x
        exact TauCeti.Probability.chiSquaredPDFReal_of_nonneg x.2
      rw [heq]
      have hpow : 0 ≤ (m : ℝ) / 2 - 1 := by
        have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hcont_rpow : Continuous (fun y : ℝ ↦ y ^ ((m : ℝ) / 2 - 1)) :=
        Real.continuous_rpow_const hpow
      fun_prop)
    (1 / 2)
    fun x ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (TauCeti.Probability.chiSquaredPDFReal_nonneg (Nat.cast_nonneg m) x.1)]
      exact chiSquaredPDFReal_le_half hm x.2

/-- Pointwise evaluation of `chiSquaredBCF`. -/
@[simp]
theorem chiSquaredBCF_apply (m : ℕ) (hm : 2 ≤ m) (x : Set.Ici (0 : ℝ)) :
    chiSquaredBCF m hm x = TauCeti.Probability.chiSquaredPDFReal m x.1 :=
  rfl

/-- Uniform supremum-norm bound `‖chiSquaredBCF m hm‖ ≤ 1 / 2` for all `m ≥ 2`. -/
theorem norm_chiSquaredBCF_le (m : ℕ) (hm : 2 ≤ m) : ‖chiSquaredBCF m hm‖ ≤ 1 / 2 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by norm_num) _

/-- The family `{chiSquaredBCF (2 * k + n) _ : k ∈ ℕ}` is bounded in `C_b([0, ∞))` for `n ≥ 2`.
-/
theorem isBounded_range_chiSquaredBCF (n : ℕ) (hn : 2 ≤ n) :
    Bornology.IsBounded
      (Set.range fun k : ℕ ↦ chiSquaredBCF (2 * k + n) (le_add_left hn)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact norm_chiSquaredBCF_le (2 * k + n) (le_add_left hn)

private lemma summable_noncentralChiSqBCF {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    Summable (fun k : ℕ ↦
      poissonWeightsLp θ k • chiSquaredBCF (2 * k + n) (le_add_left hn)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ poissonWeightsLp θ k * (1 / 2))
    ((hasSum_poissonWeightsLp θ).summable.mul_right (1 / 2)) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonWeightsLp_nonneg θ k)]
  exact mul_le_mul_of_nonneg_left (norm_chiSquaredBCF_le _ _) (poissonWeightsLp_nonneg θ k)

/-- The noncentral chi-squared density with `n ≥ 2` degrees of freedom and noncentrality `θ ^ 2`
as an element of `C_b([0, ∞))`. -/
def noncentralChiSqBCF {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ :=
  ∑' k : ℕ, poissonWeightsLp θ k • chiSquaredBCF (2 * k + n) (le_add_left hn)

/-- Discrete mixture series representation of `noncentralChiSqBCF hn θ` in `C_b([0, ∞))`. -/
theorem hasSum_noncentralChiSqBCF {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ poissonWeightsLp θ k • chiSquaredBCF (2 * k + n) (le_add_left hn))
      (noncentralChiSqBCF hn θ) :=
  (summable_noncentralChiSqBCF hn θ).hasSum

/-- Pointwise series expansion of `noncentralChiSqBCF hn θ` on `[0, ∞)`. -/
theorem noncentralChiSqBCF_apply {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (x : Set.Ici (0 : ℝ)) :
    noncentralChiSqBCF hn θ x =
      ∑' k : ℕ, poissonWeightsLp θ k * TauCeti.Probability.chiSquaredPDFReal (2 * k + n) x.1 := by
  have hpt := (hasSum_noncentralChiSqBCF hn θ).map (BoundedContinuousFunction.evalCLM ℝ x)
    (BoundedContinuousFunction.evalCLM ℝ x).continuous
  change BoundedContinuousFunction.evalCLM ℝ x (noncentralChiSqBCF hn θ) = _
  rw [← hpt.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply, smul_apply,
    smul_eq_mul, chiSquaredBCF_apply]
  push_cast
  rfl

/-- On `(0, ∞)`, `noncentralChiSqBCF hn θ` agrees with `noncentralChiSquaredPDFReal`. -/
theorem noncentralChiSqBCF_eq_noncentralChiSquaredPDFReal {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    {x : Set.Ici (0 : ℝ)} (hx : 0 < x.1) :
    noncentralChiSqBCF hn θ x =
      TauCeti.Probability.noncentralChiSquaredPDFReal n (Real.toNNReal (θ ^ 2)) x.1 := by
  rw [noncentralChiSqBCF_apply,
    TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos (Nat.cast_nonneg n) hx]
  have hrate : Real.toNNReal (θ ^ 2) / 2 = Real.toNNReal (θ ^ 2 / 2) := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_two, Real.coe_toNNReal _ (sq_nonneg θ),
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg θ) zero_le_two)]
  refine tsum_congr fun k ↦ ?_
  rw [poissonWeightsLp_apply, hrate]
  congr 2
  ring

/-- The map `θ ↦ noncentralChiSqBCF hn θ` is continuous from `ℝ` into `C_b([0, ∞))`. -/
theorem continuous_noncentralChiSqBCF {n : ℕ} (hn : 2 ≤ n) :
    Continuous (noncentralChiSqBCF hn) :=
  continuous_of_discreteMixture (hasSum_noncentralChiSqBCF hn) continuous_poissonWeightsLp
    (isBounded_range_chiSquaredBCF n hn)

/-- For any `ε > 0`, the central chi-squared density with `1` degree of freedom restricted to
`[ε, ∞)` as an element of `C_b([ε, ∞))`. -/
def chiSquaredOneBCFIci {ε : ℝ} (hε : 0 < ε) : BoundedContinuousFunction (Set.Ici ε) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Set.Ici ε ↦ TauCeti.Probability.chiSquaredPDFReal 1 x.1)
    (by
      have heq : (fun x : Set.Ici ε ↦ TauCeti.Probability.chiSquaredPDFReal 1 x.1) =
          fun x : Set.Ici ε ↦
            x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-x.1 / 2) /
              (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) := by
        funext x
        rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (hε.le.trans x.2)]
        norm_num
      rw [heq]
      have hrpow : Continuous fun x : Set.Ici ε ↦ x.1 ^ (-(1 / 2 : ℝ)) := by
        refine continuous_iff_continuousAt.mpr fun x ↦ ?_
        have hxne : x.1 ≠ 0 := (hε.trans_le x.2).ne'
        exact (Real.continuousAt_rpow_const x.1 (-(1 / 2 : ℝ)) (Or.inl hxne)).comp
          continuous_subtype_val.continuousAt
      fun_prop)
    (ε ^ (-(1 / 2 : ℝ)) / (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)))
    fun x ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (TauCeti.Probability.chiSquaredPDFReal_nonneg zero_le_one x.1),
        TauCeti.Probability.chiSquaredPDFReal_of_nonneg (hε.le.trans x.2)]
      have harg : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [harg]
      have hxpow : x.1 ^ (-(1 / 2 : ℝ)) ≤ ε ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hε x.2 (by norm_num)
      have hexp : Real.exp (-x.1 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hε.trans_le x.2])
      have hnum : x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-x.1 / 2) ≤ ε ^ (-(1 / 2 : ℝ)) := by
        calc x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-x.1 / 2)
            ≤ x.1 ^ (-(1 / 2 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (hε.le.trans x.2) _)
          _ = x.1 ^ (-(1 / 2 : ℝ)) := mul_one _
          _ ≤ ε ^ (-(1 / 2 : ℝ)) := hxpow
      exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Pointwise evaluation of `chiSquaredOneBCFIci`. -/
@[simp]
theorem chiSquaredOneBCFIci_apply {ε : ℝ} (hε : 0 < ε) (x : Set.Ici ε) :
    chiSquaredOneBCFIci hε x = TauCeti.Probability.chiSquaredPDFReal 1 x.1 :=
  rfl

/-- Supremum-norm bound on `chiSquaredOneBCFIci hε`. -/
theorem norm_chiSquaredOneBCFIci_le {ε : ℝ} (hε : 0 < ε) :
    ‖chiSquaredOneBCFIci hε‖ ≤ ε ^ (-(1 / 2 : ℝ)) / (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

/-- For `ε > 0` and `k : ℕ`, the central chi-squared density with `2 * k + 1` degrees of freedom
restricted to `[ε, ∞)` as an element of `C_b([ε, ∞))`. -/
def chiSquaredOddBCFIci {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    BoundedContinuousFunction (Set.Ici ε) ℝ :=
  if hk : k = 0 then chiSquaredOneBCFIci hε
  else
    (chiSquaredBCF (2 * k + 1) (by omega)).compContinuous
      ⟨Set.inclusion (Set.Ici_subset_Ici.mpr hε.le), continuous_inclusion _⟩

/-- At `k = 0`, `chiSquaredOddBCFIci hε 0` equals `chiSquaredOneBCFIci hε`. -/
@[simp]
theorem chiSquaredOddBCFIci_zero {ε : ℝ} (hε : 0 < ε) :
    chiSquaredOddBCFIci hε 0 = chiSquaredOneBCFIci hε :=
  dite_eq_left rfl

/-- Pointwise evaluation of `chiSquaredOddBCFIci`. -/
@[simp]
theorem chiSquaredOddBCFIci_apply {ε : ℝ} (hε : 0 < ε) (k : ℕ) (x : Set.Ici ε) :
    chiSquaredOddBCFIci hε k x = TauCeti.Probability.chiSquaredPDFReal (2 * k + 1) x.1 := by
  by_cases hk : k = 0
  · subst hk
    simp [chiSquaredOddBCFIci]
  · simp [chiSquaredOddBCFIci, hk]

private lemma norm_chiSquaredOddBCFIci_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ‖chiSquaredOddBCFIci hε k‖ ≤
      max (ε ^ (-(1 / 2 : ℝ)) / (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) (1 / 2) := by
  by_cases hk : k = 0
  · subst hk
    rw [chiSquaredOddBCFIci_zero]
    exact (norm_chiSquaredOneBCFIci_le hε).trans (le_max_left _ _)
  · rw [chiSquaredOddBCFIci, dite_eq_right hk]
    exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans
      ((norm_chiSquaredBCF_le _ _).trans (le_max_right _ _))

private lemma isBounded_range_chiSquaredOddBCFIci {ε : ℝ} (hε : 0 < ε) :
    Bornology.IsBounded (Set.range (chiSquaredOddBCFIci hε)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (ε ^ (-(1 / 2 : ℝ)) / (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) (1 / 2), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact norm_chiSquaredOddBCFIci_le hε k

private lemma summable_noncentralChiSqOneBCFIci {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    Summable (fun k : ℕ ↦ poissonWeightsLp θ k • chiSquaredOddBCFIci hε k) := by
  let C : ℝ := max (ε ^ (-(1 / 2 : ℝ)) / (2 ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2))) (1 / 2)
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ poissonWeightsLp θ k * C)
    ((hasSum_poissonWeightsLp θ).summable.mul_right C) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonWeightsLp_nonneg θ k)]
  exact mul_le_mul_of_nonneg_left (norm_chiSquaredOddBCFIci_le hε k) (poissonWeightsLp_nonneg θ k)

/-- The noncentral chi-squared density with `1` degree of freedom and noncentrality `θ ^ 2`,
restricted to `[ε, ∞)` (`0 < ε`), as an element of `C_b([ε, ∞))`. -/
def noncentralChiSqOneBCFIci {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    BoundedContinuousFunction (Set.Ici ε) ℝ :=
  ∑' k : ℕ, poissonWeightsLp θ k • chiSquaredOddBCFIci hε k

/-- Discrete mixture series representation of `noncentralChiSqOneBCFIci hε θ` in `C_b([ε, ∞))`.
-/
theorem hasSum_noncentralChiSqOneBCFIci {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ poissonWeightsLp θ k • chiSquaredOddBCFIci hε k)
      (noncentralChiSqOneBCFIci hε θ) :=
  (summable_noncentralChiSqOneBCFIci hε θ).hasSum

/-- Pointwise series expansion of `noncentralChiSqOneBCFIci hε θ` on `[ε, ∞)`. -/
theorem noncentralChiSqOneBCFIci_apply {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (x : Set.Ici ε) :
    noncentralChiSqOneBCFIci hε θ x =
      ∑' k : ℕ, poissonWeightsLp θ k * TauCeti.Probability.chiSquaredPDFReal (2 * k + 1) x.1 := by
  have hpt := (hasSum_noncentralChiSqOneBCFIci hε θ).map (BoundedContinuousFunction.evalCLM ℝ x)
    (BoundedContinuousFunction.evalCLM ℝ x).continuous
  simpa only [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply, smul_apply,
    smul_eq_mul, chiSquaredOddBCFIci_apply] using hpt.tsum_eq.symm

/-- On `[ε, ∞)` with `ε > 0`, `noncentralChiSqOneBCFIci hε θ` agrees everywhere with
`noncentralChiSquaredPDFReal 1 (Real.toNNReal (θ ^ 2))`. -/
theorem noncentralChiSqOneBCFIci_eq_noncentralChiSquaredPDFReal {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (x : Set.Ici ε) :
    noncentralChiSqOneBCFIci hε θ x =
      TauCeti.Probability.noncentralChiSquaredPDFReal 1 (Real.toNNReal (θ ^ 2)) x.1 := by
  rw [noncentralChiSqOneBCFIci_apply,
    TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos zero_le_one (hε.trans_le x.2)]
  have hrate : Real.toNNReal (θ ^ 2) / 2 = Real.toNNReal (θ ^ 2 / 2) := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_two, Real.coe_toNNReal _ (sq_nonneg θ),
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg θ) zero_le_two)]
  refine tsum_congr fun k ↦ ?_
  rw [poissonWeightsLp_apply, hrate]
  congr 2
  ring

/-- For `ε > 0`, the map `θ ↦ noncentralChiSqOneBCFIci hε θ` is continuous from `ℝ` into
`C_b([ε, ∞))`. -/
theorem continuous_noncentralChiSqOneBCFIci {ε : ℝ} (hε : 0 < ε) :
    Continuous (noncentralChiSqOneBCFIci hε) :=
  continuous_of_discreteMixture (hasSum_noncentralChiSqOneBCFIci hε) continuous_poissonWeightsLp
    (isBounded_range_chiSquaredOddBCFIci hε)

end NoncentralChiSqContinuity

/-! ### Private `L∞` lower-bound helper -/

private lemma le_norm_Lp_top_of_measure_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : Lp ℝ ∞ μ} {g : α → ℝ} (hfg : f =ᵐ[μ] g)
    {s : Set α} (hs : μ s ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hgs : ∀ x ∈ s, c ≤ ‖g x‖) :
    c ≤ ‖f‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖(f : α → ℝ) x‖ₑ ≤ eLpNorm (f : α → ℝ) ∞ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact eNorm_ae_le_eLpNormEssSup (f : α → ℝ) μ
  have hae : ∀ᵐ x ∂μ, f x = g x ∧ ‖(f : α → ℝ) x‖ₑ ≤ eLpNorm (f : α → ℝ) ∞ μ :=
    hfg.and h1
  have hex : ∃ x ∈ s, f x = g x ∧ ‖(f : α → ℝ) x‖ₑ ≤ eLpNorm (f : α → ℝ) ∞ μ := by
    by_contra hnone
    have hsub : s ⊆ {x | ¬ (f x = g x ∧ ‖(f : α → ℝ) x‖ₑ ≤ eLpNorm (f : α → ℝ) ∞ μ)} :=
      fun x hx h ↦ hnone ⟨x, hx, h⟩
    have hzero : μ s = 0 := measure_mono_null hsub (ae_iff.mp hae)
    exact hs hzero
  obtain ⟨x, hxs, hfx, hfx_norm⟩ := hex
  have hle : ENNReal.ofReal c ≤ eLpNorm (f : α → ℝ) ∞ μ := by
    calc
      ENNReal.ofReal c ≤ ENNReal.ofReal ‖g x‖ := ENNReal.ofReal_le_ofReal (hgs x hxs)
      _ = ‖‖g x‖‖ₑ := (Real.eNorm_eq_ofReal (norm_nonneg _)).symm
      _ = ‖g x‖ₑ := eNorm_norm (g x)
      _ = ‖(f : α → ℝ) x‖ₑ := by rw [hfx]
      _ ≤ eLpNorm (f : α → ℝ) ∞ μ := hfx_norm
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle
  rwa [ENNReal.toReal_ofReal hc, ← Lp.norm_def f] at hreal

/-! ### Example 8: shifted uniform distributions in $L_\infty(\mathbb{R})$ -/

section UniformShift

/-- The shifted uniform density `TauCeti.Probability.uniformPDFReal θ (θ + 1)` belongs to
$L_\infty(\mathbb{R})$ with respect to Lebesgue measure. -/
theorem memLp_uniformPDFReal_shift (θ : ℝ) :
    MemLp (TauCeti.Probability.uniformPDFReal θ (θ + 1)) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound TauCeti.Probability.measurable_uniformPDFReal.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioc θ (θ + 1)
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
    norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
    norm_num

/-- The shifted uniform distribution on $(\theta, \theta + 1)$ viewed via its density in
$L_\infty(\mathbb{R})$. -/
def uniformShiftLinfty (θ : ℝ) : Lp ℝ ∞ (volume : Measure ℝ) :=
  (memLp_uniformPDFReal_shift θ).toLp (TauCeti.Probability.uniformPDFReal θ (θ + 1))

/-- Almost everywhere, `uniformShiftLinfty θ` agrees with `uniformPDFReal θ (θ + 1)`. -/
theorem uniformShiftLinfty_ae (θ : ℝ) :
    (uniformShiftLinfty θ : ℝ → ℝ) =ᵐ[volume] TauCeti.Probability.uniformPDFReal θ (θ + 1) :=
  (memLp_uniformPDFReal_shift θ).coeFn_toLp

/-- The $L_\infty$-norm of `uniformShiftLinfty θ` is `1` for every `θ : ℝ`. -/
theorem norm_uniformShiftLinfty (θ : ℝ) : ‖uniformShiftLinfty θ‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [uniformShiftLinfty, Lp.norm_toLp]
    rw [eLpNorm_exponent_top TauCeti.Probability.measurable_uniformPDFReal.aestronglyMeasurable]
    have hbound : eLpNormEssSup (TauCeti.Probability.uniformPDFReal θ (θ + 1)) volume ≤
        ENNReal.ofReal 1 := by
      refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc θ (θ + 1)
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
        norm_num
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
        norm_num
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hbound
    simpa using hreal
  · refine le_norm_Lp_top_of_measure_ne_zero
      (g := TauCeti.Probability.uniformPDFReal θ (θ + 1))
      (uniformShiftLinfty_ae θ)
      (s := Set.Ioc θ (θ + 1)) ?_ zero_le_one fun x hx ↦ ?_
    · rw [Real.volume_Ioc]
      norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
      norm_num

/-- The family `uniformShiftLinfty` is bounded in $L_\infty(\mathbb{R})$. -/
theorem isBounded_range_uniformShiftLinfty :
    Bornology.IsBounded (Set.range uniformShiftLinfty) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact (norm_uniformShiftLinfty θ).le

private lemma norm_uniformShiftLinfty_sub_ge_one_of_pos (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ ‖uniformShiftLinfty (θ + δ) - uniformShiftLinfty θ‖ := by
  let g : ℝ → ℝ := fun x ↦
    TauCeti.Probability.uniformPDFReal (θ + δ) (θ + δ + 1) x -
      TauCeti.Probability.uniformPDFReal θ (θ + 1) x
  have hfg : (uniformShiftLinfty (θ + δ) - uniformShiftLinfty θ :
      Lp ℝ ∞ (volume : Measure ℝ)) =ᵐ[volume] g := by
    filter_upwards [Lp.coeFn_sub (uniformShiftLinfty (θ + δ)) (uniformShiftLinfty θ),
      uniformShiftLinfty_ae (θ + δ), uniformShiftLinfty_ae θ] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  refine le_norm_Lp_top_of_measure_ne_zero hfg (s := Set.Ioo θ (θ + min δ 1)) ?_ zero_le_one
    fun x hx ↦ ?_
  · rw [Real.volume_Ioo]
    have hm : 0 < min δ 1 := lt_min hδ zero_lt_one
    simpa [sub_eq_add_neg] using hm
  · have hx1 : x ∈ Set.Ioc θ (θ + 1) :=
      ⟨hx.1, by linarith [hx.2, min_le_right δ 1]⟩
    have hx2 : x ∉ Set.Ioc (θ + δ) (θ + δ + 1) := by
      intro hmem
      have hlt : x < θ + δ := by linarith [hx.2, min_le_left δ 1]
      exact not_lt.mpr hmem.1.le hlt
    simp only [g, TauCeti.Probability.uniformPDFReal_of_mem hx1,
      TauCeti.Probability.uniformPDFReal_of_notMem hx2]
    norm_num

/-- For any `θ : ℝ` and `δ ≠ 0`, the shifted uniform densities differ in $L_\infty(\mathbb{R})$
by at least `1`. -/
theorem norm_uniformShiftLinfty_sub_ge_one (θ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    1 ≤ ‖uniformShiftLinfty (θ + δ) - uniformShiftLinfty θ‖ := by
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hpos' : 0 < -δ := neg_pos.mpr hneg
    have hrev := norm_uniformShiftLinfty_sub_ge_one_of_pos (θ + δ) hpos'
    have heq : θ + δ + -δ = θ := by ring
    rwa [heq, norm_sub_rev] at hrev
  · exact norm_uniformShiftLinfty_sub_ge_one_of_pos θ hpos

/-- For every positive integer `n`, `‖uniformShiftLinfty (θ + 1 / n) - uniformShiftLinfty θ‖ ≥ 1`.
-/
theorem norm_uniformShiftLinfty_sub_inv_ge_one (θ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ ‖uniformShiftLinfty (θ + 1 / (n : ℝ)) - uniformShiftLinfty θ‖ :=
  norm_uniformShiftLinfty_sub_ge_one θ (one_div_ne_zero (Nat.cast_ne_zero.mpr hn))

/-- The map `θ ↦ uniformShiftLinfty θ` is not continuous into $L_\infty(\mathbb{R})$. -/
theorem not_continuous_uniformShiftLinfty : ¬ Continuous uniformShiftLinfty := by
  intro hc
  have h0 : ContinuousAt uniformShiftLinfty 0 := hc.continuousAt
  rw [Metric.continuousAt_iff] at h0
  obtain ⟨δ, hδ, hball⟩ := h0 1 zero_lt_one
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt : ‖uniformShiftLinfty (δ / 2) - uniformShiftLinfty 0‖ < 1 := by
    simpa [dist_eq_norm] using hball hmem
  have hge : 1 ≤ ‖uniformShiftLinfty (0 + δ / 2) - uniformShiftLinfty 0‖ :=
    norm_uniformShiftLinfty_sub_ge_one 0 (half_pos hδ).ne'
  rw [zero_add] at hge
  exact not_le.mpr hlt hge

/-- No discrete mixture representation of `uniformShiftLinfty` in $L_\infty(\mathbb{R})$ can
simultaneously have `ℓ¹`-continuous weights and bounded mixing elements. -/
theorem not_exists_continuous_bounded_discreteMixture_uniformShift {E : Type*} :
    ¬ ∃ (w : ℝ → lp (fun _ : E ↦ ℝ) 1) (Q : E → Lp ℝ ∞ (volume : Measure ℝ)),
      (∀ θ, HasSum (fun i ↦ w θ i • Q i) (uniformShiftLinfty θ)) ∧
        Continuous w ∧ Bornology.IsBounded (Set.range Q) := by
  rintro ⟨w, Q, hP, hw, hQ⟩
  exact not_continuous_uniformShiftLinfty (continuous_of_discreteMixture hP hw hQ)

end UniformShift

/-! ### Example 9: noncentral double exponential distributions in $L_\infty(\mathbb{R}_+)$ -/

section NoncentralDexp

/-- Density of the noncentral folded double exponential distribution `|X + θ|` (for `θ ≥ 0`),
supported on `(0, ∞)`. -/
def noncentralDexpPDF (θ y : ℝ) : ℝ :=
  if 0 < y then (Real.exp (-|y - θ|) + Real.exp (-y - θ)) / 2 else 0

/-- Continuous extension on `[0, ∞)` of the noncentral folded double exponential density. -/
def noncentralDexpPDFCont (θ y : ℝ) : ℝ :=
  (Real.exp (-|y - θ|) + Real.exp (-y - θ)) / 2

/-- Piecewise derivative `g_θ` of `noncentralDexpPDFCont θ` on `(0, ∞) \ {θ}`. -/
def noncentralDexpDeriv (θ z : ℝ) : ℝ :=
  if 0 < z then
    (if z ≤ θ then Real.exp (-θ) * (Real.exp z - Real.exp (-z)) / 2
     else -Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2)
  else 0

@[simp]
theorem noncentralDexpPDF_of_pos {θ y : ℝ} (hy : 0 < y) :
    noncentralDexpPDF θ y = (Real.exp (-|y - θ|) + Real.exp (-y - θ)) / 2 := by
  simp [noncentralDexpPDF, hy]

@[simp]
theorem noncentralDexpPDF_of_nonpos {θ y : ℝ} (hy : y ≤ 0) :
    noncentralDexpPDF θ y = 0 := by
  simp [noncentralDexpPDF, not_lt.mpr hy]

/-- Evaluation formula for `noncentralDexpPDFCont`. -/
theorem noncentralDexpPDFCont_def (θ y : ℝ) :
    noncentralDexpPDFCont θ y = (Real.exp (-|y - θ|) + Real.exp (-y - θ)) / 2 :=
  rfl

@[simp]
theorem noncentralDexpDeriv_of_nonpos {θ z : ℝ} (hz : z ≤ 0) :
    noncentralDexpDeriv θ z = 0 := by
  simp [noncentralDexpDeriv, not_lt.mpr hz]

/-- Evaluation of `noncentralDexpDeriv θ z` on `(0, θ]`. -/
theorem noncentralDexpDeriv_of_pos_le {θ z : ℝ} (hz0 : 0 < z) (hzθ : z ≤ θ) :
    noncentralDexpDeriv θ z = Real.exp (-θ) * (Real.exp z - Real.exp (-z)) / 2 := by
  simp [noncentralDexpDeriv, hz0, hzθ]

/-- Evaluation of `noncentralDexpDeriv θ z` on `(θ, ∞)` (with `0 < z`). -/
theorem noncentralDexpDeriv_of_lt {θ z : ℝ} (hz0 : 0 < z) (hθz : θ < z) :
    noncentralDexpDeriv θ z = -Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 := by
  simp [noncentralDexpDeriv, hz0, not_le.mpr hθz]

/-- For `θ ≥ 0`, the law of `|X + θ|` when `X` has standard Laplace law `laplaceMeasure 0 1` has
Lebesgue density `noncentralDexpPDF θ`. -/
theorem noncentralDexp_eq_withDensity {θ : ℝ} (hθ : 0 ≤ θ) :
    (TauCeti.Probability.laplaceMeasure 0 1).map (fun x ↦ |x + θ|) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (noncentralDexpPDF θ y)) := by
  have hcomp : (fun x : ℝ ↦ |x + θ|) = (|·|) ∘ (fun x ↦ x + θ) := rfl
  have hadd : Measurable fun x : ℝ ↦ x + θ := by fun_prop
  rw [hcomp, ← Measure.map_map continuous_abs.measurable hadd,
    TauCeti.Probability.laplaceMeasure_map_add_const 0 θ 1, zero_add,
    TauCeti.Probability.laplaceMeasure_eq_withDensity,
    TauCeti.Probability.map_abs_withDensity (TauCeti.Probability.measurable_laplacePDF θ 1)]
  congr 1
  ext y
  by_cases hy : 0 < y
  · have hyθ : 0 ≤ y + θ := add_nonneg hy.le hθ
    have habs : |-y - θ| = y + θ := by
      rw [show -y - θ = -(y + θ) by ring, abs_neg, abs_of_nonneg hyθ]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
      TauCeti.Probability.laplacePDF_of_pos one_pos,
      TauCeti.Probability.laplacePDF_of_pos one_pos,
      noncentralDexpPDF_of_pos hy]
    have hnn1 : 0 ≤ (2 * (1 : ℝ))⁻¹ * Real.exp (-|y - θ| / 1) := by positivity
    rw [← ENNReal.ofReal_add hnn1 (by positivity)]
    congr 1
    rw [habs]
    ring_nf
  · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hy),
      noncentralDexpPDF_of_nonpos (not_lt.mp hy), ENNReal.ofReal_zero]

private lemma noncentralDexpPDFCont_eq_left {θ y : ℝ} (hy : y ≤ θ) :
    noncentralDexpPDFCont θ y = Real.exp (-θ) * (Real.exp y + Real.exp (-y)) / 2 := by
  rw [noncentralDexpPDFCont_def, abs_of_nonpos (sub_nonpos.mpr hy)]
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

private lemma noncentralDexpPDFCont_eq_right {θ y : ℝ} (hy : θ ≤ y) :
    noncentralDexpPDFCont θ y = Real.exp (-y) * (Real.exp θ + Real.exp (-θ)) / 2 := by
  rw [noncentralDexpPDFCont_def, abs_of_nonneg (sub_nonneg.mpr hy)]
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

private lemma hasDerivAt_leftAntideriv (θ z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-θ) * (Real.exp u + Real.exp (-u)) / 2)
      (Real.exp (-θ) * (Real.exp z - Real.exp (-z)) / 2) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u) (Real.exp z) z := Real.hasDerivAt_exp z
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have h3 := (h1.add h2).const_mul (Real.exp (-θ)) |>.div_const 2
  refine h3.congr_deriv ?_
  ring

private lemma hasDerivAt_rightAntideriv (θ z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u) * (Real.exp θ + Real.exp (-θ)) / 2)
      (-Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have h2 := (h1.mul_const (Real.exp θ + Real.exp (-θ))).div_const 2
  refine h2.congr_deriv ?_
  ring

/-- Fundamental theorem representation on `[0, ∞)`: for `0 ≤ θ` and `0 ≤ y`,
`noncentralDexpPDFCont θ y =`
`noncentralDexpPDFCont θ 0 + ∫ z in (0 : ℝ)..y, noncentralDexpDeriv θ z`. -/
theorem noncentralDexpPDFCont_eq_integral {θ y : ℝ} (hθ : 0 ≤ θ) (hy : 0 ≤ y) :
    noncentralDexpPDFCont θ y =
      noncentralDexpPDFCont θ 0 + ∫ z in (0 : ℝ)..y, noncentralDexpDeriv θ z := by
  let F₁ : ℝ → ℝ := fun u ↦ Real.exp (-θ) * (Real.exp u + Real.exp (-u)) / 2
  let g₁ : ℝ → ℝ := fun u ↦ Real.exp (-θ) * (Real.exp u - Real.exp (-u)) / 2
  let F₂ : ℝ → ℝ := fun u ↦ Real.exp (-u) * (Real.exp θ + Real.exp (-θ)) / 2
  let g₂ : ℝ → ℝ := fun u ↦ -Real.exp (-u) * (Real.exp θ + Real.exp (-θ)) / 2
  have hF₁0 : noncentralDexpPDFCont θ 0 = F₁ 0 := by
    rw [noncentralDexpPDFCont_eq_left hθ]
  have hg₁_cont : Continuous g₁ := by fun_prop
  have hg₂_cont : Continuous g₂ := by fun_prop
  have hg₁_eq : ∀ z, 0 ≤ z → z ≤ θ → noncentralDexpDeriv θ z = g₁ z := by
    intro z hz0 hzθ
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · simp [g₁]
    · exact noncentralDexpDeriv_of_pos_le hzpos hzθ
  rcases le_or_gt y θ with hyθ | hθy
  · have heq : Set.EqOn (noncentralDexpDeriv θ) g₁ (Set.uIcc 0 y) := by
      intro z hz
      rw [Set.uIcc_of_le hy] at hz
      exact hg₁_eq z hz.1 (hz.2.trans hyθ)
    have hint_g₁ : ∫ z in (0 : ℝ)..y, g₁ z = F₁ y - F₁ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ hasDerivAt_leftAntideriv θ z) (hg₁_cont.intervalIntegrable 0 y)
    rw [intervalIntegral.integral_congr heq, hint_g₁, hF₁0, noncentralDexpPDFCont_eq_left hyθ]
    ring
  · have heq1 : Set.EqOn (noncentralDexpDeriv θ) g₁ (Set.uIcc 0 θ) := by
      intro z hz
      rw [Set.uIcc_of_le hθ] at hz
      exact hg₁_eq z hz.1 hz.2
    have heq2 : Set.EqOn (noncentralDexpDeriv θ) g₂ (Set.Ioc θ y) := by
      intro z hz
      exact noncentralDexpDeriv_of_lt (hθ.trans_lt hz.1) hz.1
    have hi1 : IntervalIntegrable (noncentralDexpDeriv θ) volume 0 θ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ]
      exact ((hg₁_cont.intervalIntegrable 0 θ).1).congr_fun
        (fun z hz ↦ (hg₁_eq z hz.1.le hz.2).symm) measurableSet_Ioc
    have hi2 : IntervalIntegrable (noncentralDexpDeriv θ) volume θ y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθy.le]
      exact ((hg₂_cont.intervalIntegrable θ y).1).congr_fun
        (fun z hz ↦ (heq2 hz).symm) measurableSet_Ioc
    have hint1 : ∫ z in (0 : ℝ)..θ, noncentralDexpDeriv θ z = F₁ θ - F₁ 0 := by
      rw [intervalIntegral.integral_congr heq1]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ hasDerivAt_leftAntideriv θ z) (hg₁_cont.intervalIntegrable 0 θ)
    have hint2 : ∫ z in θ..y, noncentralDexpDeriv θ z = F₂ y - F₂ θ := by
      rw [intervalIntegral.integral_of_le hθy.le, setIntegral_congr_fun measurableSet_Ioc heq2,
        ← intervalIntegral.integral_of_le hθy.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ hasDerivAt_rightAntideriv θ z) (hg₂_cont.intervalIntegrable θ y)
    have hmatch : F₁ θ = F₂ θ := rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, hmatch,
      hF₁0, noncentralDexpPDFCont_eq_right hθy.le]
    ring

/-- For `y > 0` with `y ≠ θ` (in particular for `0 ≤ θ`), `noncentralDexpPDFCont θ` is
differentiable at `y` with derivative `noncentralDexpDeriv θ y`. -/
theorem hasDerivAt_noncentralDexpPDFCont {θ y : ℝ} (hy0 : 0 < y) (hyθ : y ≠ θ) :
    HasDerivAt (noncentralDexpPDFCont θ) (noncentralDexpDeriv θ y) y := by
  rcases lt_or_gt_of_ne hyθ with hlt | hgt
  · rw [noncentralDexpDeriv_of_pos_le hy0 hlt.le]
    have hderiv := hasDerivAt_leftAntideriv θ y
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu
    exact noncentralDexpPDFCont_eq_left (le_of_lt hu)
  · rw [noncentralDexpDeriv_of_lt hy0 hgt]
    have hderiv := hasDerivAt_rightAntideriv θ y
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u hu
    exact noncentralDexpPDFCont_eq_right (le_of_lt hu)

/-- Left-hand limit of `noncentralDexpDeriv θ` at `θ > 0`. -/
theorem tendsto_noncentralDexpDeriv_nhdsLT {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (noncentralDexpDeriv θ) (𝓝[<] θ) (𝓝 ((1 - Real.exp (-2 * θ)) / 2)) := by
  have hcont : Continuous fun z : ℝ ↦ Real.exp (-θ) * (Real.exp z - Real.exp (-z)) / 2 := by
    fun_prop
  have hlim : Tendsto (fun z : ℝ ↦ Real.exp (-θ) * (Real.exp z - Real.exp (-z)) / 2)
      (𝓝[<] θ) (𝓝 ((1 - Real.exp (-2 * θ)) / 2)) := by
    have heval : Real.exp (-θ) * (Real.exp θ - Real.exp (-θ)) / 2 =
        (1 - Real.exp (-2 * θ)) / 2 := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
        show (-θ : ℝ) + θ = 0 by ring, show (-θ : ℝ) + -θ = -2 * θ by ring, Real.exp_zero]
    rw [← heval]
    exact (hcont.continuousAt (x := θ)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hθ] with z hz
  exact (noncentralDexpDeriv_of_pos_le hz.1 hz.2.le).symm

/-- Right-hand limit of `noncentralDexpDeriv θ` at `θ ≥ 0`. -/
theorem tendsto_noncentralDexpDeriv_nhdsGT {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (noncentralDexpDeriv θ) (𝓝[>] θ) (𝓝 (-(1 + Real.exp (-2 * θ)) / 2)) := by
  have hcont : Continuous fun z : ℝ ↦ -Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 := by
    fun_prop
  have hlim : Tendsto (fun z : ℝ ↦ -Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2)
      (𝓝[>] θ) (𝓝 (-(1 + Real.exp (-2 * θ)) / 2)) := by
    have heval : -Real.exp (-θ) * (Real.exp θ + Real.exp (-θ)) / 2 =
        -(1 + Real.exp (-2 * θ)) / 2 := by
      rw [neg_mul, mul_add, ← Real.exp_add, ← Real.exp_add,
        show (-θ : ℝ) + θ = 0 by ring, show (-θ : ℝ) + -θ = -2 * θ by ring, Real.exp_zero]
    rw [← heval]
    exact (hcont.continuousAt (x := θ)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : θ < z)
  exact (noncentralDexpDeriv_of_lt (hθ.trans_lt hz) hz).symm

private lemma measurable_noncentralDexpDeriv (θ : ℝ) : Measurable (noncentralDexpDeriv θ) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine Measurable.ite measurableSet_Iic ?_ ?_ <;> fun_prop

private lemma norm_noncentralDexpDeriv_le_of_pos_le {θ z : ℝ} (hz : 0 < z) (hzθ : z ≤ θ) :
    ‖noncentralDexpDeriv θ z‖ ≤ 1 := by
  rw [noncentralDexpDeriv_of_pos_le hz hzθ, Real.norm_eq_abs, abs_of_nonneg]
  · have hexp : Real.exp (-θ) * (Real.exp z - Real.exp (-z)) / 2 ≤
        Real.exp (-θ) * Real.exp z / 2 := by
      gcongr
      exact sub_le_self _ (Real.exp_pos _).le
    refine hexp.trans ?_
    rw [← Real.exp_add]
    have hle1 : Real.exp (-θ + z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have hle : Real.exp (-z) ≤ Real.exp z := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) (by norm_num)

/-- The derivative `noncentralDexpDeriv θ` belongs to $L_\infty(\mathbb{R}_+)$. -/
theorem memLp_noncentralDexpDeriv (θ : ℝ) :
    MemLp (noncentralDexpDeriv θ) ∞ (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine memLp_top_of_bound (measurable_noncentralDexpDeriv θ).aestronglyMeasurable
    (max 1 ((Real.exp θ + Real.exp (-θ)) / 2)) (ae_of_all _ fun z ↦ ?_)
  by_cases hz : 0 < z
  · by_cases hzθ : z ≤ θ
    · exact (norm_noncentralDexpDeriv_le_of_pos_le hz hzθ).trans (le_max_left _ _)
    · rw [noncentralDexpDeriv_of_lt hz (lt_of_not_ge hzθ), Real.norm_eq_abs]
      have hneg : -Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 ≤ 0 := by
        have hp : 0 ≤ Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 := by positivity
        linarith
      rw [abs_of_nonpos hneg]
      refine le_trans ?_ (le_max_right _ _)
      have he1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpos : 0 ≤ (Real.exp θ + Real.exp (-θ)) := by positivity
      calc
        -(-Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2)
            = Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 := by ring
        _ ≤ 1 * (Real.exp θ + Real.exp (-θ)) / 2 := by gcongr
        _ = (Real.exp θ + Real.exp (-θ)) / 2 := by ring
  · rw [noncentralDexpDeriv_of_nonpos (not_lt.mp hz), norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- The derivative `noncentralDexpDeriv θ` viewed as an element of $L_\infty(\mathbb{R}_+)$. -/
def noncentralDexpDerivLinfty (θ : ℝ) : Lp ℝ ∞ (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (memLp_noncentralDexpDeriv θ).toLp (noncentralDexpDeriv θ)

/-- Almost everywhere on `(0, ∞)`, `noncentralDexpDerivLinfty θ` agrees with
`noncentralDexpDeriv θ`. -/
theorem noncentralDexpDerivLinfty_ae (θ : ℝ) :
    (noncentralDexpDerivLinfty θ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      noncentralDexpDeriv θ :=
  (memLp_noncentralDexpDeriv θ).coeFn_toLp

/-- For `θ ≥ 0`, `noncentralDexpDerivLinfty θ` has $L_\infty(\mathbb{R}_+)$-norm at most `1`. -/
theorem norm_noncentralDexpDerivLinfty_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖noncentralDexpDerivLinfty θ‖ ≤ 1 := by
  rw [noncentralDexpDerivLinfty, Lp.norm_toLp,
    eLpNorm_exponent_top (measurable_noncentralDexpDeriv θ).aestronglyMeasurable]
  have hbound : eLpNormEssSup (noncentralDexpDeriv θ) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
      ENNReal.ofReal 1 := by
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun z ↦ ?_)
    by_cases hz : 0 < z
    · by_cases hzθ : z ≤ θ
      · exact norm_noncentralDexpDeriv_le_of_pos_le hz hzθ
      · have hθz : θ < z := lt_of_not_ge hzθ
        rw [noncentralDexpDeriv_of_lt hz hθz, Real.norm_eq_abs]
        have hneg : -Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 ≤ 0 := by
          have hp : 0 ≤ Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2 := by positivity
          linarith
        rw [abs_of_nonpos hneg]
        have h1 : Real.exp (-z + θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : Real.exp (-z + -θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc
          -(-Real.exp (-z) * (Real.exp θ + Real.exp (-θ)) / 2)
              = (Real.exp (-z + θ) + Real.exp (-z + -θ)) / 2 := by
            rw [Real.exp_add, Real.exp_add]; ring
          _ ≤ (1 + 1) / 2 := by gcongr
          _ = 1 := by norm_num
    · rw [noncentralDexpDeriv_of_nonpos (not_lt.mp hz), norm_zero]
      exact zero_le_one
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hbound
  simpa using hreal

/-- For `0 ≤ θ₁ < θ₂`, the $L_\infty(\mathbb{R}_+)$-distance between
`noncentralDexpDerivLinfty θ₂` and `noncentralDexpDerivLinfty θ₁` is at least `exp (θ₁ - θ₂)`. -/
theorem exp_sub_le_norm_noncentralDexpDerivLinfty_sub {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ < θ₂) :
    Real.exp (θ₁ - θ₂) ≤ ‖noncentralDexpDerivLinfty θ₂ - noncentralDexpDerivLinfty θ₁‖ := by
  let g : ℝ → ℝ := fun z ↦ noncentralDexpDeriv θ₂ z - noncentralDexpDeriv θ₁ z
  have hfg : (noncentralDexpDerivLinfty θ₂ - noncentralDexpDerivLinfty θ₁ :
      Lp ℝ ∞ (volume.restrict (Set.Ioi (0 : ℝ)))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [Lp.coeFn_sub (noncentralDexpDerivLinfty θ₂) (noncentralDexpDerivLinfty θ₁),
      noncentralDexpDerivLinfty_ae θ₂, noncentralDexpDerivLinfty_ae θ₁] with z hz1 hz2 hz3
    rw [hz1, Pi.sub_apply, hz2, hz3]
  refine le_norm_Lp_top_of_measure_ne_zero hfg (s := Set.Ioo θ₁ θ₂) ?_
    (Real.exp_pos _).le fun z hz ↦ ?_
  · rw [Measure.restrict_apply measurableSet_Ioo]
    have hinter : Set.Ioo θ₁ θ₂ ∩ Set.Ioi (0 : ℝ) = Set.Ioo θ₁ θ₂ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, and_iff_left_iff_imp]
      intro hz
      exact hθ₁.trans_lt hz.1
    rw [hinter, Real.volume_Ioo]
    simpa using hθ
  · have hz0 : 0 < z := hθ₁.trans_lt hz.1
    have hdiff : g z =
        (Real.exp (z - θ₂) + Real.exp (θ₁ - z) +
          (Real.exp (-z - θ₁) - Real.exp (-z - θ₂))) / 2 := by
      dsimp only [g]
      rw [noncentralDexpDeriv_of_pos_le hz0 hz.2.le, noncentralDexpDeriv_of_lt hz0 hz.1]
      have ha1 : Real.exp (-θ₂) * Real.exp z = Real.exp (z - θ₂) := by
        rw [← Real.exp_add]; ring_nf
      have ha2 : Real.exp (-θ₂) * Real.exp (-z) = Real.exp (-z - θ₂) := by
        rw [← Real.exp_add]; ring_nf
      have ha3 : Real.exp (-z) * Real.exp θ₁ = Real.exp (θ₁ - z) := by
        rw [← Real.exp_add]; ring_nf
      have ha4 : Real.exp (-z) * Real.exp (-θ₁) = Real.exp (-z - θ₁) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have h1 : Real.exp (θ₁ - θ₂) ≤ Real.exp (z - θ₂) :=
      Real.exp_le_exp.mpr (by linarith [hz.1])
    have h2 : Real.exp (θ₁ - θ₂) ≤ Real.exp (θ₁ - z) :=
      Real.exp_le_exp.mpr (by linarith [hz.2])
    have h3 : 0 ≤ Real.exp (-z - θ₁) - Real.exp (-z - θ₂) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    have hge : Real.exp (θ₁ - θ₂) ≤ g z := by
      rw [hdiff]
      linarith
    exact hge.trans (Real.le_norm_self _)

/-- The map `θ ↦ noncentralDexpDerivLinfty θ` from `[0, ∞)` into $L_\infty(\mathbb{R}_+)$ is not
continuous. -/
theorem not_continuous_noncentralDexpDerivLinfty :
    ¬ Continuous (fun θ : Set.Ici (0 : ℝ) ↦ noncentralDexpDerivLinfty θ.1) := by
  intro hc
  let θ₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have h0 : ContinuousAt (fun θ : Set.Ici (0 : ℝ) ↦ noncentralDexpDerivLinfty θ.1) θ₀ :=
    hc.continuousAt
  rw [Metric.continuousAt_iff] at h0
  obtain ⟨δ, hδ, hball⟩ := h0 (Real.exp (-1)) (Real.exp_pos (-1))
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ) zero_lt_one
  have hη_le : η ≤ 1 := min_le_right _ _
  let θ₁ : Set.Ici (0 : ℝ) := ⟨η, hη_pos.le⟩
  have hdist : dist θ₁ θ₀ < δ := by
    change dist η 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt : ‖noncentralDexpDerivLinfty η - noncentralDexpDerivLinfty 0‖ < Real.exp (-1) := by
    simpa [dist_eq_norm, θ₁, θ₀] using hball hdist
  have hge : Real.exp (-1) ≤ ‖noncentralDexpDerivLinfty η - noncentralDexpDerivLinfty 0‖ := by
    have h1 := exp_sub_le_norm_noncentralDexpDerivLinfty_sub le_rfl hη_pos
    rw [zero_sub] at h1
    exact (Real.exp_le_exp.mpr (neg_le_neg hη_le)).trans h1
  exact not_le.mpr hlt hge

/-- No discrete mixture representation of `θ ↦ noncentralDexpDerivLinfty θ.1` in
$L_\infty(\mathbb{R}_+)$ can simultaneously have `ℓ¹`-continuous weights and bounded mixing
elements. -/
theorem not_exists_continuous_bounded_discreteMixture_noncentralDexp {E : Type*} :
    ¬ ∃ (w : Set.Ici (0 : ℝ) → lp (fun _ : E ↦ ℝ) 1)
        (Q : E → Lp ℝ ∞ (volume.restrict (Set.Ioi (0 : ℝ)))),
      (∀ θ, HasSum (fun i ↦ w θ i • Q i) (noncentralDexpDerivLinfty θ.1)) ∧
        Continuous w ∧ Bornology.IsBounded (Set.range Q) := by
  rintro ⟨w, Q, hP, hw, hQ⟩
  exact not_continuous_noncentralDexpDerivLinfty (continuous_of_discreteMixture hP hw hQ)

end NoncentralDexp

end Papers.arxiv_2206_11094
