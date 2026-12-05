module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nafy Ngom, Aladji Babacar Niang, Soumaila
   Dembele, Gane Samb Lo, "Elements of Randoms Analysis about the Gamma Generalized Hyperbolic
   Distribution Levy Stochastic Process", arXiv:2212.06268 (v1), https://arxiv.org/abs/2212.06268.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Infinite Divisibility Criteria and Classical Infinitely Divisible Laws

This module formalizes Subsection 1.1 of Nafy Ngom, Aladji Babacar Niang, Soumaila Dembelé, and
Gane Samb Lo, *Elements of Random Analysis about the Gamma Generalized Hyperbolic Distribution Lévy
Stochastic Process* (`arXiv:2212.06268v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06268.IsInfDivIIDSum`,
  `Papers.arxiv_2212_06268.isInfDivIIDSum_iff_isInfinitelyDivisible`: i.i.d.-sum
  characterization (Criterion 1) of `ProbabilityTheory.IsInfinitelyDivisible`.
* `Papers.arxiv_2212_06268.isInfinitelyDivisible_iff_forall_charFun_pow`,
  `Papers.arxiv_2212_06268.laplaceTransform`,
  `Papers.arxiv_2212_06268.ae_nonneg_of_Iio_zero_eq_zero`,
  `Papers.arxiv_2212_06268.convolutionRoot_Iio_zero_eq_zero`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_iff_forall_laplaceTransform_pow`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_iff_forall_laplaceTransform_rpow`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_iff_exists_continuous_log_charFun_div`:
  characteristic-function and Laplace-transform power and fractional-power criteria (Criteria 2–3).
* `Papers.arxiv_2212_06268.charFun_gaussianReal_eq`,
  `Papers.arxiv_2212_06268.convolutionPower_gaussianReal_div`,
  `Papers.arxiv_2212_06268.charFun_gaussianReal_div`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_gaussianReal`,
  `Papers.arxiv_2212_06268.shiftedPoissonMeasure`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_shiftedPoissonMeasure`,
  `Papers.arxiv_2212_06268.shiftedGammaMeasure`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_shiftedGammaMeasure`,
  `Papers.arxiv_2212_06268.isInfinitelyDivisible_shiftedGammaMeasure_self`: characteristic
  functions, explicit $n$-th convolution roots, and infinite divisibility of Gaussian, shifted
  Poisson, and shifted Gamma laws.

## Source correspondence

* `2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`:
  Subsection 1.1 (`\label{ss_01_01}`, `\label{crit1}`–`\label{crit3}`, lines 115–150).

## Formalization Notes

None for Subsection 1.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Real RealInnerProductSpace Topology

namespace Papers.arxiv_2212_06268

/-! ### Subsection 1.1: Infinite divisibility criteria -/

/-- Decomposability into i.i.d. sums: a probability measure `μ` on `ℝ` is realizable for every
`n ≥ 1` as the law of the sum of `n` i.i.d. real random variables on some probability space. -/
def IsInfDivIIDSum (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∃ ν : Measure ℝ, ∀ i, HasLaw (X i) ν P) ∧
        HasLaw (fun ω ↦ ∑ i, X i ω) μ P

theorem isInfDivIIDSum_def (μ : Measure ℝ) :
    IsInfDivIIDSum μ ↔ IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∃ ν : Measure ℝ, ∀ i, HasLaw (X i) ν P) ∧
          HasLaw (fun ω ↦ ∑ i, X i ω) μ P := Iff.rfl

@[simp, grind =]
theorem isInfDivIIDSum_iff (μ : Measure ℝ) :
    IsInfDivIIDSum μ ↔ IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∃ ν : Measure ℝ, ∀ i, HasLaw (X i) ν P) ∧
          HasLaw (fun ω ↦ ∑ i, X i ω) μ P := Iff.rfl

private theorem map_sum_pi_eq_convolutionPower (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ν).map (fun x : Fin n → ℝ ↦ ∑ i, x i) = ν.convolutionPower n := by
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  rw [Measure.charFun_convolutionPower, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n ↦ fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I))]
  simp [charFun_apply_real]

/-- **First criterion for infinite divisibility**: `IsInfDivIIDSum μ` holds iff `μ` is infinitely
divisible in the convolution-root sense `ProbabilityTheory.IsInfinitelyDivisible μ`. -/
theorem isInfDivIIDSum_iff_isInfinitelyDivisible (μ : Measure ℝ) :
    IsInfDivIIDSum μ ↔ ProbabilityTheory.IsInfinitelyDivisible μ := by
  rw [isInfDivIIDSum_iff, ProbabilityTheory.isInfinitelyDivisible_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall n hn ↦ ?_, fun hall n hn ↦ ?_⟩
  · obtain ⟨Ω, mΩ, P, X, hP, hindep, ⟨ν, hX⟩, hsum⟩ := hall n hn
    have hν : IsProbabilityMeasure ν := (hX ⟨0, hn⟩).isProbabilityMeasure_iff.mp hP
    let := hP
    have hsum' : HasLaw (fun ω ↦ ∑ i, X i ω)
        ((Measure.pi fun _ : Fin n ↦ ν).map (fun x : Fin n → ℝ ↦ ∑ i, x i)) P :=
      (hasLaw_map (X := fun x : Fin n → ℝ ↦ ∑ i, x i) (by fun_prop)).comp (hindep.hasLaw_pi hX)
    exact ⟨ν, hν, by rw [← map_sum_pi_eq_convolutionPower ν n, ← hsum'.map_eq, hsum.map_eq]⟩
  · obtain ⟨ν, hν, hpow⟩ := hall n hn
    exact ⟨Fin n → ℝ, inferInstance, Measure.pi fun _ ↦ ν, fun i ω ↦ ω i, inferInstance,
      iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id),
      ⟨ν, fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw⟩,
      ⟨by fun_prop, by rw [map_sum_pi_eq_convolutionPower ν n, hpow]⟩⟩

/-- **Second criterion for infinite divisibility (characteristic-function form)**. -/
theorem isInfinitelyDivisible_iff_forall_charFun_pow (μ : Measure ℝ) :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        ∀ t : ℝ, charFun μ t = (charFun ν t) ^ n := by
  rw [ProbabilityTheory.isInfinitelyDivisible_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall n hn ↦ ?_, fun hall n hn ↦ ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := hall n hn
    exact ⟨ν, hν, fun t ↦ Measure.charFun_convolutionPower ν n t⟩
  · obtain ⟨ν, hν, hcf⟩ := hall n hn
    exact ⟨ν, hν, Measure.ext_of_charFun <| funext fun t ↦ by
      rw [Measure.charFun_convolutionPower, hcf t]⟩

/-- Laplace transform `φ_μ(t) = ∫ exp(-t x) dμ(x)` of a measure `μ` on `ℝ`. -/
def laplaceTransform (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, Real.exp (-t * x) ∂μ

theorem laplaceTransform_def (μ : Measure ℝ) (t : ℝ) :
    laplaceTransform μ t = ∫ x, Real.exp (-t * x) ∂μ := by rfl

/-- Almost-everywhere nonnegativity for measures assigning zero mass to `(-∞, 0)`. -/
theorem ae_nonneg_of_Iio_zero_eq_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_le.mp hx) hμ

private theorem integrable_exp_neg_mul_of_Iio_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_Iio_zero_eq_zero hμ] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith)

private theorem laplaceTransform_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ laplaceTransform μ t :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

private theorem conv_Iio_zero_eq_zero {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) : (μ ∗ ν) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio (0 : ℝ) ⊆
      (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_preimage, mem_Iio] at hxy
    rcases lt_or_ge x 0 with hx | hx
    · exact Or.inl ⟨hx, trivial⟩
    · exact Or.inr ⟨trivial, mem_Iio.mpr (by linarith)⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_) <;> simp [Measure.prod_prod, hμ, hν]

private theorem convolutionPower_Iio_zero_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (n : ℕ) : ν.convolutionPower n (Iio 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Measure.convolutionPower_succ]; exact conv_Iio_zero_eq_zero ih hν

private theorem laplaceTransform_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    laplaceTransform (μ ∗ ν) t = laplaceTransform μ t * laplaceTransform ν t := by
  rw [laplaceTransform_def,
    integral_conv (integrable_exp_neg_mul_of_Iio_zero (conv_Iio_zero_eq_zero hμ hν) ht)]
  simp_rw [mul_add, Real.exp_add, integral_const_mul]
  rw [integral_mul_const, ← laplaceTransform_def, ← laplaceTransform_def]

private theorem laplaceTransform_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    laplaceTransform (ν.convolutionPower n) t = (laplaceTransform ν t) ^ n := by
  induction n with
  | zero => simp [laplaceTransform_def]
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      laplaceTransform_conv (convolutionPower_Iio_zero_eq_zero hν n) hν ht, ih, pow_succ]

private theorem ext_of_laplaceTransform_nonneg {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (h : ∀ t : ℝ, 0 ≤ t → laplaceTransform μ t = laplaceTransform ν t) : μ = ν := by
  have hμ_ae := ae_nonneg_of_Iio_zero_eq_zero hμ
  have hν_ae := ae_nonneg_of_Iio_zero_eq_zero hν
  have hmap_eq : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_congr_ae (hμ_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])),
      integral_congr_ae (hν_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx]))]
    exact h t ht
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hid : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[ρ] id :=
      hρ.mono fun x hx ↦ Real.coe_toNNReal x hx
    rw [Measure.map_congr hid, Measure.map_id]
  rw [← hback μ hμ_ae, hmap_eq, hback ν hν_ae]

private theorem pow_measure_Iic_le_convolutionPower (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) : ∀ m : ℕ, 1 ≤ m → ν (Iic a) ^ m ≤ ν.convolutionPower m (Iic ((m : ℝ) * a))
  | 0, hm => absurd hm (by omega)
  | 1, _ => by rw [Nat.cast_one, one_mul, Measure.convolutionPower_one, pow_one]
  | m + 2, _ => by
    have ih := pow_measure_Iic_le_convolutionPower ν a (m + 1) (by omega)
    rw [pow_succ, Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add measurableSet_Iic]
    have hsub : Iic (((m + 1 : ℕ) : ℝ) * a) ×ˢ Iic a ⊆
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic (((m + 2 : ℕ) : ℝ) * a) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_Iic, mem_preimage] at hx hy ⊢; push_cast at hx ⊢; linarith
    calc ν (Iic a) ^ (m + 1) * ν (Iic a)
        ≤ ν.convolutionPower (m + 1) (Iic (((m + 1 : ℕ) : ℝ) * a)) * ν (Iic a) := by gcongr
      _ = ((ν.convolutionPower (m + 1)).prod ν) (Iic (((m + 1 : ℕ) : ℝ) * a) ×ˢ Iic a) := by
          rw [Measure.prod_prod]
      _ ≤ _ := measure_mono hsub

/-- Any probability `n`-th convolution root (`n ≥ 1`) of a probability measure concentrated on
`[0, ∞)` is itself concentrated on `[0, ∞)`. -/
theorem convolutionRoot_Iio_zero_eq_zero {μ ν : Measure ℝ}
    (hμ : μ (Iio 0) = 0) [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    (hpow : ν.convolutionPower n = μ) : ν (Iio 0) = 0 := by
  have hcover : Iio (0 : ℝ) ⊆ ⋃ k : ℕ, Iic (-(((k : ℝ) + 1)⁻¹)) := by
    intro x (hx : x < 0)
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)⁻¹
    refine mem_iUnion.mpr ⟨k, mem_Iic.mpr ?_⟩
    have hinv : ((k : ℝ) + 1)⁻¹ < -x :=
      (inv_lt_comm₀ (neg_pos.mpr hx) (by positivity)).mp (hk.trans (by linarith))
    linarith
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  set a : ℝ := -(((k : ℝ) + 1)⁻¹)
  have hna : (n : ℝ) * a < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (neg_neg_of_pos (by positivity))
  have hle : ν (Iic a) ^ n ≤ 0 :=
    (pow_measure_Iic_le_convolutionPower ν a n hn).trans <|
      (measure_mono fun _ hx ↦ lt_of_le_of_lt hx hna).trans_eq (by rw [hpow, hμ])
  by_contra hne
  exact pow_ne_zero n hne (nonpos_iff_eq_zero.mp hle)

/-- **Second criterion for infinite divisibility (Laplace-transform form)** for `μ((-∞, 0)) = 0`. -/
theorem isInfinitelyDivisible_iff_forall_laplaceTransform_pow {μ : Measure ℝ}
    (hμ0 : μ (Iio 0) = 0) :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ t : ℝ, 0 ≤ t → laplaceTransform μ t = (laplaceTransform ν t) ^ n := by
  rw [ProbabilityTheory.isInfinitelyDivisible_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall n hn ↦ ?_, fun hall n hn ↦ ?_⟩
  · obtain ⟨ν, hν, hpow⟩ := hall n hn
    have hν0 : ν (Iio 0) = 0 := convolutionRoot_Iio_zero_eq_zero hμ0 hn hpow
    exact ⟨ν, hν, hν0, fun t ht ↦ by rw [← hpow, laplaceTransform_convolutionPower hν0 n ht]⟩
  · obtain ⟨ν, hν, hν0, hlap⟩ := hall n hn
    exact ⟨ν, hν, ext_of_laplaceTransform_nonneg (convolutionPower_Iio_zero_eq_zero hν0 n) hμ0
      fun t ht ↦ by rw [laplaceTransform_convolutionPower hν0 n ht, hlap t ht]⟩

/-- **Third criterion for infinite divisibility (Laplace-transform `1 / n`-power form)**. -/
theorem isInfinitelyDivisible_iff_forall_laplaceTransform_rpow {μ : Measure ℝ}
    (hμ0 : μ (Iio 0) = 0) :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ t : ℝ, 0 ≤ t → laplaceTransform ν t = (laplaceTransform μ t) ^ (1 / (n : ℝ)) := by
  rw [isInfinitelyDivisible_iff_forall_laplaceTransform_pow hμ0]
  refine and_congr_right fun _ ↦ forall₂_congr fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine exists_congr fun ν ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (laplaceTransform_nonneg ν t),
      mul_one_div_cancel hn0, Real.rpow_one]
  · rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (laplaceTransform_nonneg μ t),
      one_div_mul_cancel hn0, Real.rpow_one]

private def realToEucOne : ℝ →+ EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private theorem continuous_realToEucOne : Continuous realToEucOne :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private theorem charFun_map_realToEucOne (ρ : Measure ℝ) (t : ℝ) :
    charFun (ρ.map realToEucOne) (realToEucOne t) = charFun ρ t := by
  rw [charFun_apply, charFun_apply_real,
    integral_map continuous_realToEucOne.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [realToEucOne, PiLp.inner_apply, mul_comm])

/-- **Third criterion for infinite divisibility (continuous-logarithm characteristic-function
form)**. -/
theorem isInfinitelyDivisible_iff_exists_continuous_log_charFun_div (μ : Measure ℝ) :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∃ L : ℝ → ℂ, Continuous L ∧ L 0 = 0 ∧ (∀ t : ℝ, Complex.exp (L t) = charFun μ t) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
          ∀ t : ℝ, charFun ν t = Complex.exp (L t / (n : ℂ)) := by
  constructor
  · intro hμ
    let := hμ.isProbabilityMeasure
    have hμE : ProbabilityTheory.IsInfinitelyDivisible (μ.map realToEucOne) :=
      hμ.map realToEucOne continuous_realToEucOne.measurable
    refine ⟨inferInstance, fun t ↦ hμE.logCharFun (realToEucOne t),
      hμE.continuous_logCharFun.comp continuous_realToEucOne, ?_, ?_, ?_⟩
    · dsimp only; rw [map_zero, hμE.logCharFun_zero]
    · intro t; rw [hμE.exp_logCharFun (realToEucOne t), charFun_map_realToEucOne]
    · intro n hn
      obtain ⟨ν, hν, hpow⟩ := hμ.exists_root hn
      let := hν
      have hpowE : (ν.map realToEucOne).convolutionPower n = μ.map realToEucOne := by
        rw [← Measure.map_convolutionPower ν realToEucOne continuous_realToEucOne.measurable n,
          hpow]
      exact ⟨ν, hν, fun t ↦ by
        rw [← charFun_map_realToEucOne ν t, hμE.charFun_root_eq_exp_div hn hpowE (realToEucOne t)]⟩
  · rintro ⟨hμ, L, _, _, hLexp, hroot⟩
    rw [isInfinitelyDivisible_iff_forall_charFun_pow]
    refine ⟨hμ, fun n hn ↦ ?_⟩
    obtain ⟨ν, hν, hνcf⟩ := hroot n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ⟨ν, hν, fun t ↦ by rw [hνcf t, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, hLexp t]⟩

/-! ### Classical infinitely divisible laws: Gaussian, shifted Poisson, and shifted Gamma -/

/-- Characteristic function of `gaussianReal m v` in standard exponential form. -/
theorem charFun_gaussianReal_eq (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    charFun (ProbabilityTheory.gaussianReal m v) t =
      Complex.exp (Complex.I * m * t - (v : ℂ) * (t : ℂ) ^ 2 / 2) := by
  rw [ProbabilityTheory.charFun_gaussianReal]; congr 1; ring

/-- Explicit `n`-th convolution root of `gaussianReal m v` (`n ≥ 1`). -/
theorem convolutionPower_gaussianReal_div (m : ℝ) (v : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (ProbabilityTheory.gaussianReal (m / n) (v / n)).convolutionPower n =
      ProbabilityTheory.gaussianReal m v := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  rw [Measure.charFun_convolutionPower, charFun_gaussianReal_eq, charFun_gaussianReal_eq,
    ← Complex.exp_nat_mul]
  congr 1; simp only [Complex.ofReal_div, Complex.ofReal_natCast, NNReal.coe_div,
    NNReal.coe_natCast]; field_simp [hnC]

/-- Characteristic function of the `n`-th convolution root `gaussianReal (m / n) (v / n)`. -/
theorem charFun_gaussianReal_div (m : ℝ) (v : ℝ≥0) (n : ℕ) (t : ℝ) :
    charFun (ProbabilityTheory.gaussianReal (m / n) (v / n)) t =
      Complex.exp (Complex.I * (m / n : ℝ) * t - ((v / n : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2) :=
  charFun_gaussianReal_eq (m / n) (v / n) t

/-- Every univariate Gaussian law `gaussianReal m v` is infinitely divisible. -/
theorem isInfinitelyDivisible_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.IsInfinitelyDivisible (ProbabilityTheory.gaussianReal m v) :=
  ProbabilityTheory.isInfinitelyDivisible_iff _ |>.mpr
    ⟨inferInstance, fun n hn ↦ ⟨ProbabilityTheory.gaussianReal (m / n) (v / n), inferInstance,
      convolutionPower_gaussianReal_div m v hn⟩⟩

/-- Translation `a + P(λ)` of a Poisson distribution of rate `lam` by `a : ℝ`. -/
def shiftedPoissonMeasure (a : ℝ) (lam : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure lam).map (fun k : ℕ ↦ a + (k : ℝ))

theorem shiftedPoissonMeasure_def (a : ℝ) (lam : ℝ≥0) :
    shiftedPoissonMeasure a lam =
      (ProbabilityTheory.poissonMeasure lam).map (fun k : ℕ ↦ a + (k : ℝ)) := by rfl

instance isProbabilityMeasure_shiftedPoissonMeasure (a : ℝ) (lam : ℝ≥0) :
    IsProbabilityMeasure (shiftedPoissonMeasure a lam) := by
  rw [shiftedPoissonMeasure_def]; infer_instance

/-- Characteristic function of `shiftedPoissonMeasure a lam`. -/
theorem charFun_shiftedPoissonMeasure (a : ℝ) (lam : ℝ≥0) (t : ℝ) :
    charFun (shiftedPoissonMeasure a lam) t =
      Complex.exp (Complex.I * a * t + (lam : ℂ) * (Complex.exp (Complex.I * t) - 1)) := by
  have hmap : shiftedPoissonMeasure a lam =
      ((ProbabilityTheory.poissonMeasure lam).map (Nat.cast : ℕ → ℝ)).map (a + ·) := by
    rw [shiftedPoissonMeasure_def, Measure.map_map (by fun_prop) Measurable.of_discrete]; rfl
  rw [hmap, charFun_map_const_add, ProbabilityTheory.charFun_map_cast_poissonMeasure,
    ← Complex.exp_add, mul_comm (t : ℂ) Complex.I]
  congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Explicit `n`-th convolution root of `shiftedPoissonMeasure a lam` (`n ≥ 1`). -/
theorem convolutionPower_shiftedPoissonMeasure_div (a : ℝ) (lam : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (shiftedPoissonMeasure (a / n) (lam / n)).convolutionPower n = shiftedPoissonMeasure a lam := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  rw [Measure.charFun_convolutionPower, charFun_shiftedPoissonMeasure,
    charFun_shiftedPoissonMeasure, ← Complex.exp_nat_mul]
  congr 1; simp only [Complex.ofReal_div, Complex.ofReal_natCast, NNReal.coe_div,
    NNReal.coe_natCast]; field_simp [hnC]

/-- Characteristic function of `shiftedPoissonMeasure (a / n) (lam / n)`. -/
theorem charFun_shiftedPoissonMeasure_div (a : ℝ) (lam : ℝ≥0) (n : ℕ) (t : ℝ) :
    charFun (shiftedPoissonMeasure (a / n) (lam / n)) t =
      Complex.exp (Complex.I * (a / n : ℝ) * t +
        ((lam / n : ℝ≥0) : ℂ) * (Complex.exp (Complex.I * t) - 1)) :=
  charFun_shiftedPoissonMeasure (a / n) (lam / n) t

/-- Every shifted Poisson law `shiftedPoissonMeasure a lam` is infinitely divisible. -/
theorem isInfinitelyDivisible_shiftedPoissonMeasure (a : ℝ) (lam : ℝ≥0) :
    ProbabilityTheory.IsInfinitelyDivisible (shiftedPoissonMeasure a lam) :=
  ProbabilityTheory.isInfinitelyDivisible_iff _ |>.mpr
    ⟨inferInstance, fun n hn ↦ ⟨shiftedPoissonMeasure (a / n) (lam / n), inferInstance,
      convolutionPower_shiftedPoissonMeasure_div a lam hn⟩⟩

/-- Translation `a₀ + γ(a, β)` of a Gamma distribution of shape `a` and rate `β` by `a₀ : ℝ`. -/
def shiftedGammaMeasure (a₀ a β : ℝ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure a β).map (fun x : ℝ ↦ a₀ + x)

theorem shiftedGammaMeasure_def (a₀ a β : ℝ) :
    shiftedGammaMeasure a₀ a β =
      (ProbabilityTheory.gammaMeasure a β).map (fun x : ℝ ↦ a₀ + x) := by rfl

/-- For `0 < a` and `0 < β`, `shiftedGammaMeasure a₀ a β` is a probability measure. -/
theorem isProbabilityMeasure_shiftedGammaMeasure (a₀ : ℝ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    IsProbabilityMeasure (shiftedGammaMeasure a₀ a β) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  rw [shiftedGammaMeasure_def]; infer_instance

/-- Characteristic function of `shiftedGammaMeasure a₀ a β` (`0 < a`, `0 < β`). -/
theorem charFun_shiftedGammaMeasure (a₀ : ℝ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (t : ℝ) :
    charFun (shiftedGammaMeasure a₀ a β) t =
      Complex.exp (Complex.I * a₀ * t) * (1 - Complex.I * t / β) ^ (-(a : ℂ)) := by
  rw [shiftedGammaMeasure_def, charFun_map_const_add,
    TauCeti.Probability.charFun_gammaMeasure ha hβ, mul_comm]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

private theorem shiftedGammaMeasure_conv_shiftedGammaMeasure (a₁ a₂ : ℝ) {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ : 0 < β) :
    shiftedGammaMeasure a₁ c₁ β ∗ shiftedGammaMeasure a₂ c₂ β =
      shiftedGammaMeasure (a₁ + a₂) (c₁ + c₂) β := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hc₁ hβ
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hc₂ hβ
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (add_pos hc₁ hc₂) hβ
  simp only [shiftedGammaMeasure_def, ← Measure.dirac_conv]
  rw [Measure.conv_assoc, ← Measure.conv_assoc (ProbabilityTheory.gammaMeasure c₁ β),
    Measure.conv_comm (ProbabilityTheory.gammaMeasure c₁ β) (Measure.dirac a₂),
    Measure.conv_assoc, TauCeti.Probability.gammaMeasure_conv_gammaMeasure hc₁ hc₂ hβ,
    ← Measure.conv_assoc, Measure.dirac_conv_dirac]

private theorem convolutionPower_shiftedGammaMeasure (b : ℝ) {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∀ k : ℕ, 1 ≤ k →
      (shiftedGammaMeasure b c β).convolutionPower k = shiftedGammaMeasure (k * b) (k * c) β
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    let := isProbabilityMeasure_shiftedGammaMeasure b hc hβ
    rw [Nat.cast_one, one_mul, one_mul, Measure.convolutionPower_one]
  | k + 2, _ => by
    have ih := convolutionPower_shiftedGammaMeasure b hc hβ (k + 1) (by omega)
    have hkc : 0 < ((k + 1 : ℕ) : ℝ) * c := mul_pos (Nat.cast_pos.mpr (by omega)) hc
    rw [Measure.convolutionPower_succ, ih,
      shiftedGammaMeasure_conv_shiftedGammaMeasure _ _ hkc hc hβ]
    congr 1 <;> (push_cast; ring)

/-- Explicit `n`-th convolution root of `shiftedGammaMeasure a₀ a β` (`0 < a`, `0 < β`, `n ≥ 1`). -/
theorem convolutionPower_shiftedGammaMeasure_div (a₀ : ℝ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    (shiftedGammaMeasure (a₀ / n) (a / n) β).convolutionPower n = shiftedGammaMeasure a₀ a β := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [convolutionPower_shiftedGammaMeasure (a₀ / n) (div_pos ha hnpos) hβ n hn,
    mul_div_cancel₀ _ hnpos.ne', mul_div_cancel₀ _ hnpos.ne']

/-- Characteristic function of `shiftedGammaMeasure (a₀ / n) (a / n) β`. -/
theorem charFun_shiftedGammaMeasure_div (a₀ : ℝ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    charFun (shiftedGammaMeasure (a₀ / n) (a / n) β) t =
      Complex.exp (Complex.I * (a₀ / n : ℝ) * t) *
        (1 - Complex.I * t / β) ^ (-((a / n : ℝ) : ℂ)) :=
  charFun_shiftedGammaMeasure (a₀ / n) (div_pos ha (Nat.cast_pos.mpr hn)) hβ t

/-- Every shifted Gamma law `shiftedGammaMeasure a₀ a β` (`0 < a`, `0 < β`) is infinitely
divisible. -/
theorem isInfinitelyDivisible_shiftedGammaMeasure (a₀ : ℝ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ProbabilityTheory.IsInfinitelyDivisible (shiftedGammaMeasure a₀ a β) :=
  ProbabilityTheory.isInfinitelyDivisible_iff _ |>.mpr
    ⟨isProbabilityMeasure_shiftedGammaMeasure a₀ ha hβ, fun n hn ↦
      ⟨shiftedGammaMeasure (a₀ / n) (a / n) β,
        isProbabilityMeasure_shiftedGammaMeasure _ (div_pos ha (Nat.cast_pos.mpr hn)) hβ,
        convolutionPower_shiftedGammaMeasure_div a₀ ha hβ hn⟩⟩

/-- Specialization of `isInfinitelyDivisible_shiftedGammaMeasure` to `a + γ(a, β)`. -/
theorem isInfinitelyDivisible_shiftedGammaMeasure_self {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ProbabilityTheory.IsInfinitelyDivisible (shiftedGammaMeasure a a β) :=
  isInfinitelyDivisible_shiftedGammaMeasure a ha hβ

end Papers.arxiv_2212_06268

end
