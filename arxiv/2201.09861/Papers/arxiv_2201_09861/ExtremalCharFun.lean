module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2201_09861.ExtremalMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Extremal Sum Variance and Characteristic-Function Asymptotics

This module establishes the integer-pushforward bridge and sum-variance formulas for products of
Juškevičius extremal distributions `T_i(α_i)` (`juskeviciusMeasure`), together with cosine-integral
characteristic-function representations, elementary quadratic/quartic cosine bounds, the Gaussian
rescaled characteristic-function limit `charFun μ (s / √n) ^ n → exp (-(Var(μ) * s^2 / 2))`, and
small-frequency sub-Gaussian envelopes for symmetric bounded laws. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_09861.juskeviciusMeasure_pi_sum_mem_eq_intMeasure`: pushforward bridge
  equating product sum probabilities under `juskeviciusMeasure` and `juskeviciusIntMeasure`.
* `Papers.arxiv_2201_09861.variance_sum_pi_juskeviciusMeasure`,
  `Papers.arxiv_2201_09861.variance_sum_pi_const_juskeviciusMeasure`: variance formulas for
  sums of independent Juškevičius extremal laws.
* `Papers.arxiv_2201_09861.charFun_juskeviciusIntMeasure_eq_integral_cos`,
  `Papers.arxiv_2201_09861.charFun_juskeviciusMeasure_eq_integral_cos`: real cosine-integral
  representations of the characteristic function of `T(α)`.
* `Papers.arxiv_2201_09861.one_sub_sq_div_two_le_cos`,
  `Papers.arxiv_2201_09861.cos_le_one_sub_sq_div_two_add`: quadratic lower and quartic upper
  bounds for `Real.cos`.
* `Papers.arxiv_2201_09861.tendsto_charFun_pow_div_sqrt`,
  `Papers.arxiv_2201_09861.exists_pos_norm_charFun_le_exp_neg_variance_div_four`,
  `Papers.arxiv_2201_09861.ae_abs_le_juskeviciusMeasure`: rescaled characteristic-function
  Gaussian limit, small-frequency sub-Gaussian envelope, and almost-sure boundedness of `T(α)`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 156–162, 321: sum variance and characteristic-function asymptotics underlying the Local
  Limit Theorem for `T_1(α) + ⋯ + T_n(α)`.
* Lines 331–338: total variance `Var(T_1(α_1) + ⋯ + T_n(α_n))` and cosine characteristic-function
  representation.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2201_09861

/-- Pushforward bridge equating the real-valued `Measure.pi` probability of `{x | ∑ i, x i ∈ B}`
under `juskeviciusMeasure` with the integer product probability under `juskeviciusIntMeasure`. -/
theorem juskeviciusMeasure_pi_sum_mem_eq_intMeasure {ι : Type*} [Fintype ι] (α : ι → ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real {x : ι → ℝ | (∑ i, x i) ∈ B} =
      (Measure.pi fun i ↦ juskeviciusIntMeasure (α i)).real
        {z : ι → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ B} := by
  have hpi :
      (Measure.pi fun i ↦ juskeviciusIntMeasure (α i)).map (fun (z : ι → ℤ) (i : ι) ↦ (z i : ℝ)) =
        Measure.pi fun i ↦ juskeviciusMeasure (α i) := by
    simpa [juskeviciusMeasure_def] using
      Measure.pi_map_pi (μ := fun i ↦ juskeviciusIntMeasure (α i))
        (f := fun _ : ι ↦ (Int.cast : ℤ → ℝ)) (fun _ ↦ (measurable_of_countable _).aemeasurable)
  have hm_cast : Measurable (fun (z : ι → ℤ) (i : ι) ↦ (z i : ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_of_countable _).comp (measurable_pi_apply i)
  have hm_sum : MeasurableSet {x : ι → ℝ | (∑ i, x i) ∈ B} :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i) hB
  rw [← hpi, map_measureReal_apply hm_cast hm_sum]
  congr 1
  ext z
  simp [Int.cast_sum]

/-- Variance of the coordinate sum under `Measure.pi (fun i ↦ juskeviciusMeasure (α i))` when
every parameter is positive. -/
theorem variance_sum_pi_juskeviciusMeasure {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    variance (fun z : ι → ℝ ↦ ∑ i, z i) (Measure.pi fun i ↦ juskeviciusMeasure (α i)) =
      ∑ i, variance id (juskeviciusMeasure (α i)) := by
  have hprob : ∀ i, IsProbabilityMeasure (juskeviciusMeasure (α i)) :=
    fun i ↦ isProbabilityMeasure_juskeviciusMeasure (hα i)
  have hfn : (fun z : ι → ℝ ↦ ∑ i, z i) = ∑ i : ι, fun z : ι → ℝ ↦ id (z i) := by
    ext z; simp
  rw [hfn]
  exact variance_sum_pi (μ := fun i ↦ juskeviciusMeasure (α i))
    (X := fun _ ↦ id) (fun i ↦ memLp_id_juskeviciusMeasure (α i) 2)

/-- Variance of the `n`-fold i.i.d. coordinate sum under `juskeviciusMeasure α` (`0 < α`). -/
theorem variance_sum_pi_const_juskeviciusMeasure (n : ℕ) {α : ℝ} (hα : 0 < α) :
    variance (fun z : Fin n → ℝ ↦ ∑ i, z i) (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α) =
      (n : ℝ) * variance id (juskeviciusMeasure α) := by
  rw [variance_sum_pi_juskeviciusMeasure (fun _ ↦ hα), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Cosine-integral representation of the characteristic function of a negation-symmetric finite
Borel measure on `ℝ`. -/
theorem charFun_eq_integral_cos_of_map_neg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ.map Neg.neg = μ) (t : ℝ) :
    charFun μ t = ((∫ x : ℝ, Real.cos (t * x) ∂μ : ℝ) : ℂ) := by
  have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun x : ℝ ↦ Real.sin (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hsin_zero : ∫ x : ℝ, Real.sin (t * x) ∂μ = 0 := by
    have hsym : ∫ x : ℝ, Real.sin (t * x) ∂μ = -∫ x : ℝ, Real.sin (t * x) ∂μ := by
      conv_lhs => rw [← hneg]
      rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
      have hcongr : (fun x : ℝ ↦ Real.sin (t * -x)) = fun x : ℝ ↦ -Real.sin (t * x) := by
        ext x; rw [mul_neg, Real.sin_neg]
      rw [hcongr, integral_neg]
    linarith
  rw [charFun_apply_real]
  have hexp :
      (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ ↦
          Complex.ofReal (Real.cos (t * x)) +
            Complex.ofReal (Real.sin (t * x)) * Complex.I := by
    ext x
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  refine (integral_add hcos_int.ofReal (hsin_int.ofReal.mul_const Complex.I)).trans ?_
  rw [integral_mul_const]
  refine (congrArg₂ (· + ·) (integral_ofReal (f := fun x : ℝ ↦ Real.cos (t * x)))
    (congrArg (· * Complex.I) (integral_ofReal (f := fun x : ℝ ↦ Real.sin (t * x))))).trans ?_
  rw [hsin_zero]
  push_cast
  rw [zero_mul, add_zero]
  rfl

/-- Cosine-integral representation of the characteristic function of `juskeviciusIntMeasure α`
pushed forward to `ℝ`. -/
theorem charFun_juskeviciusIntMeasure_eq_integral_cos (α t : ℝ) :
    charFun ((juskeviciusIntMeasure α).map (Int.cast : ℤ → ℝ)) t =
      ((∫ z : ℤ, Real.cos (t * (z : ℝ)) ∂juskeviciusIntMeasure α : ℝ) : ℂ) := by
  rw [← juskeviciusMeasure_def, charFun_eq_integral_cos_of_map_neg (map_neg_juskeviciusMeasure α),
    juskeviciusMeasure_def,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]

/-- Cosine-integral representation of the characteristic function of `juskeviciusMeasure α`. -/
theorem charFun_juskeviciusMeasure_eq_integral_cos (α t : ℝ) :
    charFun (juskeviciusMeasure α) t =
      ((∫ z : ℤ, Real.cos (t * (z : ℝ)) ∂juskeviciusIntMeasure α : ℝ) : ℂ) := by
  rw [juskeviciusMeasure_def, charFun_juskeviciusIntMeasure_eq_integral_cos]

private lemma nonneg_of_hasDerivAt_nonneg_Ici {g g' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x) (hg0 : g 0 = 0)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x := by
  have hdiff : Differentiable ℝ g := fun y ↦ (hderiv y).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun y hy ↦ by
        rw [(hderiv y).deriv]
        exact hnonneg y (interior_subset hy)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rwa [hg0] at hle

/-- Elementary quadratic lower bound `1 - u^2 / 2 ≤ cos u` for all `u : ℝ`. -/
theorem one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  have hsin : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := fun x hx ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Ici
      (fun y ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)) (by simp)
      (fun y _ ↦ sub_nonneg.mpr (Real.cos_le_one y)) hx
    simp only [Pi.sub_apply, id_eq] at h
    linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := fun x hx ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Ici
      (fun y ↦ (Real.hasDerivAt_cos y).sub
        ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)))
      (by norm_num)
      (fun y hy ↦ by have hs := hsin y hy; ring_nf; linarith) hx
    simp only [Pi.sub_apply] at h
    linarith
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (neg_nonneg.mpr hu)
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    rw [Real.cos_neg, h2] at h
    exact h

/-- Elementary quartic upper bound `cos u ≤ 1 - u^2 / 2 + u^4 / 24` for all `u : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have hsin_lb : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := fun x hx ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Ici
      (fun y ↦ (Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)))
      (by norm_num)
      (fun y _ ↦ by have hc := one_sub_sq_div_two_le_cos y; ring_nf; linarith) hx
    simp only [Pi.sub_apply, id_eq] at h
    linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Ici
      (fun y ↦ (((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub
        (Real.hasDerivAt_cos y))
      (by norm_num)
      (fun y hy ↦ by have hs := hsin_lb y hy; ring_nf; linarith) hx
    simp only [Pi.sub_apply, Pi.add_apply] at h
    linarith
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (neg_nonneg.mpr hu)
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    rw [Real.cos_neg, h2, h4] at h
    exact h

private lemma integral_cos_bounds_of_map_neg_bdd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) {B : ℝ} (hbdd : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
    0 ≤ B ∧
      1 - variance id μ * t ^ 2 / 2 ≤ ∫ x : ℝ, Real.cos (t * x) ∂μ ∧
      ∫ x : ℝ, Real.cos (t * x) ∂μ ≤
        1 - variance id μ * t ^ 2 / 2 + variance id μ * B ^ 2 * t ^ 4 / 24 := by
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hbdd.exists
    exact (abs_nonneg x).trans hx
  have hmemLp : MemLp id 2 μ :=
    MemLp.of_bound measurable_id.aestronglyMeasurable B
      (hbdd.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := hmemLp.integrable_sq
  have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hmean0 : ∫ x : ℝ, x ∂μ = 0 := by
    have hsym : ∫ x : ℝ, x ∂μ = -∫ x : ℝ, x ∂μ := by
      conv_lhs => rw [← hneg]
      rw [integral_map (f := fun x : ℝ ↦ x) measurable_neg.aemeasurable
        measurable_id.aestronglyMeasurable, integral_neg]
    linarith
  have hvar_eq : variance id μ = ∫ x : ℝ, x ^ 2 ∂μ :=
    variance_of_integral_eq_zero measurable_id.aemeasurable hmean0
  have hlb_int : Integrable (fun x : ℝ ↦ 1 - (t ^ 2 / 2) * x ^ 2) μ :=
    (integrable_const (1 : ℝ)).sub (hsq_int.const_mul _)
  have hub_int : Integrable (fun x : ℝ ↦ 1 + (-(t ^ 2 / 2) + B ^ 2 * t ^ 4 / 24) * x ^ 2) μ :=
    (integrable_const (1 : ℝ)).add (hsq_int.const_mul _)
  have hlb : 1 - variance id μ * t ^ 2 / 2 ≤ ∫ x : ℝ, Real.cos (t * x) ∂μ := by
    have hm := integral_mono hlb_int hcos_int fun x ↦ by
      have h := one_sub_sq_div_two_le_cos (t * x)
      linarith [show (t * x) ^ 2 / 2 = (t ^ 2 / 2) * x ^ 2 by ring]
    rw [integral_sub (integrable_const _) (hsq_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← hvar_eq] at hm
    linarith
  have hub : ∫ x : ℝ, Real.cos (t * x) ∂μ ≤
      1 - variance id μ * t ^ 2 / 2 + variance id μ * B ^ 2 * t ^ 4 / 24 := by
    have hm := integral_mono_ae hcos_int hub_int (hbdd.mono fun x hx ↦ by
      have hx2 : x ^ 2 ≤ B ^ 2 := by
        have hp := pow_le_pow_left₀ (abs_nonneg x) hx 2
        rwa [sq_abs] at hp
      have hx4 : x ^ 4 ≤ B ^ 2 * x ^ 2 := by
        calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
          _ ≤ B ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
      have hc := cos_le_one_sub_sq_div_two_add (t * x)
      have ht4 : (t * x) ^ 4 / 24 ≤ (B ^ 2 * t ^ 4 / 24) * x ^ 2 := by
        calc (t * x) ^ 4 / 24 = (t ^ 4 / 24) * x ^ 4 := by ring
          _ ≤ (t ^ 4 / 24) * (B ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_left hx4 (by positivity)
          _ = (B ^ 2 * t ^ 4 / 24) * x ^ 2 := by ring
      linarith [show (t * x) ^ 2 / 2 = (t ^ 2 / 2) * x ^ 2 by ring])
    rw [integral_add (integrable_const _) (hsq_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← hvar_eq] at hm
    linarith
  exact ⟨hB_nonneg, hlb, hub⟩

/-- Rescaled characteristic-function limit for symmetric bounded probability laws with positive
variance: `charFun μ (s / √n) ^ n → exp (-(Var(μ) * s^2 / 2))` as `n → ∞`. -/
theorem tendsto_charFun_pow_div_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) {B : ℝ} (hbdd : ∀ᵐ x ∂μ, |x| ≤ B)
    (hv : 0 < variance id μ) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun μ (s / Real.sqrt (n : ℝ)) ^ n)
      atTop (𝓝 (Complex.exp (-((variance id μ * s ^ 2 / 2 : ℝ) : ℂ)))) := by
  by_cases hs : s = 0
  · subst hs
    simp
  set v : ℝ := variance id μ
  let φ : ℝ → ℝ := fun t ↦ ∫ x : ℝ, Real.cos (t * x) ∂μ
  let y : ℕ → ℝ := fun n ↦ 1 - φ (s / Real.sqrt (n : ℝ))
  have hny : Tendsto (fun n : ℕ ↦ (n : ℝ) * y n) atTop (𝓝 (v * s ^ 2 / 2)) := by
    have hrem_zero : Tendsto (fun n : ℕ ↦ (v * B ^ 2 * s ^ 4 / 24) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * y n - v * s ^ 2 / 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hrem_zero
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨_, hlb, hub⟩ :=
        integral_cos_bounds_of_map_neg_bdd hneg hbdd (s / Real.sqrt (n : ℝ))
      have h2 : (s / Real.sqrt (n : ℝ)) ^ 2 = s ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      have h4 : (s / Real.sqrt (n : ℝ)) ^ 4 = s ^ 4 / (n : ℝ) ^ 2 := by
        calc (s / Real.sqrt (n : ℝ)) ^ 4 = ((s / Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
          _ = (s ^ 2 / (n : ℝ)) ^ 2 := by rw [h2]
          _ = s ^ 4 / (n : ℝ) ^ 2 := by ring
      dsimp only [y, φ] at hlb hub ⊢
      rw [h2] at hlb
      rw [h2, h4] at hub
      have hmul_lb := mul_le_mul_of_nonneg_left hlb hn_pos.le
      have hmul_ub := mul_le_mul_of_nonneg_left hub hn_pos.le
      have hident1 : (n : ℝ) * (v * (s ^ 2 / (n : ℝ)) / 2) = v * s ^ 2 / 2 := by
        field_simp [hn_pos.ne']
      have hident2 :
          (n : ℝ) * (v * B ^ 2 * (s ^ 4 / (n : ℝ) ^ 2) / 24) =
            (v * B ^ 2 * s ^ 4 / 24) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsum := hdiff_zero.add (tendsto_const_nhds (x := v * s ^ 2 / 2))
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ by ring
  have hy_zero : Tendsto y atTop (𝓝 0) := by
    have hdiv := hny.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hy_pos : ∀ᶠ n : ℕ in atTop, 0 < y n := by
    have hvs_pos : 0 < v * s ^ 2 / 2 := by positivity
    filter_upwards [Filter.eventually_ge_atTop 1, hny.eventually (lt_mem_nhds hvs_pos)] with
      n hn hpos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact pos_of_mul_pos_right hpos hn_pos.le
  have hneg_y_nhds : Tendsto (fun n : ℕ ↦ -y n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hy_zero.neg)
      (hy_pos.mono fun _ hn ↦ neg_ne_zero.mpr hn.ne')
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (1 - y n) / y n) atTop (𝓝 (-1)) := by
    have hder := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
    have hcomp : Tendsto (fun n : ℕ ↦ -((-y n)⁻¹ • (Real.log (1 + -y n) - Real.log 1)))
        atTop (𝓝 (-1)) := by
      simpa using (hder.comp hneg_y_nhds).neg
    refine hcomp.congr' (hy_pos.mono fun n _ ↦ ?_)
    simp only [smul_eq_mul, Real.log_one, sub_zero]
    rw [sub_eq_add_neg, div_eq_inv_mul, inv_neg]; ring
  have hreal_lim :
      Tendsto (fun n : ℕ ↦ φ (s / Real.sqrt (n : ℝ)) ^ n)
        atTop (𝓝 (Real.exp (-(v * s ^ 2 / 2)))) := by
    have hprod :
        Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - y n)) atTop (𝓝 (-(v * s ^ 2 / 2))) := by
      have hm := hny.mul hlog_ratio
      rw [mul_neg_one] at hm
      exact hm.congr' (hy_pos.mono fun n hn ↦ by field_simp [hn.ne'])
    have hexp_lim := (Real.continuous_exp.tendsto _).comp hprod
    refine hexp_lim.congr' ?_
    filter_upwards [hy_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hφ_eq : φ (s / Real.sqrt (n : ℝ)) = 1 - y n := by dsimp only [y]; ring
    rw [Function.comp_def, hφ_eq, ← Real.rpow_natCast, Real.rpow_def_of_pos (sub_pos.mpr hn),
      mul_comm]
  have hcomplex_lim := (Complex.continuous_ofReal.tendsto _).comp hreal_lim
  have htarget : ((Real.exp (-(v * s ^ 2 / 2)) : ℝ) : ℂ) =
      Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [htarget] at hcomplex_lim
  refine hcomplex_lim.congr fun n ↦ ?_
  rw [Function.comp_def, charFun_eq_integral_cos_of_map_neg hneg]
  dsimp only [φ]
  push_cast
  rfl

/-- Small-frequency Gaussian envelope for symmetric bounded probability laws: near `0`,
`‖charFun μ t‖ ≤ exp (-(Var(μ) / 4) * t^2)`. -/
theorem exists_pos_norm_charFun_le_exp_neg_variance_div_four {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hneg : μ.map Neg.neg = μ) {B : ℝ} (hbdd : ∀ᵐ x ∂μ, |x| ≤ B)
    (hv : 0 < variance id μ) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ →
      ‖charFun μ t‖ ≤ Real.exp (-(variance id μ / 4) * t ^ 2) := by
  set v : ℝ := variance id μ
  set M_B : ℝ := max B 1
  set M_v : ℝ := max v 1
  have hMB_pos : 0 < M_B := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hMv_pos : 0 < M_v := lt_of_lt_of_le zero_lt_one (le_max_right v 1)
  set δ : ℝ := min (1 / M_B) (1 / Real.sqrt M_v)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  obtain ⟨hB_nonneg, hlb, hub⟩ := integral_cos_bounds_of_map_neg_bdd hneg hbdd t
  have ht2_MB : B ^ 2 * t ^ 2 ≤ 1 := by
    have ht_le : |t| ≤ 1 / M_B := ht.trans (min_le_left _ _)
    have hB_le : B ≤ M_B := le_max_left B 1
    have hprod : B * |t| ≤ 1 := by
      calc B * |t| ≤ M_B * (1 / M_B) :=
            mul_le_mul hB_le ht_le (abs_nonneg t) hMB_pos.le
        _ = 1 := by field_simp [hMB_pos.ne']
    have hsq := pow_le_pow_left₀ (mul_nonneg hB_nonneg (abs_nonneg t)) hprod 2
    rwa [mul_pow, sq_abs, one_pow] at hsq
  have ht2_Mv : v * t ^ 2 ≤ 1 := by
    have ht_le : |t| ≤ 1 / Real.sqrt M_v := ht.trans (min_le_right _ _)
    have ht_sq : t ^ 2 ≤ 1 / M_v := by
      have hsq := pow_le_pow_left₀ (abs_nonneg t) ht_le 2
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hMv_pos.le] at hsq
    calc v * t ^ 2 ≤ M_v * (1 / M_v) :=
          mul_le_mul (le_max_left v 1) ht_sq (sq_nonneg t) hMv_pos.le
      _ = 1 := by field_simp [hMv_pos.ne']
  have hφ_nonneg : 0 ≤ ∫ x : ℝ, Real.cos (t * x) ∂μ := by linarith
  have hquartic_le : v * B ^ 2 * t ^ 4 / 24 ≤ (v / 4) * t ^ 2 := by
    have h1 : (v * t ^ 2) * (B ^ 2 * t ^ 2) ≤ (v * t ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left ht2_MB (by positivity)
    linarith [show (v * t ^ 2) * (B ^ 2 * t ^ 2) = v * B ^ 2 * t ^ 4 by ring]
  have hφ_le : ∫ x : ℝ, Real.cos (t * x) ∂μ ≤ 1 - (v / 4) * t ^ 2 := by linarith
  rw [charFun_eq_integral_cos_of_map_neg hneg t, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hφ_nonneg]
  have hexp := Real.add_one_le_exp (-(v / 4) * t ^ 2)
  linarith

/-- For every `α ∈ (0, 1]`, `juskeviciusMeasure α` has almost surely bounded support. -/
theorem ae_abs_le_juskeviciusMeasure {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    ∃ B : ℝ, ∀ᵐ x ∂juskeviciusMeasure α, |x| ≤ B := by
  obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc hα
  refine ⟨((k + 1 : ℕ) : ℝ), ?_⟩
  rw [juskeviciusMeasure_def, ae_map_iff (measurable_of_countable _).aemeasurable
    (isClosed_le continuous_abs continuous_const).measurableSet]
  obtain ⟨_, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hmem
  have hsub : ∀ j ≤ k + 1,
      {z : ℤ | ¬ |(z : ℝ)| ≤ ((k + 1 : ℕ) : ℝ)} ⊆ (arithProgSupport j : Set ℤ)ᶜ := by
    intro j hj z hz hzj
    apply hz
    have hb := abs_le_pred_of_mem_arithProgSupport (Finset.mem_coe.mp hzj)
    rw [← Int.cast_abs]
    exact_mod_cast hb.trans (by omega)
  rw [ae_iff, heq, add_apply, smul_apply, smul_apply,
    measure_mono_null (hsub (k + 1) le_rfl) (arithProgIntMeasure_compl_support (k + 1)),
    measure_mono_null (hsub k (by omega)) (arithProgIntMeasure_compl_support k),
    smul_zero, smul_zero, add_zero]

end Papers.arxiv_2201_09861
