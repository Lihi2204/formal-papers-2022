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

public import Papers.arxiv_2201_09861.SkellamBounds

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Symmetric Trinomial Laws and Kanter's Inequality

This module formalizes the symmetric trinomial distribution `symTrinomialMeasure`, the Mattner–Roos
trinomial-to-Skellam comparison (`symTrinomial_sum_zero_one_le_skellam`), and Kanter's general
inequality (`kanter_abs_sum_sub_lt_one_le_skellam`) for independent symmetric real random
variables.

## Main declarations

* `Papers.arxiv_2201_09861.symTrinomialMeasure`,
  `Papers.arxiv_2201_09861.symTrinomialMeasure_def`,
  `Papers.arxiv_2201_09861.isProbabilityMeasure_symTrinomialMeasure_iff`,
  `Papers.arxiv_2201_09861.isProbabilityMeasure_symTrinomialMeasure`,
  `Papers.arxiv_2201_09861.map_neg_symTrinomialMeasure`,
  `Papers.arxiv_2201_09861.charFun_map_intCast_symTrinomialMeasure`.
* `Papers.arxiv_2201_09861.symTrinomial_sum_zero_one_eq_setIntegral_Icc`,
  `Papers.arxiv_2201_09861.symTrinomial_sum_zero_one_le_skellam`,
  `Papers.arxiv_2201_09861.kanter_abs_sum_sub_lt_one_le_symTrinomial`,
  `Papers.arxiv_2201_09861.kanter_abs_sum_sub_lt_one_le_skellam`.
* `Papers.arxiv_2201_09861.exists_symTrinomialMeasure_probability_and_not`,
  `Papers.arxiv_2201_09861.symTrinomial_fin2_one_half_witness`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
Corollary  (lines 166–170) and Section 6 (lines 323–330).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09861

/-! ### 3. Symmetric Trinomial Distribution and Mattner–Roos Skellam Bound -/

/-- The symmetric trinomial measure on `ℤ` with tail parameter `p : ℝ`, placing mass
`ENNReal.ofReal p` at `-1` and `1` and mass `ENNReal.ofReal (1 - 2 * p)` at `0`. -/
noncomputable def symTrinomialMeasure (p : ℝ) : Measure ℤ :=
  ENNReal.ofReal p • Measure.dirac (-1 : ℤ) +
    ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℤ) +
    ENNReal.ofReal p • Measure.dirac (1 : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2201_09861.symTrinomialMeasure`. -/
theorem symTrinomialMeasure_def (p : ℝ) :
    symTrinomialMeasure p =
      ENNReal.ofReal p • Measure.dirac (-1 : ℤ) +
        ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℤ) +
        ENNReal.ofReal p • Measure.dirac (1 : ℤ) := by rfl

/-- Evaluation of `symTrinomialMeasure p` on an arbitrary subset `S : Set ℤ`. -/
theorem symTrinomialMeasure_apply (p : ℝ) (S : Set ℤ) :
    symTrinomialMeasure p S =
      S.indicator (fun _ ↦ ENNReal.ofReal p) (-1 : ℤ) +
        S.indicator (fun _ ↦ ENNReal.ofReal (1 - 2 * p)) (0 : ℤ) +
        S.indicator (fun _ ↦ ENNReal.ofReal p) (1 : ℤ) := by
  classical
  simp [symTrinomialMeasure_def, Measure.dirac_apply' _ S.to_countable.measurableSet,
    Set.indicator_apply]

/-- Mass of `symTrinomialMeasure p` at `{-1}`. -/
@[simp, grind =]
theorem symTrinomialMeasure_singleton_neg_one (p : ℝ) :
    symTrinomialMeasure p {-1} = ENNReal.ofReal p := by simp [symTrinomialMeasure_apply]

/-- Mass of `symTrinomialMeasure p` at `{0}`. -/
@[simp, grind =]
theorem symTrinomialMeasure_singleton_zero (p : ℝ) :
    symTrinomialMeasure p {0} = ENNReal.ofReal (1 - 2 * p) := by simp [symTrinomialMeasure_apply]

/-- Mass of `symTrinomialMeasure p` at `{1}`. -/
@[simp, grind =]
theorem symTrinomialMeasure_singleton_one (p : ℝ) :
    symTrinomialMeasure p {1} = ENNReal.ofReal p := by simp [symTrinomialMeasure_apply]

/-- Singleton mass of `symTrinomialMeasure p` vanishes outside `{-1, 0, 1}`. -/
theorem symTrinomialMeasure_singleton_of_ne (p : ℝ) {k : ℤ}
    (hneg : k ≠ -1) (hzero : k ≠ 0) (hone : k ≠ 1) :
    symTrinomialMeasure p {k} = 0 := by
  rw [symTrinomialMeasure_apply, Set.indicator_of_notMem (by simp [hneg.symm]),
    Set.indicator_of_notMem (by simp [hzero.symm]),
    Set.indicator_of_notMem (by simp [hone.symm])]; simp

/-- `symTrinomialMeasure p` is invariant under negation for every `p : ℝ`. -/
@[simp, grind =]
theorem map_neg_symTrinomialMeasure (p : ℝ) :
    (symTrinomialMeasure p).map Neg.neg = symTrinomialMeasure p := by
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS, symTrinomialMeasure_apply,
    symTrinomialMeasure_apply]
  classical
  simp only [Set.indicator_apply, Set.mem_preimage, neg_neg, neg_zero]
  ac_rfl

/-- `symTrinomialMeasure p` is a probability measure if and only if `p ∈ Set.Icc 0 (1 / 2)`. -/
@[simp, grind =]
theorem isProbabilityMeasure_symTrinomialMeasure_iff {p : ℝ} :
    IsProbabilityMeasure (symTrinomialMeasure p) ↔ p ∈ Set.Icc 0 (1 / 2) := by
  constructor
  · intro h
    have huniv := h.measure_univ
    rw [symTrinomialMeasure_apply] at huniv; simp only [Set.indicator_univ] at huniv
    refine ⟨?_, ?_⟩
    · by_contra hp0; push Not at hp0
      rw [ENNReal.ofReal_of_nonpos hp0.le, zero_add, add_zero] at huniv
      exact ((ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        (by linarith : (1 : ℝ) < 1 - 2 * p))).ne' huniv
    · by_contra hp1; push Not at hp1
      rw [ENNReal.ofReal_of_nonpos (by linarith : 1 - 2 * p ≤ 0), add_zero,
        ← ENNReal.ofReal_add (by linarith) (by linarith)] at huniv
      exact ((ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        (by linarith : (1 : ℝ) < p + p))).ne' huniv
  · intro hp; refine ⟨?_⟩
    rw [symTrinomialMeasure_apply]; simp only [Set.indicator_univ]
    rw [← ENNReal.ofReal_add hp.1 (by linarith [hp.2]),
      ← ENNReal.ofReal_add (by linarith [hp.1, hp.2]) hp.1]
    ring_nf; exact ENNReal.ofReal_one

/-- `symTrinomialMeasure p` is a probability measure whenever `p ∈ Set.Icc 0 (1 / 2)`. -/
theorem isProbabilityMeasure_symTrinomialMeasure {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) :
    IsProbabilityMeasure (symTrinomialMeasure p) :=
  isProbabilityMeasure_symTrinomialMeasure_iff.mpr hp

/-- Characteristic function of the real-cast symmetric trinomial law:
`charFun ((symTrinomialMeasure p).map Int.cast) t = 1 - 2 * p * (1 - cos t)`
for `p ∈ Set.Icc 0 (1 / 2)`. -/
@[grind =]
theorem charFun_map_intCast_symTrinomialMeasure {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) (t : ℝ) :
    charFun ((symTrinomialMeasure p).map (Int.cast : ℤ → ℝ)) t =
      ((1 - 2 * p * (1 - Real.cos t) : ℝ) : ℂ) := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  let f : ℤ → ℂ := fun k ↦ Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I)
  have hf_sm : StronglyMeasurable f := StronglyMeasurable.of_discrete
  have hint_d : ∀ k : ℤ, ∀ c : ℝ≥0∞, c ≠ ⊤ → Integrable f (c • Measure.dirac k) :=
    fun k c hc ↦ (integrable_dirac (a := k) (by simp [f])).smul_measure hc
  have hd1 := hint_d (-1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hd0 := hint_d 0 (ENNReal.ofReal (1 - 2 * p)) ENNReal.ofReal_ne_top
  have hd2 := hint_d 1 (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  change ∫ k, f k ∂symTrinomialMeasure p = _
  rw [symTrinomialMeasure_def, integral_add_measure (hd1.add_measure hd0) hd2,
    integral_add_measure hd1 hd0, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac' _ _ hf_sm, integral_dirac' _ _ hf_sm,
    integral_dirac' _ _ hf_sm, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (by linarith [hp.2])]
  dsimp only [f]
  rw [show (t : ℂ) * (((-1 : ℤ) : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show (t : ℂ) * (((1 : ℤ) : ℝ) : ℂ) * Complex.I = (t : ℂ) * Complex.I by push_cast; ring,
    show (t : ℂ) * (((0 : ℤ) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.real_smul]; push_cast; simp only [Complex.cos_neg, Complex.sin_neg]; ring


/-- Compact Fourier representation of the `{0, 1}` concentration probability for a sum of
independent symmetric trinomial random variables. -/
theorem symTrinomial_sum_zero_one_eq_setIntegral_Icc {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 (1 / 2)) :
    (Measure.pi fun i ↦ symTrinomialMeasure (p i)).real
        {z : ι → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} =
      (1 / Real.pi) * ∫ t in Set.Icc (0 : ℝ) Real.pi,
        (1 + Real.cos t) * ∏ i, (1 - 2 * p i * (1 - Real.cos t)) := by
  let μ : ι → Measure ℤ := fun i ↦ symTrinomialMeasure (p i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ isProbabilityMeasure_symTrinomialMeasure (hp i)
  let P : Measure (ι → ℤ) := Measure.pi μ
  have hS_meas : Measurable (fun z : ι → ℤ ↦ ∑ i, z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  refine measureReal_mem_zero_one_eq_setIntegral_Icc_of_charFun_real P hS_meas
    (by fun_prop) (fun t ↦ by simp [Real.cos_neg]) fun t ↦ ?_
  rw [show (fun z : ι → ℤ ↦ ((∑ i, z i : ℤ) : ℝ)) = fun z : ι → ℤ ↦ ∑ i, (z i : ℝ) from
    funext fun z ↦ Int.cast_sum Finset.univ z]
  have hindep : iIndepFun (fun (i : ι) (z : ι → ℤ) ↦ (z i : ℝ)) P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ (Int.cast : ℤ → ℝ))
      (fun _ ↦ measurable_of_countable _)
  have hmeas_cast : ∀ i : ι, AEMeasurable (fun z : ι → ℤ ↦ (z i : ℝ)) P :=
    fun i ↦ ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_pi_apply i)).aemeasurable
  rw [congrFun (hindep.charFun_map_fun_sum_eq_prod hmeas_cast) t, Finset.prod_apply,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmp : P.map (fun z : ι → ℤ ↦ z i) = symTrinomialMeasure (p i) :=
    (measurePreserving_eval μ i).map_eq
  have hmap_comp : P.map (fun z : ι → ℤ ↦ (z i : ℝ)) =
      (symTrinomialMeasure (p i)).map (Int.cast : ℤ → ℝ) := by
    rw [← hmp, Measure.map_map (measurable_of_countable _)
      (by fun_prop : Measurable fun z : ι → ℤ ↦ z i)]; rfl
  rw [hmap_comp, charFun_map_intCast_symTrinomialMeasure (hp i) t]

/-- **Mattner–Roos symmetric trinomial-to-Skellam inequality**: for any finite family of
parameters `p : ι → ℝ` with `p i ∈ [0, 1 / 2]`, the `{0, 1}` probability of `∑ i, z i` under
`Measure.pi (fun i ↦ symTrinomialMeasure (p i))` is at most `(skellamMeasure r r).real {0, 1}`
for `r = ∑ i, p i`. -/
theorem symTrinomial_sum_zero_one_le_skellam {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 (1 / 2)) :
    (Measure.pi fun i ↦ symTrinomialMeasure (p i)).real
        {z : ι → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} ≤
      (TauCeti.Probability.skellamMeasure
        ⟨∑ i, p i, Finset.sum_nonneg fun i _ ↦ (hp i).1⟩
        ⟨∑ i, p i, Finset.sum_nonneg fun i _ ↦ (hp i).1⟩).real ({0, 1} : Set ℤ) := by
  classical
  let r : ℝ≥0 := ⟨∑ i, p i, Finset.sum_nonneg fun i _ ↦ (hp i).1⟩
  have hr_coe : (r : ℝ) = ∑ i, p i := rfl
  change (Measure.pi fun i ↦ symTrinomialMeasure (p i)).real
      {z : ι → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} ≤
    (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ)
  rw [symTrinomial_sum_zero_one_eq_setIntegral_Icc hp,
    skellamMeasure_real_zero_one_eq_setIntegral_Icc]
  let q : ι → ℝ := fun i ↦ 2 * p i
  let R : ℝ := ∑ i, q i
  have hR_eq : R = 2 * (r : ℝ) := by rw [hr_coe]; dsimp only [R, q]; rw [← Finset.mul_sum]
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ mul_nonneg zero_le_two (hp i).1
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ by linarith [(hp i).2]
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hq0 i
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · have hq_zero : ∀ i, q i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq0 j).mp hR0.symm i (Finset.mem_univ i)
    have hp_zero : ∀ i, p i = 0 := fun i ↦ by linarith [hq_zero i]
    have hr_zero : (r : ℝ) = 0 := by linarith [hR_eq, hR0]
    exact le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by simp [hp_zero, hr_zero])
  · let S_pos : Finset ι := Finset.univ.filter fun i ↦ 0 < q i
    have hR_Spos : ∑ i ∈ S_pos, q i = R := by
      dsimp only [R]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < q i), q i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hq0 i)
      dsimp only [S_pos]; linarith
    let w : ι → ℝ := fun i ↦ q i / R
    have hw_nonneg : ∀ i ∈ S_pos, 0 ≤ w i := fun i _ ↦ div_nonneg (hq0 i) hR_pos.le
    have hw_sum : ∑ i ∈ S_pos, w i = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, hR_Spos, div_self hR_pos.ne']
    have hpoint_amgm : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
        (1 + Real.cos t) * ∏ i, (1 - 2 * p i * (1 - Real.cos t)) ≤
          ∑ i ∈ S_pos, w i * ((1 + Real.cos t) * |1 - q i * (1 - Real.cos t)| ^ (R / q i)) := by
      intro t _
      have hprod_Spos :
          ∏ i, (1 - 2 * p i * (1 - Real.cos t)) = ∏ i ∈ S_pos, (1 - q i * (1 - Real.cos t)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ 0 < q i)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < q i),
            (1 - 2 * p i * (1 - Real.cos t)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hqi0 : q i = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hq0 i)
            have hpi0 : p i = 0 := by linarith [show q i = 2 * p i from rfl]
            simp [hpi0]
        rw [h1, mul_one]
      let z : ι → ℝ := fun i ↦ |1 - q i * (1 - Real.cos t)| ^ (R / q i)
      have hamgm := Real.geom_mean_le_arith_mean_weighted S_pos w z hw_nonneg hw_sum
        (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hz_pow : ∏ i ∈ S_pos, z i ^ w i = ∏ i ∈ S_pos, |1 - q i * (1 - Real.cos t)| :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hqi_pos : 0 < q i := (Finset.mem_filter.mp hi).2
          dsimp only [z, w]
          rw [← Real.rpow_mul (abs_nonneg _), div_mul_div_cancel₀ hqi_pos.ne',
            div_self hR_pos.ne', Real.rpow_one]
      rw [hz_pow] at hamgm
      calc (1 + Real.cos t) * ∏ i, (1 - 2 * p i * (1 - Real.cos t))
        _ = (1 + Real.cos t) * ∏ i ∈ S_pos, (1 - q i * (1 - Real.cos t)) := by rw [hprod_Spos]
        _ ≤ (1 + Real.cos t) * ∑ i ∈ S_pos, w i * z i :=
          mul_le_mul_of_nonneg_left
            (((le_abs_self _).trans_eq (Finset.abs_prod _ _)).trans hamgm)
            (by linarith [Real.neg_one_le_cos t])
        _ = ∑ i ∈ S_pos, w i * ((1 + Real.cos t) * z i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_lhs : IntegrableOn
        (fun t : ℝ ↦ (1 + Real.cos t) * ∏ i, (1 - 2 * p i * (1 - Real.cos t)))
        (Set.Icc (0 : ℝ) Real.pi) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    have hint_term : ∀ i ∈ S_pos, IntegrableOn
        (fun t : ℝ ↦ w i * ((1 + Real.cos t) * |1 - q i * (1 - Real.cos t)| ^ (R / q i)))
        (Set.Icc (0 : ℝ) Real.pi) := fun i hi ↦ by
      have hqi_pos : 0 < q i := (Finset.mem_filter.mp hi).2
      exact (continuous_const.mul ((by fun_prop : Continuous fun t ↦ 1 + Real.cos t).mul
        (Continuous.rpow_const (by fun_prop) fun _ ↦
          Or.inr (div_pos hR_pos hqi_pos).le))).continuousOn.integrableOn_compact isCompact_Icc
    calc (∫ t in Set.Icc (0 : ℝ) Real.pi,
          (1 + Real.cos t) * ∏ i, (1 - 2 * p i * (1 - Real.cos t)))
      _ ≤ ∫ t in Set.Icc (0 : ℝ) Real.pi,
          ∑ i ∈ S_pos, w i * ((1 + Real.cos t) * |1 - q i * (1 - Real.cos t)| ^ (R / q i)) :=
        setIntegral_mono_on hint_lhs (integrable_finsetSum S_pos hint_term)
          measurableSet_Icc hpoint_amgm
      _ = ∑ i ∈ S_pos, w i * ∫ t in Set.Icc (0 : ℝ) Real.pi,
            (1 + Real.cos t) * |1 - q i * (1 - Real.cos t)| ^ (R / q i) := by
        rw [integral_finsetSum S_pos hint_term]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      _ ≤ ∑ i ∈ S_pos, w i *
          ∫ t in Set.Icc (0 : ℝ) Real.pi, (1 + Real.cos t) * Real.exp (-R * (1 - Real.cos t)) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (setIntegral_Icc_one_add_cos_mul_abs_rpow_le
            (Finset.mem_filter.mp hi).2 (hq1 i) hR_pos) (hw_nonneg i hi)
      _ = ∫ t in Set.Icc (0 : ℝ) Real.pi,
          (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)) := by
        rw [← Finset.sum_mul, hw_sum, one_mul, hR_eq]; congr 1; ext t; congr 2; ring


/-! ### 4. Kanter's General Inequality for Independent Symmetric Real Random Variables -/

private noncomputable def centralBinomProb (k : ℕ) : ℝ := (k.choose (k / 2) : ℝ) / (2 : ℝ) ^ k

private lemma choose_succ_div_two_eq (k : ℕ) :
    k.choose ((k + 1) / 2) = k.choose (k / 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · congr 1; omega
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private lemma ncard_boolCube_abs_signed_sum_sub_lt_one_le {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (x : ℝ) :
    ({ε : ι → Bool | |∑ i, (if ε i then y i else -y i) - x| < 1}.ncard : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι * centralBinomProb ({i : ι | 1 ≤ |y i|}.ncard) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ 1 ≤ |y i|
  have hScard : S.card = {i : ι | 1 ≤ |y i|}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  let T : Finset (ι → Bool) :=
    Finset.univ.filter fun ε ↦ |∑ i, (if ε i then y i else -y i) - x| < 1
  have hTcard : {ε : ι → Bool | |∑ i, (if ε i then y i else -y i) - x| < 1}.ncard = T.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ε; simp [T]
  rw [hTcard, ← hScard]
  let outside : (ι → Bool) → ({j : ι // j ∉ S} → Bool) := fun ε j ↦ ε j.1
  let toSubset : (ι → Bool) → Finset S :=
    fun ε ↦ Finset.univ.filter fun i : S ↦ if 0 ≤ y i.1 then ε i.1 else !ε i.1
  have hfiber : ∀ η : {j : ι // j ∉ S} → Bool,
      (T.filter fun ε ↦ outside ε = η).card ≤ S.card.choose (S.card / 2) := by
    intro η
    let Tη := T.filter fun ε ↦ outside ε = η
    have hinj : Set.InjOn toSubset (Tη : Set (ι → Bool)) := by
      intro ε₁ hε₁ ε₂ hε₂ hEq; ext i
      by_cases hi : i ∈ S
      · have himem := Finset.ext_iff.mp hEq ⟨i, hi⟩
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at himem
        split_ifs at himem with hpos
        · cases h₁ : ε₁ i <;> cases h₂ : ε₂ i <;> simp_all
        · exact Bool.not_inj (by simpa using himem)
      · exact congrFun (((Finset.mem_filter.mp hε₁).2).trans
          ((Finset.mem_filter.mp hε₂).2).symm) ⟨i, hi⟩
    have hanti :
        IsAntichain (· ⊆ ·) ((Tη.image toSubset : Finset (Finset S)) : Set (Finset S)) := by
      intro A hA B hB hne hAB
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, T, Tη] at hA hB
      obtain ⟨ε₁, ⟨⟨_, hε₁_abs⟩, hε₁_out⟩, rfl⟩ := hA
      obtain ⟨ε₂, ⟨⟨_, hε₂_abs⟩, hε₂_out⟩, rfl⟩ := hB
      have hdiff_eq : (∑ i, if ε₂ i then y i else -y i) - (∑ i, if ε₁ i then y i else -y i) =
          ∑ i ∈ toSubset ε₂ \ toSubset ε₁, 2 * |y i.1| := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have hout_zero : ∑ i ∈ Finset.univ.filter (· ∉ S),
            ((if ε₂ i then y i else -y i) - (if ε₁ i then y i else -y i)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hi' : i ∉ S := (Finset.mem_filter.mp hi).2
            have heq_i : ε₁ i = ε₂ i := congrFun (hε₁_out.trans hε₂_out.symm) ⟨i, hi'⟩
            rw [heq_i, sub_self]
        rw [hout_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.sum_coe_sort S]
        have hterm : ∀ i : S,
            (if ε₂ i.1 then y i.1 else -y i.1) - (if ε₁ i.1 then y i.1 else -y i.1) =
              if i ∈ toSubset ε₂ \ toSubset ε₁ then 2 * |y i.1| else 0 := fun i ↦ by
          by_cases hpos : 0 ≤ y i.1
          · have hi1 : i ∈ toSubset ε₁ ↔ ε₁ i.1 = true := by simp [toSubset, hpos]
            have hi2 : i ∈ toSubset ε₂ ↔ ε₂ i.1 = true := by simp [toSubset, hpos]
            cases h1 : ε₁ i.1 <;> cases h2 : ε₂ i.1
            · simp [hi1, hi2, h1, h2]
            · simp [hi1, hi2, h1, h2, abs_of_nonneg hpos]; ring
            · exact absurd (hAB (hi1.mpr h1)) (by simp [hi2, h2])
            · simp [hi1, hi2, h1, h2]
          · have hi1 : i ∈ toSubset ε₁ ↔ ε₁ i.1 = false := by simp [toSubset, hpos]
            have hi2 : i ∈ toSubset ε₂ ↔ ε₂ i.1 = false := by simp [toSubset, hpos]
            cases h1 : ε₁ i.1 <;> cases h2 : ε₂ i.1
            · simp [hi1, hi2, h1, h2]
            · exact absurd (hAB (hi1.mpr h1)) (by simp [hi2, h2])
            · simp [hi1, hi2, h1, h2, abs_of_neg (not_le.mp hpos)]; ring
            · simp [hi1, hi2, h1, h2]
        simp_rw [hterm, ← Finset.sum_filter]; congr 1; ext i; simp
      obtain ⟨i₀, hi₀₂, hi₀₁⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hAB hne)
      have hge2 : 2 ≤ ∑ i ∈ toSubset ε₂ \ toSubset ε₁, 2 * |y i.1| :=
        (show (2 : ℝ) ≤ 2 * |y i₀.1| by linarith [(Finset.mem_filter.mp i₀.2).2]).trans
          (Finset.single_le_sum (f := fun i : S ↦ 2 * |y i.1|) (fun i _ ↦ by positivity)
            (Finset.mem_sdiff.mpr ⟨hi₀₂, hi₀₁⟩))
      linarith [hdiff_eq, abs_lt.mp hε₁_abs, abs_lt.mp hε₂_abs]
    rw [← Finset.card_image_of_injOn hinj]; simpa [Fintype.card_coe] using hanti.sperner
  have hcount : T.card ≤ 2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
    rw [Finset.card_eq_sum_card_fiberwise fun ε _ ↦ Finset.mem_univ (outside ε)]
    refine (Finset.sum_le_sum fun η _ ↦ hfiber η).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul,
      Fintype.card_subtype_compl, Fintype.card_coe]
  refine (show (T.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι - S.card) * (S.card.choose (S.card / 2) : ℝ)
    by exact_mod_cast hcount).trans_eq ?_
  dsimp only [centralBinomProb]
  rw [show (2 : ℝ) ^ Fintype.card ι =
    (2 : ℝ) ^ (Fintype.card ι - S.card) * (2 : ℝ) ^ S.card by
      rw [← pow_add, Nat.sub_add_cancel S.card_le_univ]]; field_simp

private lemma ncard_boolCube_signed_trinomial_sum_mem_zero_one_eq {ι : Type*} [Fintype ι]
    {z : ι → ℤ} (hz : ∀ i, z i ∈ ({-1, 0, 1} : Set ℤ)) :
    ({ε : ι → Bool | (∑ i, if ε i then z i else -z i) ∈ ({0, 1} : Set ℤ)}.ncard : ℝ) =
      (2 : ℝ) ^ Fintype.card ι * centralBinomProb ({i : ι | z i ≠ 0}.ncard) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ z i ≠ 0
  have hScard : S.card = {i : ι | z i ≠ 0}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  let T : Finset (ι → Bool) :=
    Finset.univ.filter fun ε ↦ (∑ i, if ε i then z i else -z i) ∈ ({0, 1} : Set ℤ)
  have hTcard :
      {ε : ι → Bool | (∑ i, if ε i then z i else -z i) ∈ ({0, 1} : Set ℤ)}.ncard = T.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ε; simp [T]
  rw [hTcard, ← hScard]
  have hzS : ∀ i : S, z i.1 = 1 ∨ z i.1 = -1 := fun i ↦ by
    have hmem := hz i.1; have hne := (Finset.mem_filter.mp i.2).2
    simp only [mem_insert_iff, mem_singleton_iff] at hmem; omega
  let toPair : (ι → Bool) → Finset S × ({j : ι // j ∉ S} → Bool) :=
    fun ε ↦ (Finset.univ.filter fun i : S ↦ (if ε i.1 then z i.1 else -z i.1) = 1, fun j ↦ ε j.1)
  let ofPair : Finset S × ({j : ι // j ∉ S} → Bool) → (ι → Bool) := fun p i ↦
    if hi : i ∈ S then (if z i = 1 then decide (⟨i, hi⟩ ∈ p.1) else !decide (⟨i, hi⟩ ∈ p.1))
    else p.2 ⟨i, hi⟩
  have hleft : Function.LeftInverse ofPair toPair := fun ε ↦ by
    ext i; by_cases hi : i ∈ S
    · simp only [ofPair, toPair, hi, ↓reduceDIte]
      rcases hzS ⟨i, hi⟩ with hz1 | hzm1
      · cases hε : ε i <;> simp [hz1, hε]
      · cases hε : ε i <;> simp [hzm1, hε]
    · simp [ofPair, toPair, hi]
  have hright : Function.RightInverse ofPair toPair := fun ⟨A, η⟩ ↦ by
    ext i
    · simp only [toPair, ofPair, Finset.mem_filter, Finset.mem_univ, true_and, i.2, ↓reduceDIte]
      rcases hzS i with hz1 | hzm1
      · by_cases hA : i ∈ A <;> simp [hz1, hA]
      · by_cases hA : i ∈ A <;> simp [hzm1, hA]
    · simp [toPair, ofPair, i.2]
  let equivCube : (ι → Bool) ≃ Finset S × ({j : ι // j ∉ S} → Bool) :=
    ⟨toPair, ofPair, hleft, hright⟩
  have hsum_eq : ∀ ε : ι → Bool,
      (∑ i, if ε i then z i else -z i) = 2 * ((toPair ε).1.card : ℤ) - (S.card : ℤ) := fun ε ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hout : ∑ i ∈ Finset.univ.filter (· ∉ S), (if ε i then z i else -z i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have h0 : z i = 0 := by simpa [S] using (Finset.mem_filter.mp hi).2
        rw [h0]; cases ε i <;> rfl
    rw [hout, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort S]
    have hterm : ∀ i : S, (if ε i.1 then z i.1 else -z i.1) =
        (if i ∈ (toPair ε).1 then (2 : ℤ) else 0) - 1 := fun i ↦ by
      simp only [toPair, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hzS i with hz1 | hzm1
      · cases ε i.1 <;> simp [hz1]
      · cases ε i.1 <;> simp [hzm1]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  let target : Finset (Finset S × ({j : ι // j ∉ S} → Bool)) :=
    ((Finset.univ : Finset S).powersetCard ((S.card + 1) / 2)) ×ˢ Finset.univ
  have himg : T.map equivCube.toEmbedding = target := by
    ext ⟨A, η⟩
    simp only [Finset.mem_map_equiv, T, Finset.mem_filter, Finset.mem_univ, true_and, target,
      Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, and_true]
    have heq_p : toPair (equivCube.symm (A, η)) = (A, η) := hright (A, η)
    have hAle : A.card ≤ S.card := by simpa [Fintype.card_coe] using A.card_le_univ
    rw [hsum_eq, heq_p, mem_insert_iff, mem_singleton_iff]; dsimp only; omega
  have hT_eq : T.card = 2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
    have hc := congrArg Finset.card himg; rw [Finset.card_map] at hc; rw [hc]
    simp only [target, Finset.card_product, Finset.card_powersetCard, Fintype.card_coe,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
    rw [choose_succ_div_two_eq, mul_comm]
  rw [hT_eq]; push_cast; dsimp only [centralBinomProb]
  rw [show (2 : ℝ) ^ Fintype.card ι =
    (2 : ℝ) ^ (Fintype.card ι - S.card) * (2 : ℝ) ^ S.card by
      rw [← pow_add, Nat.sub_add_cancel S.card_le_univ]]; field_simp

private lemma measureReal_pi_eq_sign_average {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [Neg α] [MeasurableNeg α] {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, (μ i).map Neg.neg = μ i) {E : Set (ι → α)} (hE : MeasurableSet E) :
    (Measure.pi μ).real E =
      ∫ y, (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ({ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E}.ncard : ℝ)) ∂Measure.pi μ := by
  classical
  let signMap : (ι → Bool) → (ι → α) → (ι → α) := fun ε y i ↦ if ε i then y i else -y i
  have hmeas_sign : ∀ ε : ι → Bool, Measurable (signMap ε) := fun ε ↦
    measurable_pi_iff.mpr fun i ↦ by
      dsimp only [signMap]; cases ε i; exacts [(measurable_pi_apply i).neg, measurable_pi_apply i]
  have hpres : ∀ ε : ι → Bool, (Measure.pi μ).map (signMap ε) = Measure.pi μ := fun ε ↦ by
    have hpi := Measure.pi_map_pi (μ := μ) (f := fun (i : ι) (t : α) ↦ if ε i then t else -t)
      (fun i ↦ by cases ε i <;> fun_prop)
    simpa only [signMap, show (fun i ↦ (μ i).map (fun t : α ↦ if ε i then t else -t)) = μ from
      funext fun i ↦ by cases ε i <;> simp [hsym i]] using hpi
  have hinv_each : ∀ ε : ι → Bool, (Measure.pi μ).real E =
      ∫ y, (signMap ε ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) y ∂Measure.pi μ := fun ε ↦ by
    rw [integral_indicator (hE.preimage (hmeas_sign ε)), setIntegral_const, smul_eq_mul, mul_one]
    simp only [measureReal_def]
    rw [← Measure.map_apply (hmeas_sign ε) hE, hpres ε]
  have havg : (Measure.pi μ).real E = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ ε : ι → Bool, ∫ y, (signMap ε ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) y ∂Measure.pi μ := by
    simp_rw [← hinv_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast; field_simp
  rw [havg, ← integral_finsetSum Finset.univ fun ε _ ↦
    (integrable_const (1 : ℝ)).indicator (hE.preimage (hmeas_sign ε)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; congr 1
  have hcard_eq : (∑ ε : ι → Bool, (signMap ε ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) y) =
      ((Finset.univ.filter fun ε : ι → Bool ↦ signMap ε y ∈ E).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    split_ifs with hmem
    · rw [Set.indicator_of_mem (show y ∈ signMap ε ⁻¹' E from hmem), Nat.cast_one]
    · rw [Set.indicator_of_notMem (show y ∉ signMap ε ⁻¹' E from hmem), Nat.cast_zero]
  rw [hcard_eq, ← Set.ncard_coe_finset]; congr 2; ext ε; simp [signMap]

private lemma isProbabilityMeasure_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Kanter's inequality (trinomial comparison form)**: for any finite family of independent
symmetric real-valued random variables `X : ι → Ω → ℝ` on `(Ω, P)` and any `x : ℝ`, setting
`p i = (1 / 2) * P.real {ω | 1 ≤ |X i ω|}`, we have
`P.real {ω | |∑ i, X i ω - x| < 1} ≤ (Measure.pi (symTrinomialMeasure ∘ p)).real {∑ z_i ∈ {0, 1}}`.
-/
theorem kanter_abs_sum_sub_lt_one_le_symTrinomial {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Fintype ι] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_symm : ∀ i, (P.map (X i)).map Neg.neg = P.map (X i)) (x : ℝ) :
    let p : ι → ℝ := fun i ↦ (1 / 2) * P.real {ω | 1 ≤ |X i ω|}
    P.real {ω | |∑ i, X i ω - x| < 1} ≤ (Measure.pi fun i ↦ symTrinomialMeasure (p i)).real
      {z : ι → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} := by
  classical
  intro p
  have hpreal_le_one : ∀ s : Set Ω, P.real s ≤ 1 := fun s ↦ by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hp_mem : ∀ i, p i ∈ Set.Icc 0 (1 / 2) := fun i ↦
    ⟨by dsimp only [p]; linarith [measureReal_nonneg (μ := P) (s := {ω | 1 ≤ |X i ω|})],
      by dsimp only [p]; linarith [hpreal_le_one {ω | 1 ≤ |X i ω|}]⟩
  let μ : ι → Measure ℝ := fun i ↦ P.map (X i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ isProbabilityMeasure_of_map P (hX_meas i)
  let ν : ι → Measure ℤ := fun i ↦ symTrinomialMeasure (p i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_symTrinomialMeasure (hp_mem i)
  have hmap_pi : P.map (fun ω i ↦ X i ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_indep
  let E_real : Set (ι → ℝ) := {y | |∑ i, y i - x| < 1}
  have hmE_real : MeasurableSet E_real :=
    (isOpen_lt (by fun_prop : Continuous fun y : ι → ℝ ↦ |∑ i, y i - x|)
      continuous_const).measurableSet
  have hlhs_pi : P.real {ω | |∑ i, X i ω - x| < 1} = (Measure.pi μ).real E_real := by
    simp only [measureReal_def]
    rw [← hmap_pi, Measure.map_apply (measurable_pi_iff.mpr hX_meas) hmE_real]; rfl
  rw [hlhs_pi, measureReal_pi_eq_sign_average hX_symm hmE_real]
  let E_int : Set (ι → ℤ) := {z | (∑ i, z i) ∈ ({0, 1} : Set ℤ)}
  have hmE_int : MeasurableSet E_int :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      ({0, 1} : Set ℤ).to_countable.measurableSet
  change (∫ y, (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ({ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real}.ncard : ℝ)) ∂Measure.pi μ) ≤
    (Measure.pi ν).real E_int
  rw [measureReal_pi_eq_sign_average (fun i ↦ map_neg_symTrinomialMeasure (p i)) hmE_int]
  let f_real : ℝ → Bool := fun t ↦ if 1 ≤ |t| then true else false
  let f_int : ℤ → Bool := fun k ↦ if k ≠ 0 then true else false
  have hf_real : Measurable f_real :=
    Measurable.ite (isClosed_le continuous_const continuous_abs).measurableSet
      measurable_const measurable_const
  have hf_int : Measurable f_int := measurable_of_countable _
  let Φ : (ι → Bool) → ℝ := fun b ↦ centralBinomProb ({i : ι | b i = true}.ncard)
  have hΦ_meas : Measurable Φ := measurable_of_countable _
  have hm_vec_real : Measurable (fun (y : ι → ℝ) (i : ι) ↦ f_real (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hf_real.comp (measurable_pi_apply i)
  have hm_vec_int : Measurable (fun (z : ι → ℤ) (i : ι) ↦ f_int (z i)) :=
    measurable_pi_iff.mpr fun i ↦ hf_int.comp (measurable_pi_apply i)
  have hint_Φ_real : Integrable (fun y : ι → ℝ ↦ Φ (fun i ↦ f_real (y i))) (Measure.pi μ) :=
    (integrable_map_measure hΦ_meas.aestronglyMeasurable hm_vec_real.aemeasurable).mp
      Integrable.of_finite
  have hint_lhs : Integrable (fun y : ι → ℝ ↦ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ({ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real}.ncard : ℝ))
      (Measure.pi μ) := by
    have hm : Measurable (fun y : ι → ℝ ↦ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ({ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real}.ncard : ℝ)) := by
      have hsum_eq : ∀ y : ι → ℝ,
          ({ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real}.ncard : ℝ) =
            ∑ ε : ι → Bool, if |∑ i, (if ε i then y i else -y i) - x| < 1 then (1 : ℝ) else 0 := by
        intro y
        have hfin : {ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real} =
            ((Finset.univ.filter fun ε : ι → Bool ↦
              |∑ i, (if ε i then y i else -y i) - x| < 1) : Set (ι → Bool)) := by
          ext ε; simp [E_real]
        rw [hfin, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun ε _ ↦ by split_ifs <;> simp
      simp_rw [hsum_eq]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun ε _ ↦ ?_)
      have hm_abs : Measurable (fun y : ι → ℝ ↦ |∑ i, (if ε i then y i else -y i) - x|) :=
        continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦ by
          cases ε i; exacts [(measurable_pi_apply i).neg, measurable_pi_apply i]).sub
          measurable_const)
      exact Measurable.ite (hm_abs measurableSet_Iio) measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hc := Set.ncard_le_ncard (Set.subset_univ
      {ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real})
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool] at hc
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  have hlhs_le : (∫ y, (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ({ε : ι → Bool | (fun i ↦ if ε i then y i else -y i) ∈ E_real}.ncard : ℝ)) ∂Measure.pi μ) ≤
      ∫ y, Φ (fun i ↦ f_real (y i)) ∂Measure.pi μ := by
    refine integral_mono hint_lhs hint_Φ_real fun y ↦ ?_
    have hsperner := ncard_boolCube_abs_signed_sum_sub_lt_one_le y x
    have hset_y : {i : ι | (if 1 ≤ |y i| then true else false) = true} = {i : ι | 1 ≤ |y i|} := by
      ext i; simp
    dsimp only [Φ, f_real]; rw [hset_y]
    exact (mul_le_mul_of_nonneg_left hsperner (by positivity)).trans_eq
      (inv_mul_cancel_left₀ (by positivity) _)
  have hmap_bool_eq : (Measure.pi μ).map (fun y i ↦ f_real (y i)) =
      (Measure.pi ν).map (fun z i ↦ f_int (z i)) := by
    rw [Measure.pi_map_pi (μ := μ) (f := fun _ : ι ↦ f_real) (fun _ ↦ hf_real.aemeasurable),
      Measure.pi_map_pi (μ := ν) (f := fun _ : ι ↦ f_int) (fun _ ↦ hf_int.aemeasurable)]
    congr 1; ext i : 1
    have hp_r : IsProbabilityMeasure ((μ i).map f_real) := isProbabilityMeasure_of_map (μ i) hf_real
    have hp_z : IsProbabilityMeasure ((ν i).map f_int) := isProbabilityMeasure_of_map (ν i) hf_int
    have htrue : (μ i).map f_real {true} = (ν i).map f_int {true} := by
      rw [Measure.map_apply hf_real (measurableSet_singleton true),
        Measure.map_apply hf_int (measurableSet_singleton true),
        show f_real ⁻¹' {true} = {t : ℝ | 1 ≤ |t|} by ext t; simp [f_real],
        Measure.map_apply (hX_meas i) (isClosed_le continuous_const continuous_abs).measurableSet,
        ← ENNReal.ofReal_toReal (measure_ne_top P _),
        show f_int ⁻¹' {true} = {k : ℤ | k ≠ 0} by ext k; simp [f_int]]
      dsimp only [ν]
      rw [symTrinomialMeasure_apply,
        Set.indicator_of_mem (show (-1 : ℤ) ∈ {k : ℤ | k ≠ 0} by simp),
        Set.indicator_of_notMem (show (0 : ℤ) ∉ {k : ℤ | k ≠ 0} by simp),
        Set.indicator_of_mem (show (1 : ℤ) ∈ {k : ℤ | k ≠ 0} by simp),
        add_zero, ← ENNReal.ofReal_add (hp_mem i).1 (hp_mem i).1]
      congr 1; dsimp only [p, measureReal_def]
      change (P {ω | 1 ≤ |X i ω|}).toReal =
        1 / 2 * (P {ω | 1 ≤ |X i ω|}).toReal + 1 / 2 * (P {ω | 1 ≤ |X i ω|}).toReal; ring
    apply Measure.ext_of_singleton; intro b; cases b
    · rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext u; cases u <;> simp,
        prob_compl_eq_one_sub (measurableSet_singleton true),
        prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
    · exact htrue
  have hΦ_eq : (∫ y, Φ (fun i ↦ f_real (y i)) ∂Measure.pi μ) =
      ∫ z, Φ (fun i ↦ f_int (z i)) ∂Measure.pi ν := by
    rw [← integral_map hm_vec_real.aemeasurable hΦ_meas.aestronglyMeasurable, hmap_bool_eq,
      integral_map hm_vec_int.aemeasurable hΦ_meas.aestronglyMeasurable]
  have hae_supp : ∀ᵐ z ∂Measure.pi ν, ∀ i : ι, z i ∈ ({-1, 0, 1} : Set ℤ) := by
    rw [ae_all_iff]; intro i
    have hnull_i : ν i ({-1, 0, 1} : Set ℤ)ᶜ = 0 := by
      dsimp only [ν]; rw [symTrinomialMeasure_apply]; simp
    have hmp := (measurePreserving_eval ν i).measure_preimage
      (({-1, 0, 1} : Set ℤ)ᶜ.to_countable.measurableSet).nullMeasurableSet
    rwa [ae_iff, show {z : ι → ℤ | z i ∉ ({-1, 0, 1} : Set ℤ)} =
      (fun z : ι → ℤ ↦ z i) ⁻¹' ({-1, 0, 1} : Set ℤ)ᶜ from rfl, hmp]
  have hrhs_eq : (∫ z, Φ (fun i ↦ f_int (z i)) ∂Measure.pi ν) =
      ∫ z, (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ({ε : ι → Bool | (fun i ↦ if ε i then z i else -z i) ∈ E_int}.ncard : ℝ))
      ∂Measure.pi ν := by
    refine integral_congr_ae (hae_supp.mono fun z hz ↦ ?_)
    have htri := ncard_boolCube_signed_trinomial_sum_mem_zero_one_eq hz
    have hset_z : {i : ι | (if z i ≠ 0 then true else false) = true} = {i : ι | z i ≠ 0} := by
      ext i; simp
    dsimp only [Φ, f_int, E_int]
    rw [show {ε : ι → Bool | (∑ i, if ε i then z i else -z i) ∈ ({0, 1} : Set ℤ)} =
      {ε : ι → Bool | (fun i ↦ if ε i then z i else -z i) ∈
        {w : ι → ℤ | (∑ i, w i) ∈ ({0, 1} : Set ℤ)}} from rfl] at htri
    rw [hset_z, htri, inv_mul_cancel_left₀ (by positivity)]
  exact hlhs_le.trans_eq (hΦ_eq.trans hrhs_eq)

/-- **Kanter's inequality** (Kanter 1976; Mattner–Roos 2007, Corollary 1.3): for any finite
family of independent symmetric real-valued random variables `X : ι → Ω → ℝ` on a probability space
`(Ω, P)` and any `x : ℝ`, `P(|∑ i, X_i - x| < 1) ≤ (skellamMeasure r r).real ({0, 1} : Set ℤ)`,
where `r = (1 / 2) * ∑ i, P(|X_i| ≥ 1)`. -/
theorem kanter_abs_sum_sub_lt_one_le_skellam {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Fintype ι] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_symm : ∀ i, (P.map (X i)).map Neg.neg = P.map (X i)) (x : ℝ) :
    P.real {ω | |∑ i, X i ω - x| < 1} ≤
      (TauCeti.Probability.skellamMeasure
        ⟨∑ i, (1 / 2) * P.real {ω | 1 ≤ |X i ω|},
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) measureReal_nonneg⟩
        ⟨∑ i, (1 / 2) * P.real {ω | 1 ≤ |X i ω|},
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) measureReal_nonneg⟩).real
        ({0, 1} : Set ℤ) := by
  have hp : ∀ i : ι, (1 / 2) * P.real {ω | 1 ≤ |X i ω|} ∈ Set.Icc 0 (1 / 2) := fun i ↦ by
    have hle1 : P.real {ω | 1 ≤ |X i ω|} ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    exact ⟨mul_nonneg (by positivity) measureReal_nonneg, by linarith⟩
  exact (kanter_abs_sum_sub_lt_one_le_symTrinomial P hX_meas hX_indep hX_symm x).trans
    (symTrinomial_sum_zero_one_le_skellam hp)

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

/-- Nontrivial positive and negative witnesses for `IsProbabilityMeasure (symTrinomialMeasure p)`
on the integer carrier `ℤ`. -/
theorem exists_symTrinomialMeasure_probability_and_not :
    (∃ p : ℝ, IsProbabilityMeasure (symTrinomialMeasure p)) ∧
      ∃ q : ℝ, ¬ IsProbabilityMeasure (symTrinomialMeasure q) :=
  ⟨⟨1 / 4, isProbabilityMeasure_symTrinomialMeasure ⟨by norm_num, by norm_num⟩⟩,
    ⟨1, fun h ↦ by linarith [(isProbabilityMeasure_symTrinomialMeasure_iff.mp h).2]⟩⟩

/-- Concrete `[Nontrivial]` witness on `Fin 2 → ℤ` with `p = ![1 / 2, 1 / 2]` (`r = 1`): the sum of
two independent Rademacher variables lands in `{0, 1}` with exact probability `1 / 2`, bounded above
by `(skellamMeasure 1 1).real {0, 1} ≤ 1 / √π ≤ √(2 / π)`. -/
theorem symTrinomial_fin2_one_half_witness :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (Measure.pi fun i ↦ symTrinomialMeasure (p i)).real
        {z : Fin 2 → ℤ | (z 0 + z 1) ∈ ({0, 1} : Set ℤ)} = 1 / 2 ∧
      (1 / 2 : ℝ) ≤ (TauCeti.Probability.skellamMeasure 1 1).real ({0, 1} : Set ℤ) ∧
      (TauCeti.Probability.skellamMeasure 1 1).real ({0, 1} : Set ℤ) ≤ 1 / Real.sqrt Real.pi ∧
      (TauCeti.Probability.skellamMeasure 1 1).real ({0, 1} : Set ℤ) ≤ Real.sqrt (2 / Real.pi) := by
  intro p
  have hp : ∀ i : Fin 2, p i ∈ Set.Icc 0 (1 / 2) := fun i ↦ by fin_cases i <;> simp [p]
  let ν : Fin 2 → Measure ℤ := fun i ↦ symTrinomialMeasure (p i)
  have hν : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_symTrinomialMeasure (hp i)
  have hsum2 : ∀ z : Fin 2 → ℤ, z 0 + z 1 = ∑ i : Fin 2, z i := fun z ↦ (Fin.sum_univ_two z).symm
  let E : Set (Fin 2 → ℤ) := {z | (∑ i, z i) ∈ ({0, 1} : Set ℤ)}
  have hmE : MeasurableSet E := (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    ({0, 1} : Set ℤ).to_countable.measurableSet
  have hexact : (Measure.pi ν).real {z : Fin 2 → ℤ | (z 0 + z 1) ∈ ({0, 1} : Set ℤ)} = 1 / 2 := by
    simp_rw [hsum2]; change (Measure.pi ν).real E = 1 / 2
    rw [measureReal_pi_eq_sign_average (fun i ↦ map_neg_symTrinomialMeasure (p i)) hmE]
    have hae : ∀ᵐ z ∂Measure.pi ν, ∀ i : Fin 2, z i ∈ ({-1, 1} : Set ℤ) := by
      rw [ae_all_iff]; intro i
      have hnull_i : ν i ({-1, 1} : Set ℤ)ᶜ = 0 := by
        fin_cases i <;> simp [ν, p, symTrinomialMeasure_apply]
      have hmp := (measurePreserving_eval ν i).measure_preimage
        (({-1, 1} : Set ℤ)ᶜ.to_countable.measurableSet).nullMeasurableSet
      rwa [ae_iff, show {z : Fin 2 → ℤ | z i ∉ ({-1, 1} : Set ℤ)} =
        (fun z : Fin 2 → ℤ ↦ z i) ⁻¹' ({-1, 1} : Set ℤ)ᶜ from rfl, hmp]
    have hcongr : (∫ z, (((2 : ℝ) ^ Fintype.card (Fin 2))⁻¹ *
        ({ε : Fin 2 → Bool | (fun i ↦ if ε i then z i else -z i) ∈ E}.ncard : ℝ)) ∂Measure.pi ν) =
        ∫ _, (1 / 2 : ℝ) ∂Measure.pi ν := by
      refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
      have hz3 : ∀ i : Fin 2, z i ∈ ({-1, 0, 1} : Set ℤ) := fun i ↦ by
        have hi := hz i; simp only [mem_insert_iff, mem_singleton_iff] at hi ⊢; omega
      have htri := ncard_boolCube_signed_trinomial_sum_mem_zero_one_eq hz3
      have hne0 : {i : Fin 2 | z i ≠ 0} = Set.univ := by
        ext i; have hi := hz i
        simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, mem_univ, iff_true] at hi ⊢
        omega
      rw [hne0, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at htri; dsimp only [E]
      rw [show {ε : Fin 2 → Bool | (fun i ↦ if ε i then z i else -z i) ∈
          {w : Fin 2 → ℤ | (∑ i, w i) ∈ ({0, 1} : Set ℤ)}} =
        {ε : Fin 2 → Bool | (∑ i, if ε i then z i else -z i) ∈ ({0, 1} : Set ℤ)} from rfl, htri]
      dsimp only [centralBinomProb]; norm_num
    rw [hcongr, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hr_eq : (⟨∑ i : Fin 2, p i, Finset.sum_nonneg fun i _ ↦ (hp i).1⟩ : ℝ≥0) = 1 := by
    ext; simp [p, Fin.sum_univ_two]; norm_num
  have hsk := symTrinomial_sum_zero_one_le_skellam hp
  rw [hr_eq] at hsk; simp_rw [← hsum2] at hsk
  have hg1 := skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul (r := 1) zero_lt_one
  have hg2 := skellamMeasure_real_zero_one_le_sqrt_two_div_pi_mul (r := 1) zero_lt_one
  simp only [NNReal.coe_one, mul_one] at hg1 hg2
  exact ⟨hexact, hexact ▸ hsk, hg1, hg2⟩


end Papers.arxiv_2201_09861
