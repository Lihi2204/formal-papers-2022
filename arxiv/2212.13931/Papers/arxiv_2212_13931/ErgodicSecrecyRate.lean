module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.MinEsBka
public import Papers.arxiv_2212_13931.TtsBku
public import Papers.arxiv_2212_13931.TtsBka
public import Papers.arxiv_2212_13931.OtsCdf
public import Papers.arxiv_2212_13931.CanonicalSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Exact Ergodic Secrecy Rate Formulas for `MIN-ES`, `TTS`, and `OTS`

This module formalizes Section IV (`\label{section_ergodic_secrecy_rate}`) of
`arXiv:2212.13931v3`, deriving the closed-form ergodic secrecy rate (ESR) expressions for all six
schemes (`MIN-ES-BKU`, `MIN-ES-BKA`, `TTS-BKU`, `TTS-BKA`, `OTS-BKU`, and `OTS-BKA`) together
with a divergence theorem documenting why the printed negative-lower-limit incomplete gamma term
in the paper's OTS closed forms does not converge as a Lebesgue integral.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### Integrability and Exponential-Integral Evaluation Helpers -/

private lemma integrableOn_finset_sum_aux {ι : Type*} (M : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ m ∈ M, IntegrableOn (f m) S) :
    IntegrableOn (fun x : ℝ ↦ ∑ m ∈ M, f m x) S := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    have hadd : (fun x : ℝ ↦ ∑ m ∈ insert a s, f m x) = f a + fun x : ℝ ↦ ∑ m ∈ s, f m x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hadd]
    exact h1.add h2

private lemma integral_Ioi_finset_sum_aux {ι : Type*} (M : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ m ∈ M, IntegrableOn (f m) S) :
    ∫ x in S, ∑ m ∈ M, f m x = ∑ m ∈ M, ∫ x in S, f m x := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x : ℝ ↦ ∑ m ∈ s, f m x) S :=
      integrableOn_finset_sum_aux s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

private lemma integrableOn_Ioi_one_exp_neg_div_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (b * Real.exp (-(a * (x - 1)))) / (x * (a * x + b))) (Ioi 1) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).const_mul (Real.exp a)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hden : 0 < x * (a * x + b) := mul_pos (by linarith) (by positivity)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) hden.le), neg_mul]
  have hexp : Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have haxb : b ≤ a * x + b := le_add_of_nonneg_left (mul_pos ha (by linarith)).le
  have hle : b ≤ x * (a * x + b) := haxb.trans (le_mul_of_one_le_left (by positivity) hx.le)
  calc (b * (Real.exp a * Real.exp (-(a * x)))) / (x * (a * x + b))
      ≤ (b * (Real.exp a * Real.exp (-(a * x)))) / b := by gcongr
    _ = Real.exp a * Real.exp (-(a * x)) := by field_simp [hb.ne']

private lemma integrableOn_Ioi_one_exp_neg_div {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * (x - 1))) / x) (Ioi 1) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).const_mul (Real.exp a)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)), neg_mul]
  have hexp : Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  calc (Real.exp a * Real.exp (-(a * x))) / x
      ≤ (Real.exp a * Real.exp (-(a * x))) / 1 := by gcongr
    _ = Real.exp a * Real.exp (-(a * x)) := div_one _

private lemma integral_Ioi_one_exp_neg_div {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (1 : ℝ), Real.exp (-(a * (x - 1))) / x =
      -Real.exp a * Real.cauchyExpIntegral (-a) := by
  have hcomp := Measure.integral_comp_mul_left
    (Set.indicator (Ioi a) (fun t : ℝ ↦ Real.exp (-t) / t)) a
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hcomp
  have hcomp' : ∫ x, a * Set.indicator (Ioi a) (fun t : ℝ ↦ Real.exp (-t) / t) (a * x) =
      ∫ y, Set.indicator (Ioi a) (fun t : ℝ ↦ Real.exp (-t) / t) y := by
    rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hind : (fun x : ℝ ↦ a * Set.indicator (Ioi a) (fun t ↦ Real.exp (-t) / t) (a * x)) =
      Set.indicator (Ioi 1) (fun x : ℝ ↦ Real.exp (-(a * x)) / x) := by
    ext x
    by_cases hx : 1 < x
    · have hax : a < a * x := lt_mul_of_one_lt_right ha hx
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hax)]
      field_simp [ha.ne']
    · have hax : ¬(a < a * x) := fun h ↦ hx ((lt_mul_iff_one_lt_right ha).mp h)
      simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hx)),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hax))]
  have hE1 : ∫ x in Ioi (1 : ℝ), Real.exp (-(a * x)) / x = Real.expIntegralE1 a := by
    rw [← integral_indicator measurableSet_Ioi, ← hind, hcomp',
      integral_indicator measurableSet_Ioi, Real.expIntegralE1_apply]
  have hcongr : ∫ x in Ioi (1 : ℝ), Real.exp (-(a * (x - 1))) / x =
      ∫ x in Ioi (1 : ℝ), Real.exp a * (Real.exp (-(a * x)) / x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, mul_div_assoc]
  rw [hcongr, integral_const_mul, hE1, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 ha]
  ring

private lemma integrableOn_Ioi_one_exp_neg_div_add_pow {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * (x - 1))) / (x + c) ^ (m + 1)) (Ioi 1) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).const_mul
    (Real.exp a / (1 + c) ^ (m + 1))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hpos : 0 < x + c := by linarith
  rw [Real.norm_of_nonneg (by positivity), neg_mul]
  have hexp : Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have hpow : (1 + c) ^ (m + 1) ≤ (x + c) ^ (m + 1) := by gcongr
  calc Real.exp a * Real.exp (-(a * x)) / (x + c) ^ (m + 1)
      ≤ Real.exp a * Real.exp (-(a * x)) / (1 + c) ^ (m + 1) := by gcongr
    _ = Real.exp a / (1 + c) ^ (m + 1) * Real.exp (-(a * x)) := by ring

private lemma integrableOn_sum_exp_neg_div_mul_add {ι : Type*} (M : Finset ι) (w a b : ι → ℝ)
    (ha : ∀ m ∈ M, 0 < a m) (hb : ∀ m ∈ M, 0 < b m) :
    IntegrableOn (fun x : ℝ ↦ ∑ m ∈ M,
        w m * ((b m * Real.exp (-(a m * (x - 1)))) / (x * (a m * x + b m)))) (Ioi 1) := by
  refine integrableOn_finset_sum_aux M fun m hm ↦ ?_
  exact (integrableOn_Ioi_one_exp_neg_div_mul_add (ha m hm) (hb m hm)).const_mul (w m)

private lemma integral_sum_exp_neg_div_mul_add {ι : Type*} (M : Finset ι) (w a b : ι → ℝ)
    (ha : ∀ m ∈ M, 0 < a m) (hb : ∀ m ∈ M, 0 < b m) :
    ∫ x in Ioi (1 : ℝ), (∑ m ∈ M,
        w m * ((b m * Real.exp (-(a m * (x - 1)))) / (x * (a m * x + b m)))) =
      ∑ m ∈ M, w m * (Real.exp (a m + b m) * Real.cauchyExpIntegral (-(a m + b m)) -
        Real.exp (a m) * Real.cauchyExpIntegral (-(a m))) := by
  rw [integral_Ioi_finset_sum_aux M (fun m hm ↦
    (integrableOn_Ioi_one_exp_neg_div_mul_add (ha m hm) (hb m hm)).const_mul (w m))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_const_mul, integral_Ioi_one_exp_neg_div_mul_add (ha m hm) (hb m hm)]

private lemma integrableOn_ots_kernel {K : ℕ} {α : ℝ} (hα : 0 < α) {a : Fin K → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_inj : Function.Injective a) {i : Fin K → ℕ}
    (hi_pos : 0 < ∑ k : Fin K, i k) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(α * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k))
      (Ioi 1) := by
  have hint_zero : IntegrableOn (fun x : ℝ ↦
      otsZeroRes a i * (Real.exp (-(α * (x - 1))) / x)) (Ioi 1) :=
    (integrableOn_Ioi_one_exp_neg_div hα).const_mul _
  have hint_pole : IntegrableOn (fun x : ℝ ↦ ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
      otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) (Ioi 1) := by
    refine integrableOn_finset_sum_aux Finset.univ fun k _ ↦
      integrableOn_finset_sum_aux _ fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow : (fun x : ℝ ↦ otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) =
        fun x : ℝ ↦ otsPoleRes a i k j *
          (Real.exp (-(α * (x - 1))) / (x + a k) ^ ((j - 1) + 1)) := by
      ext x
      congr 3
      omega
    rw [hpow]
    exact (integrableOn_Ioi_one_exp_neg_div_add_pow hα (ha_pos k) (j - 1)).const_mul _
  refine (hint_zero.add hint_pole).congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := by linarith
  have hpf := ots_partial_fraction ha_pos ha_inj hi_pos hx0
  calc otsZeroRes a i * (Real.exp (-(α * (x - 1))) / x) +
        ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
          otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)
      = Real.exp (-(α * (x - 1))) * (otsZeroRes a i / x +
          ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k), otsPoleRes a i k j / (x + a k) ^ j) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    _ = Real.exp (-(α * (x - 1))) * (1 / (x * ∏ k : Fin K, (x + a k) ^ i k)) := by rw [← hpf]
    _ = Real.exp (-(α * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k) := by ring

private lemma integral_ots_kernel {K : ℕ} {α : ℝ} (hα : 0 < α) {a : Fin K → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_inj : Function.Injective a) {i : Fin K → ℕ}
    (hi_pos : 0 < ∑ k : Fin K, i k) :
    ∫ x in Ioi (1 : ℝ), Real.exp (-(α * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k) =
      -otsZeroRes a i * Real.exp α * Real.cauchyExpIntegral (-α) +
        ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
          otsPoleRes a i k j * expPoleTail α (a k) (j - 1) := by
  have hint_zero : IntegrableOn (fun x : ℝ ↦
      otsZeroRes a i * (Real.exp (-(α * (x - 1))) / x)) (Ioi 1) :=
    (integrableOn_Ioi_one_exp_neg_div hα).const_mul _
  have hint_pole_term : ∀ k : Fin K, ∀ j ∈ Finset.Icc 1 (i k), IntegrableOn
      (fun x : ℝ ↦ otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) (Ioi 1) :=
    fun k j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow : (fun x : ℝ ↦ otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) =
          fun x : ℝ ↦ otsPoleRes a i k j *
            (Real.exp (-(α * (x - 1))) / (x + a k) ^ ((j - 1) + 1)) := by
        ext x
        congr 3
        omega
      rw [hpow]
      exact (integrableOn_Ioi_one_exp_neg_div_add_pow hα (ha_pos k) (j - 1)).const_mul _
  have hint_pole_k : ∀ k : Fin K, IntegrableOn (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (i k),
      otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) (Ioi 1) :=
    fun k ↦ integrableOn_finset_sum_aux _ (hint_pole_term k)
  have hint_pole : IntegrableOn (fun x : ℝ ↦ ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
      otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) (Ioi 1) :=
    integrableOn_finset_sum_aux Finset.univ fun k _ ↦ hint_pole_k k
  have hcongr : ∫ x in Ioi (1 : ℝ),
      Real.exp (-(α * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k) =
      ∫ x in Ioi (1 : ℝ), (otsZeroRes a i * (Real.exp (-(α * (x - 1))) / x) +
        ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
          otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have hpf := ots_partial_fraction ha_pos ha_inj hi_pos (by linarith : 0 < x)
    calc Real.exp (-(α * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k)
        = Real.exp (-(α * (x - 1))) * (1 / (x * ∏ k : Fin K, (x + a k) ^ i k)) := by ring
      _ = Real.exp (-(α * (x - 1))) * (otsZeroRes a i / x +
            ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k), otsPoleRes a i k j / (x + a k) ^ j) := by
          rw [hpf]
      _ = otsZeroRes a i * (Real.exp (-(α * (x - 1))) / x) +
            ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
              otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  rw [hcongr, integral_add hint_zero hint_pole, integral_const_mul, integral_Ioi_one_exp_neg_div hα,
    integral_Ioi_finset_sum_aux Finset.univ fun k _ ↦ hint_pole_k k]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_Ioi_finset_sum_aux _ (hint_pole_term k)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow : (fun x : ℝ ↦ otsPoleRes a i k j * (Real.exp (-(α * (x - 1))) / (x + a k) ^ j)) =
        fun x : ℝ ↦ otsPoleRes a i k j *
          (Real.exp (-(α * (x - 1))) / (x + a k) ^ ((j - 1) + 1)) := by
      ext x
      congr 3
      omega
    rw [hpow, integral_const_mul, integral_Ioi_one_exp_neg_div_add_pow hα (ha_pos k) (j - 1)]

private lemma sum_ots_cdf_tail_div_eq {K : ℕ} {lamD x : ℝ} (hlamD : 0 < lamD)
    (n : ℕ) (lamE : Fin K → ℝ) :
    (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (x - 1))) /
        (lamD * x + lamE k)) ^ n / x =
      ∑ i ∈ multiIndexSet K n,
        (multiCoeff i : ℝ) * (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
          (Real.exp (-((n : ℝ) * lamD * (x - 1))) /
            (x * ∏ k : Fin K, (x + lamE k / lamD) ^ i k)) := by
  have hterm : (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (x - 1))) /
      (lamD * x + lamE k)) =
      ∑ k : Fin K,
        (hypoDistinctPDFWeight lamE k / lamD) *
          (Real.exp (-(lamD * (x - 1))) / (x + lamE k / lamD)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hden : lamD * x + lamE k = lamD * (x + lamE k / lamD) := by
      field_simp [hlamD.ne']
    rw [hden, ← div_mul_div_comm]
  rw [hterm, sum_pow_eq_sum_multiIndexSet K n, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsum_i : ∑ k : Fin K, i k = n := mem_multiIndexSet.mp hi
  have hdiv : ∏ k : Fin K, (Real.exp (-(lamD * (x - 1))) / (x + lamE k / lamD)) ^ i k =
      Real.exp (-((n : ℝ) * lamD * (x - 1))) / ∏ k : Fin K, (x + lamE k / lamD) ^ i k := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_i,
      ← Real.exp_nat_mul]
    congr 2
    ring
  have hprod : ∏ k : Fin K, ((hypoDistinctPDFWeight lamE k / lamD) *
      (Real.exp (-(lamD * (x - 1))) / (x + lamE k / lamD))) ^ i k =
      (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
        Real.exp (-((n : ℝ) * lamD * (x - 1))) / ∏ k : Fin K, (x + lamE k / lamD) ^ i k := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    rw [hdiv, mul_div_assoc]
  rw [hprod]
  ring

/-! ### Exact Ergodic Secrecy Rate Theorems (Section IV) -/

/-- Exact ergodic secrecy rate $\mathcal{C}_{\mathrm{erg}}$ for `MIN-ES-BKU` (Section IV-A,
`\label{erg_min_es_without}` and `\label{erg_min_es_without_final}`). -/
theorem esr_minEsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (snrRatioMinEsBku B SD SE) =
      (s / Real.log 2) * ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (Real.exp (tildeLamE lamE i + lamD) *
            Real.cauchyExpIntegral (-(tildeLamE lamE i + lamD)) -
          Real.exp lamD * Real.cauchyExpIntegral (-lamD)) := by
  let S : ℝ → ℝ := fun x ↦ ∑ i ∈ multiIndexSet K N,
    (s * hypoMinWeight lamE i) *
      ((tildeLamE lamE i * Real.exp (-(lamD * (x - 1)))) / (x * (lamD * x + tildeLamE lamE i)))
  have hS_int : IntegrableOn S (Ioi 1) :=
    integrableOn_sum_exp_neg_div_mul_add (multiIndexSet K N) (fun i ↦ s * hypoMinWeight lamE i)
      (fun _ ↦ lamD) (tildeLamE lamE) (fun _ _ ↦ hlamD)
      fun i hi ↦ tildeLamE_pos hlamE_pos (NeZero.pos N) hi
  have hcongr_fn : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (snrRatioMinEsBku B SD SE)) x) / x = S x := by
    intro x (hx : 1 < x)
    rw [cdf_snrRatioMinEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.sum_div, S]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hx0 : x ≠ 0 := by linarith
    have hpos_i := tildeLamE_pos hlamE_pos (NeZero.pos N) hi
    have hden1 : x * lamD + tildeLamE lamE i ≠ 0 := by positivity
    have hden2 : lamD * x + tildeLamE lamE i ≠ 0 := by positivity
    field_simp [hx0, hden1, hden2]
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (snrRatioMinEsBku B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    hS_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_snrRatioMinEsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ snrRatioMinEsBku B SD SE ω :=
    (ae_pos_snrRatioMinEsBku hlamD hlamE_pos hSD_law hSE_law).mono fun _ h ↦ h.le
  rw [esr_eq_integral_cdf hmeas hnonneg hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
    integral_sum_exp_neg_div_mul_add (multiIndexSet K N) (fun i ↦ s * hypoMinWeight lamE i)
      (fun _ ↦ lamD) (tildeLamE lamE) (fun _ _ ↦ hlamD)
      fun i hi ↦ tildeLamE_pos hlamE_pos (NeZero.pos N) hi]
  have hsum_s : ∑ i ∈ multiIndexSet K N, (s * hypoMinWeight lamE i) *
      (Real.exp (lamD + tildeLamE lamE i) *
          Real.cauchyExpIntegral (-(lamD + tildeLamE lamE i)) -
        Real.exp lamD * Real.cauchyExpIntegral (-lamD)) =
      s * ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (Real.exp (tildeLamE lamE i + lamD) *
            Real.cauchyExpIntegral (-(tildeLamE lamE i + lamD)) -
          Real.exp lamD * Real.cauchyExpIntegral (-lamD)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm lamD (tildeLamE lamE i)]
    ring
  rw [hsum_s]
  ring

/-- Exact ergodic secrecy rate $\mathcal{C}_{\mathrm{erg}}$ for `MIN-ES-BKA` (Section IV-B,
`\label{erg_min_es_with}`). -/
theorem esr_minEsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (snrRatioMinEsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i *
          (Real.exp (tildeLamE lamE i + lamD) *
              Real.cauchyExpIntegral (-(tildeLamE lamE i + lamD)) -
            Real.exp lamD * Real.cauchyExpIntegral (-lamD)) := by
  let term : ℕ → ℝ → ℝ := fun n x ↦ ∑ i ∈ multiIndexSet K n,
    ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i) *
      ((tildeLamE lamE i * Real.exp (-(lamD * (x - 1)))) / (x * (lamD * x + tildeLamE lamE i)))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (term n) (Ioi 1) := fun n hn ↦
    integrableOn_sum_exp_neg_div_mul_add (multiIndexSet K n)
      (fun i ↦ (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i)
      (fun _ ↦ lamD) (tildeLamE lamE) (fun _ _ ↦ hlamD)
      fun i hi ↦ tildeLamE_pos hlamE_pos (by have := (Finset.mem_Icc.mp hn).1; omega) hi
  have hS_int : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, term n x) (Ioi 1) :=
    integrableOn_finset_sum_aux _ hterm_int
  have hcongr_fn : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (snrRatioMinEsBka B SD SE)) x) / x = ∑ n ∈ Finset.Icc 1 N, term n x := by
    intro x (hx : 1 < x)
    rw [cdf_snrRatioMinEsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.sum_div, term]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hx0 : x ≠ 0 := by linarith
    have hpos_i := tildeLamE_pos hlamE_pos hn_pos hi
    have hden1 : x * lamD + tildeLamE lamE i ≠ 0 := by positivity
    have hden2 : lamD * x + tildeLamE lamE i ≠ 0 := by positivity
    field_simp [hx0, hden1, hden2]
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (snrRatioMinEsBka B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    hS_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_snrRatioMinEsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ snrRatioMinEsBka B SD SE ω :=
    (ae_pos_snrRatioMinEsBka hlamD hlamE_pos hSD_law hSE_law).mono fun _ h ↦ h.le
  rw [esr_eq_integral_cdf hmeas hnonneg hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
    integral_Ioi_finset_sum_aux _ hterm_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_sum_exp_neg_div_mul_add (multiIndexSet K n)
    (fun i ↦ (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i)
    (fun _ ↦ lamD) (tildeLamE lamE) (fun _ _ ↦ hlamD)
    fun i hi ↦ tildeLamE_pos hlamE_pos (by have := (Finset.mem_Icc.mp hn).1; omega) hi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm lamD (tildeLamE lamE i)]

/-- Exact ergodic secrecy rate $\mathcal{C}_{\mathrm{erg}}$ for `TTS-BKU` (Section IV-C,
`\label{eq_ERG_TTS_without}`). -/
theorem esr_ttsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (snrRatioTtsBku B SD SE) =
      (s / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
          (-Real.exp (n * lamD) * Real.cauchyExpIntegral (-(n * lamD)) +
            Real.exp (lamE k + n * lamD) * Real.cauchyExpIntegral (-(lamE k + n * lamD))) := by
  let term : ℕ → ℝ → ℝ := fun n x ↦ ∑ k : Fin K,
    ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k) *
      ((lamE k * Real.exp (-((n : ℝ) * lamD * (x - 1)))) /
        (x * ((n : ℝ) * lamD * x + lamE k)))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (term n) (Ioi 1) := fun n hn ↦
    integrableOn_sum_exp_neg_div_mul_add Finset.univ
      (fun k ↦ (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k)
      (fun _ ↦ (n : ℝ) * lamD) lamE
      (fun _ _ ↦ mul_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)) hlamD)
      fun k _ ↦ hlamE_pos k
  have hS_int : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, term n x) (Ioi 1) :=
    integrableOn_finset_sum_aux _ hterm_int
  have hcongr_fn : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (snrRatioTtsBku B SD SE)) x) / x = ∑ n ∈ Finset.Icc 1 N, term n x := by
    intro x (hx : 1 < x)
    rw [cdf_snrRatioTtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.sum_div, term]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hypoDistinctPDFWeight_eq_mul (hlamE_pos k).ne']
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hx0 : x ≠ 0 := by linarith
    have hk_pos := hlamE_pos k
    have hden1 : (n : ℝ) * x * lamD + lamE k ≠ 0 := by positivity
    have hden2 : (n : ℝ) * lamD * x + lamE k ≠ 0 := by positivity
    field_simp [hx0, hden1, hden2]
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (snrRatioTtsBku B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    hS_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_snrRatioTtsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ snrRatioTtsBku B SD SE ω :=
    (ae_pos_snrRatioTtsBku hlamD hlamE_pos hSD_law hSE_law).mono fun _ h ↦ h.le
  rw [esr_eq_integral_cdf hmeas hnonneg hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
    integral_Ioi_finset_sum_aux _ hterm_int]
  have hsum_eval : ∑ n ∈ Finset.Icc 1 N, ∫ x in Ioi (1 : ℝ), term n x =
      s * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
          (-Real.exp (n * lamD) * Real.cauchyExpIntegral (-(n * lamD)) +
            Real.exp (lamE k + n * lamD) * Real.cauchyExpIntegral (-(lamE k + n * lamD))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_sum_exp_neg_div_mul_add Finset.univ
      (fun k ↦ (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k)
      (fun _ ↦ (n : ℝ) * lamD) lamE
      (fun _ _ ↦ mul_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)) hlamD)
      fun k _ ↦ hlamE_pos k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm ((n : ℝ) * lamD) (lamE k)]
    ring
  rw [hsum_eval]
  ring

/-- Exact ergodic secrecy rate $\mathcal{C}_{\mathrm{erg}}$ for `TTS-BKA` (Section IV-D,
`\label{ERG_TTS_with}`). -/
theorem esr_ttsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (snrRatioTtsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
            (-Real.exp (q * lamD) * Real.cauchyExpIntegral (-(q * lamD)) +
              Real.exp (lamE k + q * lamD) * Real.cauchyExpIntegral (-(lamE k + q * lamD))) := by
  let termInner : ℕ → Fin K → ℝ → ℝ := fun n k x ↦ ∑ q ∈ Finset.Icc 1 n,
    ((Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
      (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k) *
      ((lamE k * Real.exp (-((q : ℝ) * lamD * (x - 1)))) /
        (x * ((q : ℝ) * lamD * x + lamE k)))
  have htermInner_int : ∀ n ∈ Finset.Icc 1 N, ∀ k : Fin K,
      IntegrableOn (termInner n k) (Ioi 1) := fun _ _ k ↦
    integrableOn_sum_exp_neg_div_mul_add _
      (fun q ↦ (Nat.choose N _ : ℝ) * (Nat.choose _ q : ℝ) * (1 - s) ^ (N - _) * s ^ _ *
        (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k)
      (fun q ↦ (q : ℝ) * lamD) (fun _ ↦ lamE k)
      (fun q hq ↦ mul_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)) hlamD)
      fun _ _ ↦ hlamE_pos k
  have htermOuter_int : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦ ∑ k : Fin K, termInner n k x) (Ioi 1) := fun n hn ↦
    integrableOn_finset_sum_aux Finset.univ fun k _ ↦ htermInner_int n hn k
  have hS_int : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, termInner n k x)
      (Ioi 1) :=
    integrableOn_finset_sum_aux _ htermOuter_int
  have hcongr_fn : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (snrRatioTtsBka B SD SE)) x) / x =
        ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, termInner n k x := by
    intro x (hx : 1 < x)
    rw [cdf_snrRatioTtsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.sum_div, termInner]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hypoDistinctPDFWeight_eq_mul (hlamE_pos k).ne']
    have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hx0 : x ≠ 0 := by linarith
    have hk_pos := hlamE_pos k
    have hden1 : (q : ℝ) * x * lamD + lamE k ≠ 0 := by positivity
    have hden2 : (q : ℝ) * lamD * x + lamE k ≠ 0 := by positivity
    field_simp [hx0, hden1, hden2]
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (snrRatioTtsBka B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    hS_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_snrRatioTtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ snrRatioTtsBka B SD SE ω :=
    (ae_pos_snrRatioTtsBka hSD_law hSE_law).mono fun _ h ↦ h.le
  rw [esr_eq_integral_cdf hmeas hnonneg hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
    integral_Ioi_finset_sum_aux _ htermOuter_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_Ioi_finset_sum_aux Finset.univ fun k _ ↦ htermInner_int n hn k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_sum_exp_neg_div_mul_add (Finset.Icc 1 n)
    (fun q ↦ (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
      (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k)
    (fun q ↦ (q : ℝ) * lamD) (fun _ ↦ lamE k)
    (fun q hq ↦ mul_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)) hlamD)
    fun _ _ ↦ hlamE_pos k]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [add_comm ((q : ℝ) * lamD) (lamE k)]
  ring

/-- Exact ergodic secrecy rate $\mathcal{C}_{\mathrm{erg}}$ for `OTS-BKU` (Section IV-E,
`\label{ERG_OTS_without}`). -/
theorem esr_otsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (snrRatioOtsBku B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s *
          (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
            (-otsZeroRes (fun k ↦ lamE k / lamD) i * Real.exp (n * lamD) *
                Real.cauchyExpIntegral (-(n * lamD)) +
              ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
                otsPoleRes (fun k ↦ lamE k / lamD) i k j *
                  expPoleTail (n * lamD) (lamE k / lamD) (j - 1)) := by
  let a : Fin K → ℝ := fun k ↦ lamE k / lamD
  have ha_pos : ∀ k, 0 < a k := fun k ↦ div_pos (hlamE_pos k) hlamD
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦
    hlamE_inj ((div_left_inj₀ hlamD.ne').mp h)
  let cBku : ℕ → (Fin K → ℕ) → ℝ := fun n i ↦
    (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s *
      (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k)
  let term : ℕ → (Fin K → ℕ) → ℝ → ℝ := fun n i x ↦
    cBku n i * (Real.exp (-((n : ℝ) * lamD * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ multiIndexSet K n,
      IntegrableOn (term n i) (Ioi 1) := fun n hn i hi ↦ by
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hα : 0 < (n : ℝ) * lamD := mul_pos (Nat.cast_pos.mpr hn_pos) hlamD
    have hi_pos : 0 < ∑ k : Fin K, i k := (mem_multiIndexSet.mp hi).symm ▸ hn_pos
    exact (integrableOn_ots_kernel hα ha_pos ha_inj hi_pos).const_mul (cBku n i)
  have houter_int : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦ ∑ i ∈ multiIndexSet K n, term n i x) (Ioi 1) :=
    fun n hn ↦ integrableOn_finset_sum_aux _ (hterm_int n hn)
  have hS_int : IntegrableOn (fun x : ℝ ↦
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, term n i x) (Ioi 1) :=
    integrableOn_finset_sum_aux _ houter_int
  have hcongr_fn : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (snrRatioOtsBku B SD SE)) x) / x =
        ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, term n i x := by
    intro x (hx : 1 < x)
    rw [cdf_snrRatioOtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow := sum_ots_cdf_tail_div_eq (x := x) hlamD n lamE
    calc s * ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (x - 1))) /
            (lamD * x + lamE k)) ^ n) / x
        = s * (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
            ((∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (x - 1))) /
              (lamD * x + lamE k)) ^ n / x) := by ring
      _ = s * (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
            ∑ i ∈ multiIndexSet K n,
              (multiCoeff i : ℝ) * (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
                (Real.exp (-((n : ℝ) * lamD * (x - 1))) /
                  (x * ∏ k : Fin K, (x + lamE k / lamD) ^ i k)) := by rw [hpow]
      _ = ∑ i ∈ multiIndexSet K n, term n i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [term, cBku, a]
          ring
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (snrRatioOtsBku B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    hS_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_snrRatioOtsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ snrRatioOtsBku B SD SE ω :=
    (ae_pos_snrRatioOtsBku hSD_law hSE_law).mono fun _ h ↦ h.le
  rw [esr_eq_integral_cdf hmeas hnonneg hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
    integral_Ioi_finset_sum_aux _ houter_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_Ioi_finset_sum_aux _ (hterm_int n hn)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hα : 0 < (n : ℝ) * lamD := mul_pos (Nat.cast_pos.mpr hn_pos) hlamD
  have hi_pos : 0 < ∑ k : Fin K, i k := (mem_multiIndexSet.mp hi).symm ▸ hn_pos
  dsimp only [term]
  rw [integral_const_mul, integral_ots_kernel hα ha_pos ha_inj hi_pos]

/-- Exact ergodic secrecy rate $\mathcal{C}_{\mathrm{erg}}$ for `OTS-BKA` (Section IV-F,
`\label{ERG_OTS_with}`). -/
theorem esr_otsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (snrRatioOtsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
          (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
            (-otsZeroRes (fun k ↦ lamE k / lamD) i * Real.exp (n * lamD) *
                Real.cauchyExpIntegral (-(n * lamD)) +
              ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
                otsPoleRes (fun k ↦ lamE k / lamD) i k j *
                  expPoleTail (n * lamD) (lamE k / lamD) (j - 1)) := by
  let a : Fin K → ℝ := fun k ↦ lamE k / lamD
  have ha_pos : ∀ k, 0 < a k := fun k ↦ div_pos (hlamE_pos k) hlamD
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦
    hlamE_inj ((div_left_inj₀ hlamD.ne').mp h)
  let cBka : ℕ → (Fin K → ℕ) → ℝ := fun n i ↦
    (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
      (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k)
  let term : ℕ → (Fin K → ℕ) → ℝ → ℝ := fun n i x ↦
    cBka n i * (Real.exp (-((n : ℝ) * lamD * (x - 1))) / (x * ∏ k : Fin K, (x + a k) ^ i k))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ multiIndexSet K n,
      IntegrableOn (term n i) (Ioi 1) := fun n hn i hi ↦ by
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hα : 0 < (n : ℝ) * lamD := mul_pos (Nat.cast_pos.mpr hn_pos) hlamD
    have hi_pos : 0 < ∑ k : Fin K, i k := (mem_multiIndexSet.mp hi).symm ▸ hn_pos
    exact (integrableOn_ots_kernel hα ha_pos ha_inj hi_pos).const_mul (cBka n i)
  have houter_int : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦ ∑ i ∈ multiIndexSet K n, term n i x) (Ioi 1) :=
    fun n hn ↦ integrableOn_finset_sum_aux _ (hterm_int n hn)
  have hS_int : IntegrableOn (fun x : ℝ ↦
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, term n i x) (Ioi 1) :=
    integrableOn_finset_sum_aux _ houter_int
  have hcongr_fn : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (snrRatioOtsBka B SD SE)) x) / x =
        ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, term n i x := by
    intro x (hx : 1 < x)
    rw [cdf_snrRatioOtsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow := sum_ots_cdf_tail_div_eq (x := x) hlamD n lamE
    calc (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (x - 1))) /
            (lamD * x + lamE k)) ^ n / x
        = (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
            ((∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamD * (x - 1))) /
              (lamD * x + lamE k)) ^ n / x) := by ring
      _ = (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
            ∑ i ∈ multiIndexSet K n,
              (multiCoeff i : ℝ) * (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
                (Real.exp (-((n : ℝ) * lamD * (x - 1))) /
                  (x * ∏ k : Fin K, (x + lamE k / lamD) ^ i k)) := by rw [hpow]
      _ = ∑ i ∈ multiIndexSet K n, term n i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [term, cBka, a]
          ring
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (snrRatioOtsBka B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    hS_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_snrRatioOtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ snrRatioOtsBka B SD SE ω :=
    (ae_pos_snrRatioOtsBka hSD_law hSE_law).mono fun _ h ↦ h.le
  rw [esr_eq_integral_cdf hmeas hnonneg hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
    integral_Ioi_finset_sum_aux _ houter_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_Ioi_finset_sum_aux _ (hterm_int n hn)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hα : 0 < (n : ℝ) * lamD := mul_pos (Nat.cast_pos.mpr hn_pos) hlamD
  have hi_pos : 0 < ∑ k : Fin K, i k := (mem_multiIndexSet.mp hi).symm ▸ hn_pos
  dsimp only [term]
  rw [integral_const_mul, integral_ots_kernel hα ha_pos ha_inj hi_pos]

/-! ### Case-1 Divergence of Negative-Lower-Limit Incomplete Gamma Term & Non-Vacuity -/

/-- Divergence of the printed OTS ESR incomplete-gamma integral when the lower limit is negative
($-c < 0$) and the first argument is nonpositive ($m = -p \le 0$), as in `BACKHAUL_BW.tex`
Section IV-E and IV-F: $\int_{-c}^\infty t^{-(p+1)} e^{-t}\,dt$ fails to be Lebesgue integrable
across $t = 0$, whereas the true pole tail is `expPoleTail` (which uses $E_1$ at a positive lower
limit). -/
theorem not_integrableOn_upperIncompleteGamma_neg_lower {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(p + 1 : ℤ)) * Real.exp (-t)) (Ioi (-c)) := by
  intro hint
  let δ : ℝ := min c 1
  have hδ_pos : 0 < δ := lt_min hc zero_lt_one
  have hsub : Ioc (0 : ℝ) δ ⊆ Ioi (-c) := by
    intro t ht
    rw [Set.mem_Ioi]
    linarith [ht.1]
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (-(p + 1 : ℤ)) * Real.exp (-t)) (Ioc 0 δ) :=
    hint.mono_set hsub
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 δ) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹) (volume.restrict (Ioc 0 δ)) :=
      (Measurable.inv measurable_id).aestronglyMeasurable
    refine (hint_Ioc.const_mul (Real.exp 1)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht with ⟨ht0, htδ⟩
    have ht1 : t ≤ 1 := htδ.trans (min_le_right c 1)
    have hp1 : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
    have hpow_le : t ^ (p + 1) ≤ t := by
      simpa using pow_le_pow_of_le_one ht0.le ht1 hp1
    have hinv_le : t⁻¹ ≤ (t ^ (p + 1))⁻¹ := inv_anti₀ (pow_pos ht0 _) hpow_le
    have hexp_ge : 1 ≤ Real.exp (1 - t) := Real.one_le_exp (sub_nonneg.mpr ht1)
    have hz : t ^ (-(p + 1 : ℤ)) = (t ^ (p + 1))⁻¹ := by
      rw [show -(p + 1 : ℤ) = -((p + 1 : ℕ) : ℤ) from by push_cast; rfl, zpow_neg, zpow_natCast]
    have hval : Real.exp 1 * (t ^ (-(p + 1 : ℤ)) * Real.exp (-t)) =
        (t ^ (p + 1))⁻¹ * Real.exp (1 - t) := by
      rw [hz, ← mul_assoc, mul_comm (Real.exp 1) _, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), hval]
    calc t⁻¹ = t⁻¹ * 1 := (mul_one _).symm
      _ ≤ (t ^ (p + 1))⁻¹ * Real.exp (1 - t) :=
        mul_le_mul hinv_le hexp_ge zero_le_one (by positivity)
  have hII : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr hint_inv
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h0 | h0mem
  · exact hδ_pos.ne h0
  · exact h0mem (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hδ_pos.le⟩))

/-- Joint non-vacuity witness on `CanonicalBackhaulOmega N K` showing that for all $N, K \ge 1$,
$s \in [0, 1]$, $\lambda_{\mathrm{D}} > 0$, and pairwise distinct $\lambda_{\mathrm{E}}^{(k)} > 0$,
all six Section IV ESR formulas hold simultaneously under `canonicalBackhaulMeasure`. -/
theorem esr_canonical_joint_witness (N K : ℕ) [NeZero N] [NeZero K] {s lamD : ℝ}
    {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    let P := canonicalBackhaulMeasure N K s lamD lamE
    let B := canonicalBackhaulB N K
    let SD := canonicalBackhaulSD N K
    let SE := canonicalBackhaulSE N K
    esr P (snrRatioMinEsBku B SD SE) =
      (s / Real.log 2) * ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (Real.exp (tildeLamE lamE i + lamD) *
            Real.cauchyExpIntegral (-(tildeLamE lamE i + lamD)) -
          Real.exp lamD * Real.cauchyExpIntegral (-lamD)) ∧
    esr P (snrRatioMinEsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * hypoMinWeight lamE i *
          (Real.exp (tildeLamE lamE i + lamD) *
              Real.cauchyExpIntegral (-(tildeLamE lamE i + lamD)) -
            Real.exp lamD * Real.cauchyExpIntegral (-lamD)) ∧
    esr P (snrRatioTtsBku B SD SE) =
      (s / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctWeight lamE k *
          (-Real.exp (n * lamD) * Real.cauchyExpIntegral (-(n * lamD)) +
            Real.exp (lamE k + n * lamD) * Real.cauchyExpIntegral (-(lamE k + n * lamD))) ∧
    esr P (snrRatioTtsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k *
            (-Real.exp (q * lamD) * Real.cauchyExpIntegral (-(q * lamD)) +
              Real.exp (lamE k + q * lamD) * Real.cauchyExpIntegral (-(lamE k + q * lamD))) ∧
    esr P (snrRatioOtsBku B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s *
          (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
            (-otsZeroRes (fun k ↦ lamE k / lamD) i * Real.exp (n * lamD) *
                Real.cauchyExpIntegral (-(n * lamD)) +
              ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
                otsPoleRes (fun k ↦ lamE k / lamD) i k j *
                  expPoleTail (n * lamD) (lamE k / lamD) (j - 1)) ∧
    esr P (snrRatioOtsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
          (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
            (-otsZeroRes (fun k ↦ lamE k / lamD) i * Real.exp (n * lamD) *
                Real.cauchyExpIntegral (-(n * lamD)) +
              ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
                otsPoleRes (fun k ↦ lamE k / lamD) i k j *
                  expPoleTail (n * lamD) (lamE k / lamD) (j - 1)) := by
  let _ : IsProbabilityMeasure (canonicalBackhaulMeasure N K s lamD lamE) :=
    isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE_pos
  have hB_indep := iIndepFun_canonicalBackhaulB N K hs0 hs1 hlamD hlamE_pos
  have hB_law := hasLaw_canonicalBackhaulB N K hs0 hs1 hlamD hlamE_pos
  have hSD_indep := iIndepFun_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE_pos
  have hSD_law := hasLaw_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE_pos
  have hSE_indep := iIndepFun_canonicalBackhaulSE N K hs0 hs1 hlamD hlamE_pos
  have hSE_law := hasLaw_canonicalBackhaulSE N K hs0 hs1 hlamD hlamE_pos
  let πE : (Fin N → Fin K → ℝ) → Fin N → ℝ := fun g n ↦ ∑ k : Fin K, g n k
  have hπE : Measurable πE :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  have hB_SDSE : IndepFun
      (fun ω n ↦ canonicalBackhaulB N K n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulSD N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
      (canonicalBackhaulMeasure N K s lamD lamE) :=
    (indepFun_canonicalBackhaul_B_SD_SE N K hs0 hs1 hlamD hlamE_pos).comp
      measurable_id (measurable_id.prodMap hπE)
  have hSD_BSE : IndepFun
      (fun ω n ↦ canonicalBackhaulSD N K n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulB N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
      (canonicalBackhaulMeasure N K s lamD lamE) :=
    (indepFun_canonicalBackhaul_SD_B_SE N K hs0 hs1 hlamD hlamE_pos).comp
      measurable_id (measurable_id.prodMap hπE)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact esr_minEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  · exact esr_minEsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  · exact esr_ttsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  · exact esr_ttsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  · exact esr_otsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE
  · exact esr_otsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
      hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE

end Papers.arxiv_2212_13931
