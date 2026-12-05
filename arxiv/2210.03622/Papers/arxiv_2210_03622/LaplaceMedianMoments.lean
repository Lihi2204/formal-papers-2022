/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Lambardi di San Miniato,
   "Bias-reduced estimation of mean absolute deviation around the median", arXiv:2210.03622
   (v1), https://arxiv.org/abs/2210.03622, DOI: https://doi.org/10.2139/ssrn.4308385. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Statistics.Estimation.QuantileRegression.MedianAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.SubGaussian

/-!
# Moment and Knight-Inequality Bounds for 1D Laplace Sample Medians

This internal helper module provides finite-sample eighth-moment bounds for sums of bounded
centered i.i.d. random variables and for 1D sample medians of i.i.d. $\mathrm{Laplace}(0, 1)$
variables via Knight's identity and Hoeffding's sub-Gaussian inequality, used in
`Papers.«arxiv-2210.03622».LeadBiasWitness`.
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### Sub-Gaussian eighth-moment bounds -/

private lemma pow_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-x) ≤ (k.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hterm : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum
      (fun i _ ↦ div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmul : x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
    rw [mul_comm]
    exact (div_le_iff₀ hfact).mp hterm
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
  exact hmul

private lemma integral_pow_eight_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {c : ℝ≥0} (hY_meas : Measurable Y) (hY : HasSubgaussianMGF Y c P) :
    Integrable (fun ω ↦ Y ω ^ 8) P ∧ ∫ ω, Y ω ^ 8 ∂P ≤ 80640 * Real.exp ((c : ℝ) / 2) := by
  have hpt : ∀ x : ℝ, x ^ 8 ≤ 40320 * (Real.exp (1 * x) + Real.exp ((-1) * x)) := fun x ↦ by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) 9
    have hterm : |x| ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ Real.exp |x| :=
      (Finset.single_le_sum
        (fun i _ ↦ div_nonneg (pow_nonneg (abs_nonneg x) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by decide : 8 < 9))).trans hsum
    have hfact : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num
    have hx8 : |x| ^ 8 = x ^ 8 := by
      calc |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
        _ = (x ^ 2) ^ 4 := by rw [sq_abs]
        _ = x ^ 8 := by ring
    have hexp_abs : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
      rcases le_total x 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0, one_mul, neg_one_mul]; linarith [Real.exp_pos x]
      · rw [abs_of_nonneg hx0, one_mul, neg_one_mul]; linarith [Real.exp_pos (-x)]
    rw [hfact, hx8] at hterm
    linarith
  have hint_bd : Integrable (fun ω ↦ 40320 * (Real.exp (1 * Y ω) + Real.exp ((-1) * Y ω))) P :=
    ((hY.integrable_exp_mul 1).add (hY.integrable_exp_mul (-1))).const_mul 40320
  have hint8 : Integrable (fun ω ↦ Y ω ^ 8) P := by
    refine hint_bd.mono' (hY_meas.pow_const 8).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt (Y ω)
  have hint_le := integral_mono hint8 hint_bd fun ω ↦ hpt (Y ω)
  have heval : ∫ ω, 40320 * (Real.exp (1 * Y ω) + Real.exp ((-1) * Y ω)) ∂P =
      40320 * (mgf Y P 1 + mgf Y P (-1)) := by
    rw [integral_const_mul, integral_add (hY.integrable_exp_mul 1) (hY.integrable_exp_mul (-1))]
    rfl
  have h1 : mgf Y P 1 ≤ Real.exp ((c : ℝ) / 2) := by simpa using hY.mgf_le 1
  have h2 : mgf Y P (-1) ≤ Real.exp ((c : ℝ) / 2) := by simpa using hY.mgf_le (-1)
  refine ⟨hint8, ?_⟩
  linarith

theorem integral_sum_pow_eight_le_of_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    {a b : ℝ} (hbd : ∀ i ω, X i ω ∈ Set.Icc a b) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (s : Finset ℕ) :
    Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ 8) P ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P ≤
        80640 * Real.exp (((‖b - a‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 / 2) * (s.card : ℝ) ^ 4 := by
  by_cases hs : s = ∅
  · subst hs
    simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, Finset.card_empty, CharP.cast_eq_zero, mul_zero]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have hm_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
    have hsubG : ∀ i ∈ s, HasSubgaussianMGF (X i) c P := fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hX_meas i).aemeasurable
        (Eventually.of_forall (hbd i)) (hmean i)
    have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
    let r : ℝ := (Real.sqrt (s.card : ℝ))⁻¹
    let Y : Ω → ℝ := fun ω ↦ r * ∑ i ∈ s, X i ω
    have hY_meas : Measurable Y :=
      measurable_const.mul (Finset.measurable_sum s fun i _ ↦ hX_meas i)
    let cr : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
    have hY_sg : HasSubgaussianMGF Y (cr * ∑ _i ∈ s, c) P :=
      hsum_sg.const_mul r
    have hc_eq : cr * ∑ _i ∈ s, c = c := by
      ext
      rw [NNReal.coe_mul, NNReal.coe_sum, Finset.sum_const, nsmul_eq_mul]
      change r ^ 2 * ((s.card : ℝ) * (c : ℝ)) = (c : ℝ)
      simp only [r, inv_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne']
    rw [hc_eq] at hY_sg
    obtain ⟨hintY, hY_bd⟩ := integral_pow_eight_le_of_hasSubgaussianMGF hY_meas hY_sg
    have hsum_eq : (fun ω ↦ (∑ i ∈ s, X i ω) ^ 8) = fun ω ↦ (s.card : ℝ) ^ 4 * Y ω ^ 8 := by
      ext ω
      have hX_eq : ∑ i ∈ s, X i ω = Real.sqrt (s.card : ℝ) * Y ω := by
        simp only [Y, r]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      rw [hX_eq, mul_pow]
      have hsq : Real.sqrt (s.card : ℝ) ^ 8 = (s.card : ℝ) ^ 4 := by
        calc Real.sqrt (s.card : ℝ) ^ 8 = (Real.sqrt (s.card : ℝ) ^ 2) ^ 4 := by ring
          _ = (s.card : ℝ) ^ 4 := by rw [Real.sq_sqrt hm_pos.le]
      rw [hsq]
    rw [hsum_eq, integral_const_mul]
    refine ⟨hintY.const_mul _, ?_⟩
    have hc_coe : ((c : ℝ≥0) : ℝ) = ((‖b - a‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 := by simp [c]
    rw [hc_coe] at hY_bd
    calc (s.card : ℝ) ^ 4 * ∫ ω, Y ω ^ 8 ∂P
        ≤ (s.card : ℝ) ^ 4 * (80640 * Real.exp (((‖b - a‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hY_bd (by positivity)
      _ = 80640 * Real.exp (((‖b - a‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 / 2) * (s.card : ℝ) ^ 4 := by ring

/-! ### Deterministic 1D sample-median Knight inequality -/

private noncomputable def argminList (g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: xs =>
    let m := argminList g xs
    if g x ≤ g m then x else m

private lemma argminList_mem (g : ℝ → ℝ) :
    ∀ (l : List ℝ), l ≠ [] → argminList g l ∈ l
  | [], h => (h rfl).elim
  | [x], _ => by simp [argminList]
  | x :: y :: ys, _ => by
    have ih := argminList_mem g (y :: ys) (List.cons_ne_nil y ys)
    simp only [argminList]
    split_ifs
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x ih

private lemma argminList_le (g : ℝ → ℝ) :
    ∀ (l : List ℝ) (x : ℝ), x ∈ l → g (argminList g l) ≤ g x
  | [], _, hx => by cases hx
  | [y], x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | y :: z :: zs, x, hx => by
    have ih := argminList_le g (z :: zs)
    simp only [argminList]
    set m := argminList g (z :: zs)
    split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact h.trans (ih x hx')
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact (lt_of_not_ge h).le
      · exact ih x hx'

private lemma measurable_argminList {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ℝ → ℝ)
    (hg : ∀ f : Ω → ℝ, Measurable f → Measurable (fun ω ↦ g ω (f ω))) :
    ∀ (l : List (Ω → ℝ)), (∀ f ∈ l, Measurable f) →
      Measurable (fun ω ↦ argminList (g ω) (l.map fun f ↦ f ω))
  | [], _ => by simp [argminList]
  | [f], hl => by simpa [argminList] using hl f (List.mem_singleton_self f)
  | f :: f' :: fs, hl => by
    have hf : Measurable f := hl f (List.mem_cons_self ..)
    have hm : Measurable (fun ω ↦ argminList (g ω) ((f' :: fs).map fun h ↦ h ω)) :=
      measurable_argminList g hg (f' :: fs) fun h hh ↦ hl h (List.mem_cons_of_mem f hh)
    have hset : MeasurableSet
        {ω | g ω (f ω) ≤ g ω (argminList (g ω) ((f' :: fs).map fun h ↦ h ω))} :=
      measurableSet_le (hg f hf) (hg _ hm)
    have hfun : (fun ω ↦ argminList (g ω) ((f :: f' :: fs).map fun h ↦ h ω)) =
        fun ω ↦ if g ω (f ω) ≤ g ω (argminList (g ω) ((f' :: fs).map fun h ↦ h ω)) then
          f ω else argminList (g ω) ((f' :: fs).map fun h ↦ h ω) := by
      ext ω; rfl
    rw [hfun]
    exact Measurable.ite hset hf hm

private lemma exists_l1_min_finset (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → ℝ) (t : ℝ) :
    ∃ j ∈ s, ∑ i ∈ s, |a i - a j| ≤ ∑ i ∈ s, |a i - t| := by
  let sLe : Finset ℕ := s.filter (fun i ↦ a i ≤ t)
  let sGt : Finset ℕ := s.filter (fun i ↦ t < a i)
  have hdisj : Disjoint sLe sGt := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [sLe, sGt, Finset.mem_filter] at hi1 hi2
    linarith
  have hunion : sLe ∪ sGt = s := by
    ext i
    simp only [sLe, sGt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases le_or_gt (a i) t with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  by_cases hcard : sGt.card ≤ sLe.card
  · have hsLe_ne : sLe.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hcard0 : sGt.card = 0 := Nat.eq_zero_of_le_zero (by simpa [hempty] using hcard)
      have hsGt_e : sGt = ∅ := Finset.card_eq_zero.mp hcard0
      have hs_e : s = ∅ := by rw [← hunion, hempty, hsGt_e]; simp
      exact hs.ne_empty hs_e
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image sLe a hsLe_ne
    have hj_s : j ∈ s := (Finset.mem_filter.mp hj_mem).1
    have hj_le : a j ≤ t := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_s, ?_⟩
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hsum_le : ∑ i ∈ sLe, |a i - a j| =
        (∑ i ∈ sLe, |a i - t|) - (sLe.card : ℝ) * (t - a j) := by
      have hpt : ∀ i ∈ sLe, |a i - a j| = |a i - t| - (t - a j) := fun i hi ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hj_max i hi)),
          abs_of_nonpos (sub_nonpos.mpr (Finset.mem_filter.mp hi).2)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_gt : ∑ i ∈ sGt, |a i - a j| =
        (∑ i ∈ sGt, |a i - t|) + (sGt.card : ℝ) * (t - a j) := by
      have hpt : ∀ i ∈ sGt, |a i - a j| = |a i - t| + (t - a j) := fun i hi ↦ by
        have ht_lt : t < a i := (Finset.mem_filter.mp hi).2
        rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hj_le ht_lt)),
          abs_of_pos (sub_pos.mpr ht_lt)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (sGt.card : ℝ) ≤ (sLe.card : ℝ) := by exact_mod_cast hcard
    rw [hsum_le, hsum_gt]
    nlinarith
  · push Not at hcard
    have hsGt_ne : sGt.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
    obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image sGt a hsGt_ne
    have hj_s : j ∈ s := (Finset.mem_filter.mp hj_mem).1
    have hj_gt : t < a j := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_s, ?_⟩
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hsum_le : ∑ i ∈ sLe, |a i - a j| =
        (∑ i ∈ sLe, |a i - t|) + (sLe.card : ℝ) * (a j - t) := by
      have hpt : ∀ i ∈ sLe, |a i - a j| = |a i - t| + (a j - t) := fun i hi ↦ by
        have hai_le_t : a i ≤ t := (Finset.mem_filter.mp hi).2
        rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hai_le_t hj_gt)),
          abs_of_nonpos (sub_nonpos.mpr hai_le_t)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_gt : ∑ i ∈ sGt, |a i - a j| =
        (∑ i ∈ sGt, |a i - t|) - (sGt.card : ℝ) * (a j - t) := by
      have hpt : ∀ i ∈ sGt, |a i - a j| = |a i - t| - (a j - t) := fun i hi ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (hj_min i hi)),
          abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (sLe.card : ℝ) ≤ (sGt.card : ℝ) := by exact_mod_cast hcard.le
    rw [hsum_le, hsum_gt]
    nlinarith

/-- Measurable finite-sample 1D `ℓ₁`-median selector over a finset `s`. -/
noncomputable def l1Median1D {Ω : Type*} (s : Finset ℕ) (y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  argminList (fun t ↦ ∑ i ∈ s, |y i ω - t|) ((s.toList.map fun i ↦ y i).map fun f ↦ f ω)

theorem measurable_l1Median1D {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ℕ) {y : ℕ → Ω → ℝ} (hy : ∀ i, Measurable (y i)) :
    Measurable (l1Median1D s y) := by
  refine measurable_argminList (fun ω t ↦ ∑ i ∈ s, |y i ω - t|) ?_ _ ?_
  · intro f hf
    exact Finset.measurable_sum s fun i _ ↦ continuous_abs.measurable.comp ((hy i).sub hf)
  · intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact hy i

theorem l1Median1D_min {Ω : Type*} (s : Finset ℕ) (y : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ) :
    ∑ i ∈ s, |y i ω - l1Median1D s y ω| ≤ ∑ i ∈ s, |y i ω - t| := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨j, hj, hmin⟩ := exists_l1_min_finset s hs (fun i ↦ y i ω) t
    have hmem : y j ω ∈ (s.toList.map fun i ↦ y i).map fun f ↦ f ω :=
      List.mem_map.mpr ⟨y j, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩, rfl⟩
    exact (argminList_le (fun u ↦ ∑ i ∈ s, |y i ω - u|) _ _ hmem).trans hmin

theorem l1Median1D_mem {Ω : Type*} (s : Finset ℕ) (hs : s.Nonempty)
    (y : ℕ → Ω → ℝ) (ω : Ω) :
    ∃ j ∈ s, l1Median1D s y ω = y j ω := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hne : ((s.toList.map fun i ↦ y i).map fun f ↦ f ω) ≠ [] := by
    intro h
    have hmem : y i₀ ω ∈ ((s.toList.map fun i ↦ y i).map fun f ↦ f ω) :=
      List.mem_map.mpr ⟨y i₀, List.mem_map.mpr ⟨i₀, Finset.mem_toList.mpr hi₀, rfl⟩, rfl⟩
    rw [h] at hmem
    cases hmem
  have hmem := argminList_mem (fun t ↦ ∑ i ∈ s, |y i ω - t|) _ hne
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
  exact ⟨j, Finset.mem_toList.mp hj, hEq.symm⟩

theorem l1Median1D_congr {Ω : Type*} (s : Finset ℕ) {y₁ y₂ : ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, y₁ i = y₂ i) (ω : Ω) :
    l1Median1D s y₁ ω = l1Median1D s y₂ ω := by
  dsimp only [l1Median1D]
  have h1 : (fun t ↦ ∑ i ∈ s, |y₁ i ω - t|) = fun t ↦ ∑ i ∈ s, |y₂ i ω - t| := by
    ext t
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]
  have h2 : ((s.toList.map fun i ↦ y₁ i).map fun f ↦ f ω) =
      ((s.toList.map fun i ↦ y₂ i).map fun f ↦ f ω) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_
    exact congrFun (h i (Finset.mem_toList.mp hi)) ω
  rw [h1, h2]

theorem median_card_lt_le_half (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ)
    (hmin : ∀ u : ℝ, ∑ i ∈ s, |a i - t| ≤ ∑ i ∈ s, |a i - u|) :
    2 * (s.filter (fun i ↦ a i < t)).card ≤ s.card := by
  by_contra! hgt
  let sLt := s.filter (fun i ↦ a i < t)
  let sGe := s.filter (fun i ↦ t ≤ a i)
  change 2 * sLt.card > s.card at hgt
  have hdisj : Disjoint sLt sGe := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [sLt, sGe, Finset.mem_filter] at h1 h2
    linarith
  have hunion : sLt ∪ sGe = s := by
    ext i
    simp only [sLt, sGe, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases lt_or_ge (a i) t with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  have hcard_sum : sLt.card + sGe.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsGe_lt : sGe.card < sLt.card := by omega
  have hsLt_ne : sLt.Nonempty := Finset.card_pos.mp (by omega)
  let d : Finset ℝ := sLt.image (fun i ↦ t - a i)
  have hd_ne : d.Nonempty := hsLt_ne.image _
  set δ : ℝ := d.min' hd_ne
  have hδ_pos : 0 < δ := by
    obtain ⟨i₀, hi₀, hEq⟩ := Finset.mem_image.mp (d.min'_mem hd_ne)
    have hlt : a i₀ < t := (Finset.mem_filter.mp hi₀).2
    linarith
  have hδ_le : ∀ i ∈ sLt, δ ≤ t - a i := fun i hi ↦
    Finset.min'_le d (t - a i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hlt_sum : ∑ i ∈ s, |a i - (t - δ)| < ∑ i ∈ s, |a i - t| := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ sLt, |a i - (t - δ)| = (∑ i ∈ sLt, |a i - t|) - δ * (sLt.card : ℝ) := by
      have hpt : ∀ i ∈ sLt, |a i - (t - δ)| = |a i - t| - δ := fun i hi ↦ by
        have h1' : a i ≤ t - δ := by linarith [hδ_le i hi]
        have h2' : a i < t := (Finset.mem_filter.mp hi).2
        rw [abs_of_nonpos (sub_nonpos.mpr h1'), abs_of_neg (sub_neg.mpr h2')]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    have h2 : ∑ i ∈ sGe, |a i - (t - δ)| = (∑ i ∈ sGe, |a i - t|) + δ * (sGe.card : ℝ) := by
      have hpt : ∀ i ∈ sGe, |a i - (t - δ)| = |a i - t| + δ := fun i hi ↦ by
        have h1' : t ≤ a i := (Finset.mem_filter.mp hi).2
        rw [abs_of_pos (by linarith : 0 < a i - (t - δ)), abs_of_nonneg (sub_nonneg.mpr h1')]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    have hcard_r : (sGe.card : ℝ) < (sLt.card : ℝ) := by exact_mod_cast hsGe_lt
    rw [h1, h2]
    nlinarith
  linarith [hmin (t - δ)]

theorem median_card_gt_le_half (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ)
    (hmin : ∀ u : ℝ, ∑ i ∈ s, |a i - t| ≤ ∑ i ∈ s, |a i - u|) :
    2 * (s.filter (fun i ↦ t < a i)).card ≤ s.card := by
  have hmin' : ∀ u : ℝ, ∑ i ∈ s, |(-a i) - (-t)| ≤ ∑ i ∈ s, |(-a i) - u| := by
    intro u
    have h1 : ∀ i, |(-a i) - (-t)| = |a i - t| := fun i ↦ by
      rw [show (-a i) - (-t) = -(a i - t) by ring, abs_neg]
    have h2 : ∀ i, |(-a i) - u| = |a i - (-u)| := fun i ↦ by
      rw [show (-a i) - u = -(a i - (-u)) by ring, abs_neg]
    simp_rw [h1, h2]
    exact hmin (-u)
  have h := median_card_lt_le_half s (fun i ↦ -a i) (-t) hmin'
  have hfilt : s.filter (fun i ↦ -a i < -t) = s.filter (fun i ↦ t < a i) := by
    ext i; simp [neg_lt_neg_iff]
  rwa [hfilt] at h

theorem abs_sum_abs_sub_median_le (s : Finset ℕ) (a : ℕ → ℝ) (μ t : ℝ)
    (hLt : 2 * (s.filter (fun i ↦ a i < t)).card ≤ s.card)
    (hGt : 2 * (s.filter (fun i ↦ t < a i)).card ≤ s.card) :
    |∑ i ∈ s, (|a i - t| - |a i - μ|)| ≤
      2 * |t - μ| * |∑ i ∈ s, ((1 / 2 : ℝ) - if a i ≤ μ then (1 : ℝ) else 0)| := by
  by_cases ht_eq : t = μ
  · subst ht_eq
    simp
  let S : ℝ := ∑ i ∈ s, ((1 / 2 : ℝ) - if a i ≤ μ then (1 : ℝ) else 0)
  have hS_eq : S = (s.card : ℝ) / 2 - ((s.filter (fun i ↦ a i ≤ μ)).card : ℝ) := by
    simp only [S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
    ring
  have hknight : (1 / 2 : ℝ) * ∑ i ∈ s, (|a i - t| - |a i - μ|) =
      -(t - μ) * S + ∑ i ∈ s, ∫ r in (0 : ℝ)..(t - μ),
        ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : |a i - t| - |a i - μ| = |(a i - μ) - (t - μ)| - |a i - μ| := by ring_nf
    have h2 : (a i - μ ≤ 0) ↔ (a i ≤ μ) := sub_nonpos
    rw [h1, PaperLib.Statistics.knightIdentity (a i - μ) (t - μ)]
    simp only [h2]
  have hrem_nonneg : 0 ≤ ∑ i ∈ s, ∫ r in (0 : ℝ)..(t - μ),
      ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases htm : 0 ≤ t - μ
    · rw [intervalIntegral.integral_of_le htm]
      refine setIntegral_nonneg measurableSet_Ioc fun r hr ↦ ?_
      by_cases h0 : a i - μ ≤ 0
      · have hr0 : a i - μ ≤ r := le_trans h0 hr.1.le
        simp [h0, hr0]
      · simp only [h0, ↓reduceIte, sub_zero]
        split_ifs <;> norm_num
    · have htm' : t - μ < 0 := lt_of_not_ge htm
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htm'.le, neg_nonneg]
      refine setIntegral_nonpos measurableSet_Ioc fun r hr ↦ ?_
      by_cases h0 : a i - μ ≤ 0
      · simp only [h0, ↓reduceIte]
        split_ifs <;> norm_num
      · push Not at h0
        have hr0 : ¬ a i - μ ≤ r := not_le_of_gt (lt_of_le_of_lt hr.2 h0)
        simp [not_le_of_gt h0, hr0]
  have hrem_le : (∑ i ∈ s, ∫ r in (0 : ℝ)..(t - μ),
      ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0))) ≤
      (t - μ) * S := by
    rcases lt_or_gt_of_ne ht_eq with hlt_μ | hgt_μ
    · have htm' : t - μ < 0 := sub_neg.mpr hlt_μ
      have hpt : ∀ i ∈ s, (∫ r in (0 : ℝ)..(t - μ),
          ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0))) ≤
          (μ - t) * (if t < a i ∧ a i ≤ μ then (1 : ℝ) else 0) := by
        intro i _
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htm'.le]
        by_cases hmid : t < a i ∧ a i ≤ μ
        · simp only [hmid, and_self, ↓reduceIte, mul_one]
          have hge_const : ∀ r ∈ Set.Ioc (t - μ) (0 : ℝ),
              (-1 : ℝ) ≤
                ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0)) := by
            intro r _
            have h0 : a i - μ ≤ 0 := sub_nonpos.mpr hmid.2
            simp only [h0, ↓reduceIte]
            split_ifs <;> norm_num
          have hint1 : IntegrableOn (fun r : ℝ ↦
              (if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0))
              (Set.Ioc (t - μ) 0) volume := by
            refine IntegrableOn.of_bound
              (by simp [Real.volume_Ioc])
              ((Measurable.ite (measurableSet_le measurable_const measurable_id)
                measurable_const measurable_const).sub measurable_const).aestronglyMeasurable
              2 (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
          have hint_neg : ∫ _r in Set.Ioc (t - μ) (0 : ℝ), (-1 : ℝ) = -(μ - t) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, zero_sub,
              ENNReal.toReal_ofReal (by linarith)]
            ring
          have hmono := setIntegral_mono_on
            (integrableOn_const (by simp [Real.volume_Ioc]))
            hint1 measurableSet_Ioc hge_const
          linarith
        · simp only [hmid, ↓reduceIte, mul_zero]
          have hzero : ∫ r in Set.Ioc (t - μ) (0 : ℝ),
              ((if a i - μ ≤ r then (1 : ℝ) else 0) -
                (if a i - μ ≤ 0 then (1 : ℝ) else 0)) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
            rcases not_and_or.mp hmid with hle | hgt'
            · push Not at hle
              have h1 : a i - μ ≤ 0 := sub_nonpos.mpr (by linarith [hle, hr.2])
              have h2 : a i - μ ≤ r := sub_le_iff_le_add'.mpr (by linarith [hr.1])
              simp [h1, h2]
            · push Not at hgt'
              have h1 : ¬ a i - μ ≤ 0 := not_le_of_gt (sub_pos.mpr hgt')
              have h2 : ¬ a i - μ ≤ r := not_le_of_gt (by linarith [hr.2])
              simp [h1, h2]
          rw [hzero, neg_zero]
      have hcard_mid : ((s.filter (fun i ↦ t < a i ∧ a i ≤ μ)).card : ℝ) ≤ -S := by
        have hsub : s.filter (fun i ↦ t < a i ∧ a i ≤ μ) ⊆
            s.filter (fun i ↦ a i ≤ μ) \ s.filter (fun i ↦ a i ≤ t) := by
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
          exact ⟨⟨hi.1, hi.2.2⟩, fun h ↦ by linarith [hi.2.1, h.2]⟩
        have hsub2 : s.filter (fun i ↦ a i ≤ t) ⊆ s.filter (fun i ↦ a i ≤ μ) := by
          intro i hi
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, hi.2.trans hlt_μ.le⟩
        have hdisj_t : Disjoint (s.filter (fun i ↦ a i ≤ t)) (s.filter (fun i ↦ t < a i)) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2
          linarith
        have hunion_t : s.filter (fun i ↦ a i ≤ t) ∪ s.filter (fun i ↦ t < a i) = s := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
          · intro hi
            rcases le_or_gt (a i) t with h | h
            · exact Or.inl ⟨hi, h⟩
            · exact Or.inr ⟨hi, h⟩
        have hcard_t : (s.filter (fun i ↦ a i ≤ t)).card +
            (s.filter (fun i ↦ t < a i)).card = s.card := by
          rw [← Finset.card_union_of_disjoint hdisj_t, hunion_t]
        have hc1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hsub2] at hc1
        have hc2 := Finset.card_le_card hsub2
        have hc3 : 2 * (s.filter (fun i ↦ t < a i ∧ a i ≤ μ)).card + s.card ≤
            2 * (s.filter (fun i ↦ a i ≤ μ)).card := by
          omega
        have hc3_r : 2 * ((s.filter (fun i ↦ t < a i ∧ a i ≤ μ)).card : ℝ) + (s.card : ℝ) ≤
            2 * ((s.filter (fun i ↦ a i ≤ μ)).card : ℝ) := by
          exact_mod_cast hc3
        linarith [hS_eq]
      calc (∑ i ∈ s, ∫ r in (0 : ℝ)..(t - μ),
              ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0)))
          ≤ ∑ i ∈ s, (μ - t) * (if t < a i ∧ a i ≤ μ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = (μ - t) * ((s.filter (fun i ↦ t < a i ∧ a i ≤ μ)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ (μ - t) * (-S) := mul_le_mul_of_nonneg_left hcard_mid (by linarith)
        _ = (t - μ) * S := by ring
    · have htm : 0 < t - μ := sub_pos.mpr hgt_μ
      have hpt : ∀ i ∈ s, (∫ r in (0 : ℝ)..(t - μ),
          ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0))) ≤
          (t - μ) * (if μ < a i ∧ a i < t then (1 : ℝ) else 0) := by
        intro i _
        rw [intervalIntegral.integral_of_le htm.le]
        by_cases hmid : μ < a i ∧ a i < t
        · simp only [hmid, and_self, ↓reduceIte, mul_one]
          have hle_const : ∀ r ∈ Set.Ioc (0 : ℝ) (t - μ),
              ((if a i - μ ≤ r then (1 : ℝ) else 0) -
                (if a i - μ ≤ 0 then (1 : ℝ) else 0)) ≤ 1 := by
            intro r _
            have hnot : ¬ a i - μ ≤ 0 := by linarith [hmid.1]
            simp only [hnot, ↓reduceIte, sub_zero]
            split_ifs <;> norm_num
          have hint1 : IntegrableOn (fun r : ℝ ↦
              (if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0))
              (Set.Ioc 0 (t - μ)) volume := by
            refine IntegrableOn.of_bound
              (by simp [Real.volume_Ioc])
              ((Measurable.ite (measurableSet_le measurable_const measurable_id)
                measurable_const measurable_const).sub measurable_const).aestronglyMeasurable
              2 (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
          calc ∫ r in Set.Ioc (0 : ℝ) (t - μ),
                ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0))
              ≤ ∫ _r in Set.Ioc (0 : ℝ) (t - μ), (1 : ℝ) :=
                setIntegral_mono_on hint1
                  (integrableOn_const (by simp [Real.volume_Ioc]))
                  measurableSet_Ioc hle_const
            _ = t - μ := by
                rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
                  sub_zero, ENNReal.toReal_ofReal htm.le]
        · simp only [hmid, ↓reduceIte, mul_zero]
          have hzero : ∫ r in Set.Ioc (0 : ℝ) (t - μ),
              ((if a i - μ ≤ r then (1 : ℝ) else 0) -
                (if a i - μ ≤ 0 then (1 : ℝ) else 0)) = 0 := by
            rcases not_and_or.mp hmid with hle | hge
            · push Not at hle
              refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
              have h1 : a i - μ ≤ 0 := by linarith
              have h2 : a i - μ ≤ r := le_trans h1 hr.1.le
              simp [h1, h2]
            · push Not at hge
              rw [integral_Ioc_eq_integral_Ioo]
              refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
              have h1 : ¬ a i - μ ≤ 0 := by linarith [hr.1, hr.2, hge]
              have h2 : ¬ a i - μ ≤ r := by linarith [hr.2, hge]
              simp [h1, h2]
          rw [hzero]
      have hcard_mid : ((s.filter (fun i ↦ μ < a i ∧ a i < t)).card : ℝ) ≤ S := by
        have hsub : s.filter (fun i ↦ μ < a i ∧ a i < t) ⊆
            s.filter (fun i ↦ a i < t) \ s.filter (fun i ↦ a i ≤ μ) := by
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
          exact ⟨⟨hi.1, hi.2.2⟩, fun h ↦ by linarith [hi.2.1, h.2]⟩
        have hsub2 : s.filter (fun i ↦ a i ≤ μ) ⊆ s.filter (fun i ↦ a i < t) := by
          intro i hi
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, lt_of_le_of_lt hi.2 hgt_μ⟩
        have hc1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hsub2] at hc1
        have hc2 := Finset.card_le_card hsub2
        have hc3 : (s.filter (fun i ↦ μ < a i ∧ a i < t)).card +
            (s.filter (fun i ↦ a i ≤ μ)).card ≤ s.card / 2 := by
          omega
        have hdiv : ((s.card / 2 : ℕ) : ℝ) ≤ (s.card : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast Nat.div_mul_le_self s.card 2
        have hsum_nat : ((s.filter (fun i ↦ μ < a i ∧ a i < t)).card : ℝ) +
            ((s.filter (fun i ↦ a i ≤ μ)).card : ℝ) ≤ ((s.card / 2 : ℕ) : ℝ) := by
          exact_mod_cast hc3
        linarith [hS_eq]
      calc (∑ i ∈ s, ∫ r in (0 : ℝ)..(t - μ),
              ((if a i - μ ≤ r then (1 : ℝ) else 0) - (if a i - μ ≤ 0 then (1 : ℝ) else 0)))
          ≤ ∑ i ∈ s, (t - μ) * (if μ < a i ∧ a i < t then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = (t - μ) * ((s.filter (fun i ↦ μ < a i ∧ a i < t)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ (t - μ) * S := mul_le_mul_of_nonneg_left hcard_mid htm.le
  have h1 : -(t - μ) * S ≤ (1 / 2 : ℝ) * ∑ i ∈ s, (|a i - t| - |a i - μ|) := by linarith
  have h2 : (1 / 2 : ℝ) * ∑ i ∈ s, (|a i - t| - |a i - μ|) ≤ 0 := by linarith
  have habs_half : |(1 / 2 : ℝ) * ∑ i ∈ s, (|a i - t| - |a i - μ|)| ≤ |t - μ| * |S| := by
    rw [abs_of_nonpos h2]
    have hle1 : (t - μ) * S ≤ |t - μ| * |S| := by
      have h0 : (t - μ) * S ≤ |(t - μ) * S| := le_abs_self _
      rwa [abs_mul] at h0
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at habs_half
  linarith

/-! ### Eighth-moment bound for the 1D `Laplace(0, 1)` sample median -/

private lemma integral_pow_seven_mul_exp_neg_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, 8 * t ^ 7 * Real.exp (-a * t ^ 2) ≤ 24 / a ^ 4 := by
  let P : ℝ → ℝ := fun u ↦ u ^ 3 + 3 * u ^ 2 + 6 * u + 6
  let F : ℝ → ℝ := fun t ↦ -(4 / a ^ 4) * P (a * t ^ 2) * Real.exp (-a * t ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (8 * t ^ 7 * Real.exp (-a * t ^ 2)) t := by
    intro t _
    have hu : HasDerivAt (fun x : ℝ ↦ a * x ^ 2) (2 * a * t) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul a)
    have hP : HasDerivAt (fun x : ℝ ↦ P (a * x ^ 2))
        ((3 * (a * t ^ 2) ^ 2 + 6 * (a * t ^ 2) + 6) * (2 * a * t)) t := by
      convert (((hu.pow 3).add ((hu.pow 2).const_mul 3)).add (hu.const_mul 6)).add
        (hasDerivAt_const t (6 : ℝ)) using 1
      ring
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x ^ 2))
        (Real.exp (-a * t ^ 2) * (-(2 * a * t))) t := by
      have hneg : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-(2 * a * t)) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul (-a))
      exact hneg.exp
    convert ((hP.const_mul (-(4 / a ^ 4))).mul hexp) using 1
    dsimp only [P]
    field_simp [ha.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 8 * t ^ 7 * Real.exp (-a * t ^ 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = -(24 / a ^ 4) := by
    simp only [F, P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add, Real.exp_zero, mul_one]
    ring
  have hF1 : F 1 ≤ 0 := by
    have hpos : 0 ≤ (4 / a ^ 4) * ((a * 1 ^ 2) ^ 3 + 3 * (a * 1 ^ 2) ^ 2 +
        6 * (a * 1 ^ 2) + 6) * Real.exp (-a * 1 ^ 2) := by positivity
    change -(4 / a ^ 4) * ((a * 1 ^ 2) ^ 3 + 3 * (a * 1 ^ 2) ^ 2 +
        6 * (a * 1 ^ 2) + 6) * Real.exp (-a * 1 ^ 2) ≤ 0
    linarith
  linarith

private lemma laplace_median_tail_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ}
    (hε_meas : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hlaw : ∀ i, HasLaw (ε i) (TauCeti.Probability.laplaceMeasure 0 1) P)
    (s : Finset ℕ) (hs : s.Nonempty) (M : Ω → ℝ)
    (hM_mem : ∀ ω, ∃ i ∈ s, M ω = ε i ω)
    (hM_lt : ∀ ω, 2 * (s.filter (fun i ↦ ε i ω < M ω)).card ≤ s.card)
    (hM_gt : ∀ ω, 2 * (s.filter (fun i ↦ M ω < ε i ω)).card ≤ s.card) :
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      P.real {ω | t < |M ω|} ≤ 2 * Real.exp (-(s.card : ℝ) * t ^ 2 / 8)) ∧
    (∀ t : ℝ, 1 ≤ t →
      P.real {ω | t < |M ω|} ≤ 2 * Real.exp (-(s.card : ℝ) / 8)) ∧
    (∀ t : ℝ, 0 < t →
      P.real {ω | t < |M ω|} ≤ (s.card : ℝ) * Real.exp (-t)) := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hpos_tail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t < ε 0 ω} = (1 / 2 : ℝ) * Real.exp (-t) := by
    intro t ht
    simp only [Measure.real_def]
    rw [show {ω | t < ε 0 ω} = ε 0 ⁻¹' Set.Ioi t from rfl,
      ← Measure.map_apply (hε_meas 0) measurableSet_Ioi, (hlaw 0).map_eq]
    change (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi t) =
      (1 / 2 : ℝ) * Real.exp (-t)
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos ht]
    ring_nf
  have hneg_tail : ∀ t : ℝ, 0 ≤ t → P.real {ω | ε 0 ω < -t} ≤ (1 / 2 : ℝ) * Real.exp (-t) := by
    intro t ht
    have hle : P.real {ω | ε 0 ω < -t} ≤ P.real {ω | ε 0 ω ≤ -t} :=
      measureReal_mono fun _ (h : ε 0 _ < -t) ↦ le_of_lt h
    simp only [Measure.real_def] at hle ⊢
    rw [show {ω | ε 0 ω ≤ -t} = ε 0 ⁻¹' Set.Iic (-t) from rfl,
      ← Measure.map_apply (hε_meas 0) measurableSet_Iic, (hlaw 0).map_eq] at hle
    have hval := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
      (μ := 0) (b := 1) one_pos (by linarith : -t ≤ 0)
    simp only [Measure.real_def, sub_zero, div_one] at hval
    linarith
  have hupper_hoeff : ∀ t : ℝ, 0 < t →
      P.real {ω | t < M ω} ≤
        Real.exp (-2 * (s.card : ℝ) * ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2) := by
    intro t ht
    let p : ℝ := P.real {ω | t < ε 0 ω}
    have hp_eq : p = (1 / 2 : ℝ) * Real.exp (-t) := hpos_tail t ht.le
    have hp_le : p ≤ 1 / 2 := by
      rw [hp_eq]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    let Z : ℕ → Ω → ℝ := fun i ω ↦ (if t < ε i ω then (1 : ℝ) else 0) - p
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
      (Measurable.ite (measurableSet_lt measurable_const (hε_meas i))
        measurable_const measurable_const).sub measurable_const
    have hZ_indep : iIndepFun Z P :=
      hindep.comp (fun _ u ↦ (if t < u then (1 : ℝ) else 0) - p)
        (fun _ ↦ (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const).sub measurable_const)
    have hZ_bd : ∀ i ω, Z i ω ∈ Set.Icc (-p) (1 - p) := fun i ω ↦ by
      simp only [Z, Set.mem_Icc]; split_ifs <;> constructor <;> linarith
    have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
      have hset : MeasurableSet {ω | t < ε i ω} := measurableSet_lt measurable_const (hε_meas i)
      have hind : (fun ω ↦ if t < ε i ω then (1 : ℝ) else 0) =
          Set.indicator {ω | t < ε i ω} (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator_apply]
      have hint_ind : Integrable (fun ω ↦ if t < ε i ω then (1 : ℝ) else 0) P := by
        rw [hind]; exact (integrable_const (1 : ℝ)).indicator hset
      have hpi : P.real {ω | t < ε i ω} = p := by
        simp only [p, Measure.real_def]
        rw [show {ω | t < ε i ω} = ε i ⁻¹' Set.Ioi t from rfl,
          show {ω | t < ε 0 ω} = ε 0 ⁻¹' Set.Ioi t from rfl,
          ← Measure.map_apply (hε_meas i) measurableSet_Ioi,
          ← Measure.map_apply (hε_meas 0) measurableSet_Ioi,
          (hlaw i).map_eq, (hlaw 0).map_eq]
      simp only [Z]
      rw [integral_sub hint_ind (integrable_const p), hind, integral_indicator_const _ hset,
        smul_eq_mul, mul_one, hpi, integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
    have hZ_sg : ∀ i ∈ s, HasSubgaussianMGF (Z i) ((1 / 2 : ℝ≥0) ^ 2) P := fun i _ ↦ by
      have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hZ_meas i).aemeasurable
        (Eventually.of_forall (hZ_bd i)) (hZ_mean i)
      have hc : ‖(1 - p) - (-p)‖₊ = (1 : ℝ≥0) := by ext; simp
      simpa [hc] using h
    have hsub_ev : {ω | t < M ω} ⊆ {ω | (s.card : ℝ) * (1 / 2 - p) ≤ ∑ i ∈ s, Z i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsub_filt : s.filter (fun i ↦ ε i ω ≤ t) ⊆ s.filter (fun i ↦ ε i ω < M ω) := by
        intro i hi
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, lt_of_le_of_lt hi.2 hω⟩
      have hdisj : Disjoint (s.filter (fun i ↦ ε i ω ≤ t)) (s.filter (fun i ↦ t < ε i ω)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
      have hunion : s.filter (fun i ↦ ε i ω ≤ t) ∪ s.filter (fun i ↦ t < ε i ω) = s := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi; rcases le_or_gt (ε i ω) t with h | h
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, h⟩
      have hcard_sum : (s.filter (fun i ↦ ε i ω ≤ t)).card +
          (s.filter (fun i ↦ t < ε i ω)).card = s.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hc1 := Finset.card_le_card hsub_filt
      have hc2 := hM_lt ω
      have hge_nat : s.card ≤ 2 * (s.filter (fun i ↦ t < ε i ω)).card := by omega
      have hge_real : (s.card : ℝ) / 2 ≤ ((s.filter (fun i ↦ t < ε i ω)).card : ℝ) := by
        have : (s.card : ℝ) ≤ 2 * ((s.filter (fun i ↦ t < ε i ω)).card : ℝ) := by
          exact_mod_cast hge_nat
        linarith
      have hsum_Z : ∑ i ∈ s, Z i ω =
          ((s.filter (fun i ↦ t < ε i ω)).card : ℝ) - (s.card : ℝ) * p := by
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_sg
      (mul_nonneg (Nat.cast_nonneg s.card) (by linarith : 0 ≤ 1 / 2 - p))
    refine ((measureReal_mono hsub_ev).trans hhoeff).trans_eq ?_
    have hp_diff : 1 / 2 - p = (1 / 2 : ℝ) * (1 - Real.exp (-t)) := by rw [hp_eq]; ring
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast
    rw [hp_diff]
    have hm_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    congr 1; field_simp [hm_ne]
  have hlower_hoeff : ∀ t : ℝ, 0 < t →
      P.real {ω | M ω < -t} ≤
        Real.exp (-2 * (s.card : ℝ) * ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2) := by
    intro t ht
    let q : ℝ := P.real {ω | ε 0 ω < -t}
    have hq_le_exp : q ≤ (1 / 2 : ℝ) * Real.exp (-t) := hneg_tail t ht.le
    have hq_le : q ≤ 1 / 2 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    let Z : ℕ → Ω → ℝ := fun i ω ↦ (if ε i ω < -t then (1 : ℝ) else 0) - q
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
      (Measurable.ite (measurableSet_lt (hε_meas i) measurable_const)
        measurable_const measurable_const).sub measurable_const
    have hZ_indep : iIndepFun Z P :=
      hindep.comp (fun _ u ↦ (if u < -t then (1 : ℝ) else 0) - q)
        (fun _ ↦ (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const).sub measurable_const)
    have hZ_bd : ∀ i ω, Z i ω ∈ Set.Icc (-q) (1 - q) := fun i ω ↦ by
      simp only [Z, Set.mem_Icc]; split_ifs <;> constructor <;> linarith
    have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
      have hset : MeasurableSet {ω | ε i ω < -t} := measurableSet_lt (hε_meas i) measurable_const
      have hind : (fun ω ↦ if ε i ω < -t then (1 : ℝ) else 0) =
          Set.indicator {ω | ε i ω < -t} (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator_apply]
      have hint_ind : Integrable (fun ω ↦ if ε i ω < -t then (1 : ℝ) else 0) P := by
        rw [hind]; exact (integrable_const (1 : ℝ)).indicator hset
      have hqi : P.real {ω | ε i ω < -t} = q := by
        simp only [q, Measure.real_def]
        rw [show {ω | ε i ω < -t} = ε i ⁻¹' Set.Iio (-t) from rfl,
          show {ω | ε 0 ω < -t} = ε 0 ⁻¹' Set.Iio (-t) from rfl,
          ← Measure.map_apply (hε_meas i) measurableSet_Iio,
          ← Measure.map_apply (hε_meas 0) measurableSet_Iio,
          (hlaw i).map_eq, (hlaw 0).map_eq]
      simp only [Z]
      rw [integral_sub hint_ind (integrable_const q), hind, integral_indicator_const _ hset,
        smul_eq_mul, mul_one, hqi, integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
    have hZ_sg : ∀ i ∈ s, HasSubgaussianMGF (Z i) ((1 / 2 : ℝ≥0) ^ 2) P := fun i _ ↦ by
      have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hZ_meas i).aemeasurable
        (Eventually.of_forall (hZ_bd i)) (hZ_mean i)
      have hc : ‖(1 - q) - (-q)‖₊ = (1 : ℝ≥0) := by ext; simp
      simpa [hc] using h
    have hsub_ev : {ω | M ω < -t} ⊆ {ω | (s.card : ℝ) * (1 / 2 - q) ≤ ∑ i ∈ s, Z i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsub_filt : s.filter (fun i ↦ -t ≤ ε i ω) ⊆ s.filter (fun i ↦ M ω < ε i ω) := by
        intro i hi
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, lt_of_lt_of_le hω hi.2⟩
      have hdisj : Disjoint (s.filter (fun i ↦ ε i ω < -t)) (s.filter (fun i ↦ -t ≤ ε i ω)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
      have hunion : s.filter (fun i ↦ ε i ω < -t) ∪ s.filter (fun i ↦ -t ≤ ε i ω) = s := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi; rcases lt_or_ge (ε i ω) (-t) with h | h
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, h⟩
      have hcard_sum : (s.filter (fun i ↦ ε i ω < -t)).card +
          (s.filter (fun i ↦ -t ≤ ε i ω)).card = s.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hc1 := Finset.card_le_card hsub_filt
      have hc2 := hM_gt ω
      have hge_nat : s.card ≤ 2 * (s.filter (fun i ↦ ε i ω < -t)).card := by omega
      have hge_real : (s.card : ℝ) / 2 ≤ ((s.filter (fun i ↦ ε i ω < -t)).card : ℝ) := by
        have : (s.card : ℝ) ≤ 2 * ((s.filter (fun i ↦ ε i ω < -t)).card : ℝ) := by
          exact_mod_cast hge_nat
        linarith
      have hsum_Z : ∑ i ∈ s, Z i ω =
          ((s.filter (fun i ↦ ε i ω < -t)).card : ℝ) - (s.card : ℝ) * q := by
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_sg
      (mul_nonneg (Nat.cast_nonneg s.card) (by linarith : 0 ≤ 1 / 2 - q))
    have hexp_le : Real.exp (-2 * (s.card : ℝ) * (1 / 2 - q) ^ 2) ≤
        Real.exp (-2 * (s.card : ℝ) * ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiff1 : (1 / 2 : ℝ) * (1 - Real.exp (-t)) ≤ 1 / 2 - q := by linarith
      have hdiff0 : 0 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-t)) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
      have hsq : ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2 ≤ (1 / 2 - q) ^ 2 :=
        sq_le_sq' (by linarith) hdiff1
      have hm_nonneg : (0 : ℝ) ≤ 2 * (s.card : ℝ) := by positivity
      nlinarith
    refine ((measureReal_mono hsub_ev).trans hhoeff).trans (le_trans (le_of_eq ?_) hexp_le)
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast
    have hm_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    congr 1; field_simp [hm_ne]
  have hunion_abs : ∀ t : ℝ,
      P.real {ω | t < |M ω|} ≤ P.real {ω | t < M ω} + P.real {ω | M ω < -t} := fun t ↦ by
    have hsub : {ω | t < |M ω|} ⊆ {ω | t < M ω} ∪ {ω | M ω < -t} := fun ω hω ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs] at hω ⊢
      rcases hω with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht1
    have hexp_bound : Real.exp (-t) ≤ 1 - t / 2 := by
      have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have h2 : (1 + t / 2) ^ 2 ≤ Real.exp t := by
        have hsq : (1 + t / 2) ^ 2 ≤ Real.exp (t / 2) ^ 2 :=
          sq_le_sq' (by linarith) h1
        have hexp_sq : Real.exp (t / 2) ^ 2 = Real.exp t := by
          rw [← Real.exp_nat_mul]; ring_nf
        linarith
      have h3 : 1 ≤ (1 - t / 2) * (1 + t / 2) ^ 2 := by
        have hdiff : (1 - t / 2) * (1 + t / 2) ^ 2 - 1 = (t / 2) * (1 - t / 2 - t ^ 2 / 4) := by
          ring
        have hpoly : 0 ≤ (t / 2) * (1 - t / 2 - t ^ 2 / 4) := by
          have ht2 : t ^ 2 ≤ t := by nlinarith
          nlinarith
        linarith
      have hinv : (Real.exp t)⁻¹ ≤ (1 + t / 2) ^ 2 * (Real.exp t)⁻¹ * (1 - t / 2) := by
        have hexp_pos : 0 < Real.exp t := Real.exp_pos t
        calc (Real.exp t)⁻¹ = 1 * (Real.exp t)⁻¹ := (one_mul _).symm
          _ ≤ ((1 - t / 2) * (1 + t / 2) ^ 2) * (Real.exp t)⁻¹ :=
              mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hexp_pos.le)
          _ = (1 + t / 2) ^ 2 * (Real.exp t)⁻¹ * (1 - t / 2) := by ring
      have hle_one : (1 + t / 2) ^ 2 * (Real.exp t)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos t), one_mul]
        exact h2
      rw [Real.exp_neg]
      nlinarith [show 0 ≤ 1 - t / 2 by linarith]
    have h1m : t / 4 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-t)) := by linarith
    have hexp_cmp : Real.exp (-2 * (s.card : ℝ) * ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2) ≤
        Real.exp (-(s.card : ℝ) * t ^ 2 / 8) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (t / 4) ^ 2 ≤ ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2 :=
        sq_le_sq' (by linarith) h1m
      have hm_nonneg : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith [(hupper_hoeff t ht0).trans hexp_cmp, (hlower_hoeff t ht0).trans hexp_cmp,
      hunion_abs t]
  · intro t ht1
    have hexp1 : Real.exp (-t) ≤ 1 / 2 := by
      have hle : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg zero_le_one 2
        simp [Finset.sum_range_succ] at h
        linarith
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
      exact hle.trans hinv
    have h1m : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - Real.exp (-t)) := by linarith
    have hexp_cmp : Real.exp (-2 * (s.card : ℝ) * ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2) ≤
        Real.exp (-(s.card : ℝ) / 8) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) * (1 - Real.exp (-t))) ^ 2 :=
        sq_le_sq' (by linarith) h1m
      have hm_nonneg : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith [(hupper_hoeff t (by linarith)).trans hexp_cmp,
      (hlower_hoeff t (by linarith)).trans hexp_cmp, hunion_abs t]
  · intro t ht0
    have hsub : {ω | t < |M ω|} ⊆ ⋃ i ∈ s, {ω | t < |ε i ω|} := fun ω hω ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨i, hi, hEq⟩ := hM_mem ω
      exact ⟨i, hi, hEq ▸ hω⟩
    have hsingle : ∀ i ∈ s, P.real {ω | t < |ε i ω|} ≤ Real.exp (-t) := fun i _ ↦ by
      have hsub_i : {ω | t < |ε i ω|} ⊆ {ω | t < ε i ω} ∪ {ω | ε i ω < -t} := fun ω hω ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs] at hω ⊢
        rcases hω with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      have hpi1 : P.real {ω | t < ε i ω} = (1 / 2 : ℝ) * Real.exp (-t) := by
        have hmap_eq : P.real {ω | t < ε i ω} = P.real {ω | t < ε 0 ω} := by
          simp only [Measure.real_def]
          rw [show {ω | t < ε i ω} = ε i ⁻¹' Set.Ioi t from rfl,
            show {ω | t < ε 0 ω} = ε 0 ⁻¹' Set.Ioi t from rfl,
            ← Measure.map_apply (hε_meas i) measurableSet_Ioi,
            ← Measure.map_apply (hε_meas 0) measurableSet_Ioi,
            (hlaw i).map_eq, (hlaw 0).map_eq]
        rw [hmap_eq, hpos_tail t ht0.le]
      have hpi2 : P.real {ω | ε i ω < -t} ≤ (1 / 2 : ℝ) * Real.exp (-t) := by
        have hmap_eq : P.real {ω | ε i ω < -t} = P.real {ω | ε 0 ω < -t} := by
          simp only [Measure.real_def]
          rw [show {ω | ε i ω < -t} = ε i ⁻¹' Set.Iio (-t) from rfl,
            show {ω | ε 0 ω < -t} = ε 0 ⁻¹' Set.Iio (-t) from rfl,
            ← Measure.map_apply (hε_meas i) measurableSet_Iio,
            ← Measure.map_apply (hε_meas 0) measurableSet_Iio,
            (hlaw i).map_eq, (hlaw 0).map_eq]
        rw [hmap_eq]
        exact hneg_tail t ht0.le
      have hunion_i : P.real {ω | t < |ε i ω|} ≤
          P.real {ω | t < ε i ω} + P.real {ω | ε i ω < -t} :=
        (measureReal_mono hsub_i).trans (measureReal_union_le _ _)
      linarith
    calc P.real {ω | t < |M ω|}
        ≤ P.real (⋃ i ∈ s, {ω | t < |ε i ω|}) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ i ∈ s, P.real {ω | t < |ε i ω|} := measureReal_biUnion_finset_le s _
      _ ≤ ∑ _i ∈ s, Real.exp (-t) := Finset.sum_le_sum hsingle
      _ = (s.card : ℝ) * Real.exp (-t) := by simp

theorem integral_laplace_median_pow_eight_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ}
    (hε_meas : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hlaw : ∀ i, HasLaw (ε i) (TauCeti.Probability.laplaceMeasure 0 1) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℕ), s.Nonempty → ∀ (M : Ω → ℝ),
      Measurable M →
      (∀ ω, ∃ i ∈ s, M ω = ε i ω) →
      (∀ ω, 2 * (s.filter (fun i ↦ ε i ω < M ω)).card ≤ s.card) →
      (∀ ω, 2 * (s.filter (fun i ↦ M ω < ε i ω)).card ≤ s.card) →
      Integrable (fun ω ↦ M ω ^ 8) P ∧
        (s.card : ℝ) ^ 4 * ∫ ω, M ω ^ 8 ∂P ≤ C := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hint_abs8_μ : Integrable (fun y : ℝ ↦ |y| ^ 8) μ := by
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 8
  have hint_abs16_μ : Integrable (fun y : ℝ ↦ |y| ^ 16) μ := by
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 16
  set I16 : ℝ := ∫ y : ℝ, |y| ^ 16 ∂μ
  have hI16_nonneg : 0 ≤ I16 := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 16
  obtain ⟨F12, hF12_nn, hc12⟩ : ∃ F12 : ℝ, 0 ≤ F12 ∧
      ∀ m : ℕ, (m : ℝ) ^ 12 * Real.exp (-(m : ℝ) / 8) ≤ F12 := by
    refine ⟨((12 : ℕ).factorial : ℝ) * 8 ^ 12, by positivity, fun m ↦ ?_⟩
    have h := pow_mul_exp_neg_le (by positivity : (0 : ℝ) ≤ (m : ℝ) / 8) 12
    have hpow : ((m : ℝ) / 8) ^ 12 = (m : ℝ) ^ 12 / 8 ^ 12 := by ring
    rw [hpow, ← neg_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 ^ 12)] at h
    exact h
  obtain ⟨F5, hF5_nn, hc5⟩ : ∃ F5 : ℝ, 0 ≤ F5 ∧
      ∀ m : ℕ, (m : ℝ) ^ 5 * Real.exp (-(m : ℝ) / 2) ≤ F5 := by
    refine ⟨((5 : ℕ).factorial : ℝ) * 2 ^ 5, by positivity, fun m ↦ ?_⟩
    have h := pow_mul_exp_neg_le (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2) 5
    have hpow : ((m : ℝ) / 2) ^ 5 = (m : ℝ) ^ 5 / 2 ^ 5 := by ring
    rw [hpow, ← neg_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 5)] at h
    exact h
  set C : ℝ := 2 * (24 * 8 ^ 4) + 2 * F12 + (1 / 2 : ℝ) * F5 + (1 / 2 : ℝ) * I16 * F5
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun s hs M hM_meas hM_mem hM_lt hM_gt ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hm_pos : (0 : ℝ) < (s.card : ℝ) := lt_of_lt_of_le one_pos hm_ge1
  have hint_eps8 : ∀ i, Integrable (fun ω ↦ |ε i ω| ^ 8) P := fun i ↦ by
    have hmap : Integrable (fun y : ℝ ↦ |y| ^ 8) (P.map (ε i)) := by rwa [(hlaw i).map_eq]
    exact (integrable_map_measure (aestronglyMeasurable_id.norm.pow 8)
      (hε_meas i).aemeasurable).mp hmap
  have hint_eps16 : ∀ i, Integrable (fun ω ↦ |ε i ω| ^ 16) P := fun i ↦ by
    have hmap : Integrable (fun y : ℝ ↦ |y| ^ 16) (P.map (ε i)) := by rwa [(hlaw i).map_eq]
    exact (integrable_map_measure (aestronglyMeasurable_id.norm.pow 16)
      (hε_meas i).aemeasurable).mp hmap
  have hM8_eq : ∀ ω, M ω ^ 8 = |M ω| ^ 8 := fun ω ↦ by
    calc M ω ^ 8 = (M ω ^ 2) ^ 4 := by ring
      _ = (|M ω| ^ 2) ^ 4 := by rw [sq_abs]
      _ = |M ω| ^ 8 := by ring
  have hM16_eq : ∀ ω, M ω ^ 16 = |M ω| ^ 16 := fun ω ↦ by
    calc M ω ^ 16 = (M ω ^ 2) ^ 8 := by ring
      _ = (|M ω| ^ 2) ^ 8 := by rw [sq_abs]
      _ = |M ω| ^ 16 := by ring
  have hintM8 : Integrable (fun ω ↦ M ω ^ 8) P := by
    refine (integrable_finsetSum s fun i _ ↦ hint_eps8 i).mono'
      (hM_meas.pow_const 8).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hM8_eq ω]
    obtain ⟨j, hj, hEq⟩ := hM_mem ω
    rw [hEq]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (ε i ω)) 8) hj
  have hintM16 : Integrable (fun ω ↦ M ω ^ 16) P := by
    refine (integrable_finsetSum s fun i _ ↦ hint_eps16 i).mono'
      (hM_meas.pow_const 16).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hM16_eq ω]
    obtain ⟨j, hj, hEq⟩ := hM_mem ω
    rw [hEq]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (ε i ω)) 16) hj
  have hintM16_le : ∫ ω, M ω ^ 16 ∂P ≤ (s.card : ℝ) * I16 := by
    have hmono := integral_mono hintM16 (integrable_finsetSum s fun i _ ↦ hint_eps16 i) fun ω ↦ by
      rw [hM16_eq ω]
      obtain ⟨j, hj, hEq⟩ := hM_mem ω
      rw [hEq]
      exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (ε i ω)) 16) hj
    rw [integral_finsetSum s fun i _ ↦ hint_eps16 i] at hmono
    have hsum_eq : ∑ i ∈ s, ∫ ω, |ε i ω| ^ 16 ∂P = (s.card : ℝ) * I16 := by
      have hterm : ∀ i ∈ s, ∫ ω, |ε i ω| ^ 16 ∂P = I16 := fun i _ ↦ by
        have h1 : ∫ ω, |ε i ω| ^ 16 ∂P = ∫ y, |y| ^ 16 ∂(P.map (ε i)) :=
          (integral_map (hε_meas i).aemeasurable
            ((continuous_abs.pow 16).aestronglyMeasurable)).symm
        rw [h1, (hlaw i).map_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨htail_small, htail_mid, htail_large⟩ :=
    laplace_median_tail_bounds hε_meas hindep hlaw s hs M hM_mem hM_lt hM_gt
  let u : Ω → ℝ := fun ω ↦ if |M ω| ≤ 1 then |M ω| else 0
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hM_meas) measurable_const)
      (continuous_abs.measurable.comp hM_meas) measurable_const
  have hu_nonneg : ∀ ω, 0 ≤ u ω := fun ω ↦ by dsimp only [u]; split_ifs <;> positivity
  have hu_le_one : ∀ ω, u ω ≤ 1 := fun ω ↦ by dsimp only [u]; split_ifs with h <;> linarith
  have hu8_int : Integrable (fun ω ↦ u ω ^ 8) P := by
    refine Integrable.of_bound (hu_meas.pow_const 8).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hu_nonneg ω) 8)]
    exact pow_le_one₀ (hu_nonneg ω) (hu_le_one ω)
  have hu8_bound : ∫ ω, u ω ^ 8 ∂P ≤ 2 * (24 * 8 ^ 4) / (s.card : ℝ) ^ 4 := by
    have hlayer : ∫⁻ ω, ENNReal.ofReal (u ω ^ 8) ∂P =
        ENNReal.ofReal 8 * ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < u ω} * ENNReal.ofReal (t ^ 7) := by
      have h := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul P
        (Eventually.of_forall hu_nonneg) hu_meas.aemeasurable (by norm_num : (0 : ℝ) < 8)
      simpa [show (8 : ℝ) - 1 = 7 by norm_num] using h
    have hsplit_Ioi :
        (∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < u ω} * ENNReal.ofReal (t ^ 7)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, P {ω | t < u ω} * ENNReal.ofReal (t ^ 7) := by
      have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi (0 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
      rw [← hunion, lintegral_union measurableSet_Ioi hdisj]
      have hzero : ∫⁻ t in Set.Ioi (1 : ℝ), P {ω | t < u ω} * ENNReal.ofReal (t ^ 7) = 0 := by
        rw [← nonpos_iff_eq_zero]
        calc ∫⁻ t in Set.Ioi (1 : ℝ), P {ω | t < u ω} * ENNReal.ofReal (t ^ 7)
            ≤ ∫⁻ _t in Set.Ioi (1 : ℝ), (0 : ℝ≥0∞) := by
                refine setLIntegral_mono_ae
                  (aemeasurable_const (μ := volume.restrict (Set.Ioi (1 : ℝ))))
                  (Eventually.of_forall fun t (ht : t ∈ Set.Ioi (1 : ℝ)) ↦ ?_)
                have ht1 : 1 < t := ht
                have hempty : {ω | t < u ω} = ∅ :=
                  Set.eq_empty_of_forall_notMem fun ω hω ↦ by
                    simp only [Set.mem_ofPred_eq] at hω
                    linarith [hu_le_one ω]
                rw [hempty, measure_empty, zero_mul]
          _ = 0 := lintegral_zero
      rw [hzero, add_zero]
    let g : ℝ → ℝ := fun t ↦ 8 * t ^ 7 * (2 * Real.exp (-(s.card : ℝ) * t ^ 2 / 8))
    have hg_int : IntervalIntegrable g volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hg_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g t := fun t ⟨ht0, _⟩ ↦ by
      dsimp only [g]; positivity
    have hIoc_le :
        ENNReal.ofReal 8 * ∫⁻ t in Set.Ioc (0 : ℝ) 1, P {ω | t < u ω} * ENNReal.ofReal (t ^ 7) ≤
        ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal 8 * (P {ω | t < u ω} * ENNReal.ofReal (t ^ 7)) ≤
            ENNReal.ofReal (g t) := by
        intro t ⟨ht0, ht1⟩
        have hsub : {ω | t < u ω} ⊆ {ω | t < |M ω|} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, u] at hω ⊢
          split_ifs at hω with hle
          · exact hω
          · linarith
        have hP_le : P {ω | t < u ω} ≤
            ENNReal.ofReal (2 * Real.exp (-(s.card : ℝ) * t ^ 2 / 8)) := by
          have hreal := (measureReal_mono hsub).trans (htail_small t ht0 ht1)
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hreal
        have h1 : ENNReal.ofReal 8 * (P {ω | t < u ω} * ENNReal.ofReal (t ^ 7)) ≤
            ENNReal.ofReal 8 * (ENNReal.ofReal (2 * Real.exp (-(s.card : ℝ) * t ^ 2 / 8)) *
              ENNReal.ofReal (t ^ 7)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hP_le (zero_le : (0 : ℝ≥0∞) ≤ _))
            (zero_le : (0 : ℝ≥0∞) ≤ _)
        refine h1.trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [g]; ring
      have hmono : (∫⁻ t in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal 8 * (P {ω | t < u ω} * ENNReal.ofReal (t ^ 7))) ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (g t) :=
        setLIntegral_mono_ae (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
          (Eventually.of_forall hpt)
      have hofReal_int :
          (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (g t)) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact (ofReal_integral_eq_lintegral_ofReal hg_int.1
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hg_nonneg))).symm
      exact hmono.trans_eq hofReal_int
    have hofReal_u : ENNReal.ofReal (∫ ω, u ω ^ 8 ∂P) =
        ∫⁻ ω, ENNReal.ofReal (u ω ^ 8) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hu8_int
        (Eventually.of_forall fun ω ↦ pow_nonneg (hu_nonneg ω) 8)
    have hint_le_g : ∫ ω, u ω ^ 8 ∂P ≤ ∫ t in (0 : ℝ)..1, g t := by
      have hg_int_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, g t := by
        refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
        have ht0 : 0 ≤ t := ht.1
        dsimp only [g]
        positivity
      have h1 : ENNReal.ofReal (∫ ω, u ω ^ 8 ∂P) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) := by
        rw [hofReal_u, hlayer, hsplit_Ioi]
        exact hIoc_le
      exact (ENNReal.ofReal_le_ofReal_iff hg_int_nonneg).mp h1
    have hg_eq : (∫ t in (0 : ℝ)..1, g t) =
        2 * ∫ t in (0 : ℝ)..1, 8 * t ^ 7 * Real.exp (-((s.card : ℝ) / 8) * t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [g]; ring_nf
    have ha_pos : 0 < (s.card : ℝ) / 8 := by positivity
    have hftc : ∫ t in (0 : ℝ)..1, 8 * t ^ 7 * Real.exp (-((s.card : ℝ) / 8) * t ^ 2) ≤
        24 / ((s.card : ℝ) / 8) ^ 4 := by
      simpa [neg_div] using integral_pow_seven_mul_exp_neg_sq_le ha_pos
    have hpow_a : 24 / ((s.card : ℝ) / 8) ^ 4 = (24 * 8 ^ 4) / (s.card : ℝ) ^ 4 := by ring
    have h2g : (∫ t in (0 : ℝ)..1, g t) ≤ 2 * (24 * 8 ^ 4) / (s.card : ℝ) ^ 4 := by
      rw [hg_eq]
      calc 2 * ∫ t in (0 : ℝ)..1, 8 * t ^ 7 * Real.exp (-((s.card : ℝ) / 8) * t ^ 2)
          ≤ 2 * (24 / ((s.card : ℝ) / 8) ^ 4) := mul_le_mul_of_nonneg_left hftc zero_le_two
        _ = 2 * (24 * 8 ^ 4) / (s.card : ℝ) ^ 4 := by rw [hpow_a]; ring
    exact hint_le_g.trans h2g
  let S_mid : Set Ω := {ω | 1 < |M ω| ∧ |M ω| ≤ (s.card : ℝ)}
  let S_large : Set Ω := {ω | (s.card : ℝ) < |M ω|}
  have hS_mid_meas : MeasurableSet S_mid :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hM_meas)).inter
      (measurableSet_le (continuous_abs.measurable.comp hM_meas) measurable_const)
  have hS_large_meas : MeasurableSet S_large :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hM_meas)
  have hdecomp : ∀ ω, M ω ^ 8 =
      u ω ^ 8 + S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω +
        S_large.indicator (fun ω' ↦ M ω' ^ 8) ω := fun ω ↦ by
    by_cases h1 : |M ω| ≤ 1
    · have hm1 : ω ∉ S_mid := fun h ↦ not_lt_of_ge h1 h.1
      have hm2 : ω ∉ S_large := fun h ↦ not_lt_of_ge (h1.trans hm_ge1) h
      simp [u, h1, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, hM8_eq ω]
    · push Not at h1
      by_cases h2 : |M ω| ≤ (s.card : ℝ)
      · have hm1 : ω ∈ S_mid := ⟨h1, h2⟩
        have hm2 : ω ∉ S_large := fun h ↦ not_lt_of_ge h2 h
        simp [u, not_le_of_gt h1, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
      · push Not at h2
        have hm1 : ω ∉ S_mid := fun h ↦ not_lt_of_ge h.2 h2
        have hm2 : ω ∈ S_large := h2
        simp [u, not_le_of_gt h1, Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2]
  have hmid_int : Integrable (S_mid.indicator fun ω ↦ M ω ^ 8) P :=
    hintM8.indicator hS_mid_meas
  have hlarge_int : Integrable (S_large.indicator fun ω ↦ M ω ^ 8) P :=
    hintM8.indicator hS_large_meas
  have hmid_bound : ∫ ω, S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P ≤
      2 * F12 / (s.card : ℝ) ^ 4 := by
    have hpt : ∀ ω, S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω ≤
        S_mid.indicator (fun _ ↦ (s.card : ℝ) ^ 8) ω := fun ω ↦ by
      by_cases hω : ω ∈ S_mid
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hM8_eq ω]
        exact pow_le_pow_left₀ (abs_nonneg _) hω.2 8
      · simp [Set.indicator_of_notMem hω]
    have hmono := integral_mono hmid_int
      ((integrable_const ((s.card : ℝ) ^ 8)).indicator hS_mid_meas) hpt
    rw [integral_indicator_const _ hS_mid_meas, smul_eq_mul, mul_comm] at hmono
    have hP_mid : P.real S_mid ≤ 2 * Real.exp (-(s.card : ℝ) / 8) :=
      (measureReal_mono (fun ω (hω : ω ∈ S_mid) ↦ hω.1)).trans (htail_mid 1 le_rfl)
    calc ∫ ω, S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P
        ≤ (s.card : ℝ) ^ 8 * P.real S_mid := hmono
      _ ≤ (s.card : ℝ) ^ 8 * (2 * Real.exp (-(s.card : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hP_mid (pow_nonneg hm_pos.le 8)
      _ = 2 * ((s.card : ℝ) ^ 12 * Real.exp (-(s.card : ℝ) / 8)) / (s.card : ℝ) ^ 4 := by
          rw [eq_div_iff (pow_ne_zero 4 hm_pos.ne')]; ring
      _ ≤ 2 * F12 / (s.card : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hc12 s.card) zero_le_two) (pow_nonneg hm_pos.le 4)
  have hlarge_bound : ∫ ω, S_large.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P ≤
      ((1 / 2 : ℝ) * F5 + (1 / 2 : ℝ) * I16 * F5) / (s.card : ℝ) ^ 4 := by
    let a : ℝ := Real.exp ((s.card : ℝ) / 4)
    have ha_pos : 0 < a := Real.exp_pos _
    have ha2 : a ^ 2 = Real.exp ((s.card : ℝ) / 2) := by
      dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hainv2 : (a⁻¹) ^ 2 = Real.exp (-(s.card : ℝ) / 2) := by
      dsimp only [a]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    have hpt : ∀ ω, S_large.indicator (fun ω' ↦ M ω' ^ 8) ω ≤
        (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) * S_large.indicator (fun _ ↦ (1 : ℝ)) ω +
          (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16 := fun ω ↦ by
      have hamgm : M ω ^ 8 ≤
          (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) +
            (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16 := by
        have hsq : 0 ≤ (a - a⁻¹ * M ω ^ 8) ^ 2 := sq_nonneg _
        have hexp : (a - a⁻¹ * M ω ^ 8) ^ 2 =
            Real.exp ((s.card : ℝ) / 2) - 2 * M ω ^ 8 +
              Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16 := by
          have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
          calc (a - a⁻¹ * M ω ^ 8) ^ 2
              = a ^ 2 - 2 * (a * a⁻¹) * M ω ^ 8 + (a⁻¹) ^ 2 * (M ω ^ 8) ^ 2 := by ring
            _ = Real.exp ((s.card : ℝ) / 2) - 2 * M ω ^ 8 +
                  Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16 := by
                rw [ha2, haa, hainv2]; ring
        linarith
      by_cases hω : ω ∈ S_large
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one]
        exact hamgm
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, zero_add]
        positivity
    have hint1 : Integrable (fun ω ↦
        (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) * S_large.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hS_large_meas).const_mul _
    have hint2 : Integrable (fun ω ↦
        (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16) P :=
      hintM16.const_mul _
    have hmono : ∫ ω, S_large.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P ≤
        ∫ ω, ((1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) *
          S_large.indicator (fun _ ↦ (1 : ℝ)) ω +
        (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16) ∂P :=
      integral_mono hlarge_int (hint1.add hint2) hpt
    have hrhs : ∫ ω, ((1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) *
          S_large.indicator (fun _ ↦ (1 : ℝ)) ω +
        (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * M ω ^ 16) ∂P =
        (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) * P.real S_large +
          (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * ∫ ω, M ω ^ 16 ∂P := by
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        integral_indicator_const _ hS_large_meas, smul_eq_mul, mul_one]
    have hP_large : P.real S_large ≤ (s.card : ℝ) * Real.exp (-(s.card : ℝ)) :=
      htail_large (s.card : ℝ) hm_pos
    have hterm1 : (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) * P.real S_large ≤
        (1 / 2 : ℝ) * F5 / (s.card : ℝ) ^ 4 := by
      have hexp_prod : Real.exp ((s.card : ℝ) / 2) * Real.exp (-(s.card : ℝ)) =
          Real.exp (-(s.card : ℝ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) * P.real S_large
          ≤ (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) *
              ((s.card : ℝ) * Real.exp (-(s.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hP_large (by positivity)
        _ = (1 / 2 : ℝ) * ((s.card : ℝ) *
              (Real.exp ((s.card : ℝ) / 2) * Real.exp (-(s.card : ℝ)))) := by ring
        _ = (1 / 2 : ℝ) * ((s.card : ℝ) * Real.exp (-(s.card : ℝ) / 2)) := by
              rw [hexp_prod]
        _ = (1 / 2 : ℝ) * ((s.card : ℝ) ^ 5 * Real.exp (-(s.card : ℝ) / 2)) /
              (s.card : ℝ) ^ 4 := by
              rw [eq_div_iff (pow_ne_zero 4 hm_pos.ne')]; ring
        _ ≤ (1 / 2 : ℝ) * F5 / (s.card : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hc5 s.card) (by norm_num)) (pow_nonneg hm_pos.le 4)
    have hterm2 : (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * ∫ ω, M ω ^ 16 ∂P ≤
        (1 / 2 : ℝ) * I16 * F5 / (s.card : ℝ) ^ 4 := by
      calc (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * ∫ ω, M ω ^ 16 ∂P
          ≤ (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * ((s.card : ℝ) * I16) :=
              mul_le_mul_of_nonneg_left hintM16_le (by positivity)
        _ = (1 / 2 : ℝ) * I16 * ((s.card : ℝ) ^ 5 * Real.exp (-(s.card : ℝ) / 2)) /
              (s.card : ℝ) ^ 4 := by
              rw [eq_div_iff (pow_ne_zero 4 hm_pos.ne')]; ring
        _ ≤ (1 / 2 : ℝ) * I16 * F5 / (s.card : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hc5 s.card)
                  (mul_nonneg (by norm_num) hI16_nonneg))
                (pow_nonneg hm_pos.le 4)
    rw [hrhs] at hmono
    calc ∫ ω, S_large.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P
        ≤ (1 / 2 : ℝ) * Real.exp ((s.card : ℝ) / 2) * P.real S_large +
            (1 / 2 : ℝ) * Real.exp (-(s.card : ℝ) / 2) * ∫ ω, M ω ^ 16 ∂P := hmono
      _ ≤ (1 / 2 : ℝ) * F5 / (s.card : ℝ) ^ 4 +
            (1 / 2 : ℝ) * I16 * F5 / (s.card : ℝ) ^ 4 :=
              add_le_add hterm1 hterm2
      _ = ((1 / 2 : ℝ) * F5 + (1 / 2 : ℝ) * I16 * F5) / (s.card : ℝ) ^ 4 := by
              ring
  refine ⟨hintM8, ?_⟩
  have hint_eq : ∫ ω, M ω ^ 8 ∂P =
      (∫ ω, u ω ^ 8 ∂P) + (∫ ω, S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P) +
        (∫ ω, S_large.indicator (fun ω' ↦ M ω' ^ 8) ω ∂P) := by
    have hcongr : ∫ ω, M ω ^ 8 ∂P =
        ∫ ω, (u ω ^ 8 + S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω +
          S_large.indicator (fun ω' ↦ M ω' ^ 8) ω) ∂P :=
      integral_congr_ae (Eventually.of_forall hdecomp)
    have h1 := integral_add
      (f := fun ω ↦ u ω ^ 8 + S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω)
      (g := fun ω ↦ S_large.indicator (fun ω' ↦ M ω' ^ 8) ω)
      (hu8_int.add hmid_int) hlarge_int
    have h2 := integral_add
      (f := fun ω ↦ u ω ^ 8)
      (g := fun ω ↦ S_mid.indicator (fun ω' ↦ M ω' ^ 8) ω)
      hu8_int hmid_int
    rw [hcongr, h1, h2]
  have hsum_le : ∫ ω, M ω ^ 8 ∂P ≤ C / (s.card : ℝ) ^ 4 := by
    rw [hint_eq]
    have hadd := add_le_add (add_le_add hu8_bound hmid_bound) hlarge_bound
    have hdiv : 2 * (24 * 8 ^ 4) / (s.card : ℝ) ^ 4 +
        2 * F12 / (s.card : ℝ) ^ 4 +
        ((1 / 2 : ℝ) * F5 + (1 / 2 : ℝ) * I16 * F5) / (s.card : ℝ) ^ 4 =
        C / (s.card : ℝ) ^ 4 := by
      dsimp only [C]; ring
    linarith
  calc (s.card : ℝ) ^ 4 * ∫ ω, M ω ^ 8 ∂P
      ≤ (s.card : ℝ) ^ 4 * (C / (s.card : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hm_pos.le 4)
    _ = C := mul_div_cancel₀ C (pow_ne_zero 4 hm_pos.ne')

end Papers.arxiv_2210_03622
