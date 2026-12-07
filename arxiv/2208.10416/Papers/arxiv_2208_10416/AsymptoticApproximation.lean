module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416v1,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.WaveletTransform
public import Papers.arxiv_2208_10416.ProbabilityBounds
public import Papers.arxiv_2208_10416.SensingOperators
public import Papers.arxiv_2208_10416.BSplineFrame
public import Papers.arxiv_2208_10416.TVQuantizationAndCovering
public import Papers.arxiv_2208_10416.BSplineApproximation
public import Papers.arxiv_2208_10416.DiscreteRestoration

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Downsampled Spatial UEP and Periodized B-Spline MRA Two-Scale Telescoping

Downsampled 1D and 2D spatial Unitary Extension Principle (UEP) identities and the periodized
two-scale framelet telescoping identity relating scale-$m$ and scale-$(m+1)$ cardinal B-spline
quasi-affine expansions on $[0, 1)^2$ for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416v1`), proved
under standard Lean axioms.

## Main declarations

* `uep1D_downsampled_spatial`: $2 \sum_{\alpha=0}^r \sum_{k \in \mathbb{Z}}
  a_\alpha[p + 2k]\,a_\alpha[q + 2k] = \delta_{p, q}$ for any 1D UEP filter bank.
* `uep2D_bsplineMask2D_downsampled_spatial`: downsampled 2D spatial UEP identity for
  `bsplineMask2D n`.
* `mra_two_scale_bilinear_telescoping`: periodized MRA two-scale identity relating scale-$m$ and
  scale-$(m+1)$ scaling and wavelet framelet expansions for $m \ge J$.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Downsampled Spatial UEP Identity and Periodized MRA Telescoping -/

private lemma intervalIntegral_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (mem_insert_self i s)
    have hs_int : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      simpa [Finset.sum_fn] using IntervalIntegrable.sum s hs_int
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hsum_int, ih hs_int]

private lemma integral_exp_I_mul_int_pi (n : ℤ) :
    (∫ ξ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * ξ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [two_mul]
  · simp only [hn, ↓reduceIte]
    have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [integral_exp_mul_complex hc]
    have harg : Complex.I * (n : ℂ) * (Real.pi : ℂ) =
        Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma one_add_exp_I_pi_mul (m : ℤ) :
    (1 : ℂ) + Complex.exp (Complex.I * (m : ℂ) * Real.pi) =
      if 2 ∣ m then 2 else 0 := by
  have hpow : Complex.exp (Complex.I * (m : ℂ) * Real.pi) = (-1 : ℂ) ^ m := by
    rw [show Complex.I * (m : ℂ) * Real.pi = (m : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hpow]
  by_cases hm : 2 ∣ m
  · obtain ⟨k, rfl⟩ := hm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    norm_num
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, hk,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
    norm_num

/-- For any 1D UEP filter bank $\{\mathbf{a}_0, \dots, \mathbf{a}_r\}$, the downsampled spatial
autocorrelation satisfies $2 \sum_{\alpha=0}^r \sum_{k \in \mathbb{Z}}
\mathbf{a}_\alpha[p + 2k]\,\mathbf{a}_\alpha[q + 2k] = \delta_{p, q}$. -/
theorem uep1D_downsampled_spatial {r : ℕ} {a : Fin (r + 1) → Filter1D} (ha : IsUEP1D a)
    (p q : ℤ) :
    2 * ∑ α : Fin (r + 1), ∑' k : ℤ, a α (p + 2 * k) * a α (q + 2 * k) =
      if p = q then 1 else 0 := by
  classical
  let S : Finset ℤ := Finset.univ.biUnion fun α : Fin (r + 1) ↦ (a α).support
  let S_even : Finset ℤ := S.filter fun m ↦ 2 ∣ (m - q)
  let K : Finset ℤ := S_even.image fun m ↦ (m - q) / 2
  have hvanish : ∀ (α : Fin (r + 1)) (k : ℤ), k ∉ K → a α (p + 2 * k) * a α (q + 2 * k) = 0 := by
    intro α k hk
    have hqnot : q + 2 * k ∉ (a α).support := fun hmem ↦ hk <| Finset.mem_image.mpr
      ⟨q + 2 * k, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, hmem⟩, ⟨k, by omega⟩⟩, by omega⟩
    rw [Finsupp.notMem_support_iff.mp hqnot, mul_zero]
  have htsum_eq : ∀ α : Fin (r + 1),
      (∑' k : ℤ, a α (p + 2 * k) * a α (q + 2 * k)) =
        ∑ k ∈ K, a α (p + 2 * k) * a α (q + 2 * k) :=
    fun α ↦ (hasSum_sum_of_ne_finset_zero (hvanish α)).tsum_eq
  have hcomb_int :
      (∫ ξ in (-Real.pi)..Real.pi,
        (∑ α : Fin (r + 1), fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) ξ) +
          ∑ α : Fin (r + 1),
            fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) *
              Complex.exp (-Complex.I * (q : ℂ) * Real.pi)) *
          Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ)) =
      if p = q then (2 * Real.pi : ℂ) else 0 := by
    have hfun : (fun ξ : ℝ ↦
        (∑ α : Fin (r + 1), fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) ξ) +
          ∑ α : Fin (r + 1),
            fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) *
              Complex.exp (-Complex.I * (q : ℂ) * Real.pi)) *
          Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ)) =
        fun ξ : ℝ ↦ Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ) := by
      ext ξ
      have h1 : ∑ α : Fin (r + 1),
          fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) ξ) = 1 := by
        have hterm : ∀ α : Fin (r + 1),
            fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) ξ) =
              ((‖fourierSeries1D (a α) ξ‖ ^ 2 : ℝ) : ℂ) := fun α ↦ by
          change fourierSeries1D (a α) ξ * (starRingEnd ℂ) (fourierSeries1D (a α) ξ) = _
          rw [Complex.mul_conj', Complex.ofReal_pow]
        simp_rw [hterm, ← Complex.ofReal_sum, ha.sum_norm_sq ξ, Complex.ofReal_one]
      have h2 : ∑ α : Fin (r + 1),
          fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) *
            Complex.exp (-Complex.I * (q : ℂ) * Real.pi) = 0 := by
        rw [← Finset.sum_mul, ha.sum_mul_star_add_pi ξ, zero_mul]
      rw [h1, h2, add_zero, one_mul]
    rw [hfun]
    simpa [sub_eq_zero] using integral_exp_I_mul_int_pi (p - q)
  have hexpand : ∀ ξ : ℝ,
      (∑ α : Fin (r + 1), fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) ξ) +
        ∑ α : Fin (r + 1),
          fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) *
            Complex.exp (-Complex.I * (q : ℂ) * Real.pi)) *
        Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ) =
      ∑ α : Fin (r + 1), ∑ k₁ ∈ S, ∑ k₂ ∈ S,
        ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)) := by
    intro ξ
    have hf1 : ∀ α : Fin (r + 1), fourierSeries1D (a α) ξ =
        ∑ k₁ ∈ S, (a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁) := fun α ↦
      fourierSeries1D_eq_sum_of_support_subset (a α)
        (Finset.subset_biUnion_of_mem (fun x ↦ (a x).support) (Finset.mem_univ α)) ξ
    have hf2 : ∀ α : Fin (r + 1), star (fourierSeries1D (a α) ξ) =
        ∑ k₂ ∈ S, (a α k₂ : ℂ) * Complex.exp (Complex.I * ξ * k₂) := fun α ↦ by
      change (starRingEnd ℂ) (fourierSeries1D (a α) ξ) = _
      rw [hf1 α, map_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast]; ring
    have hf3 : ∀ α : Fin (r + 1), star (fourierSeries1D (a α) (ξ + Real.pi)) =
        ∑ k₂ ∈ S, (a α k₂ : ℂ) * Complex.exp (Complex.I * (ξ + Real.pi) * k₂) := fun α ↦ by
      change (starRingEnd ℂ) (fourierSeries1D (a α) (ξ + Real.pi)) = _
      rw [fourierSeries1D_eq_sum_of_support_subset (a α)
        (Finset.subset_biUnion_of_mem (fun x ↦ (a x).support) (Finset.mem_univ α)) (ξ + Real.pi),
        map_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_I, map_add, Complex.conj_ofReal, map_intCast,
        Complex.ofReal_add]
      ring
    simp only [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hf2 α, hf1 α, hf3 α]
    have hprod1 : (∑ k₁ ∈ S, (a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁)) *
        (∑ k₂ ∈ S, (a α k₂ : ℂ) * Complex.exp (Complex.I * ξ * k₂)) =
        ∑ k₁ ∈ S, ∑ k₂ ∈ S, ((a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁)) *
          ((a α k₂ : ℂ) * Complex.exp (Complex.I * ξ * k₂)) := Finset.sum_mul_sum _ _ _ _
    have hprod2 : (∑ k₁ ∈ S, (a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁)) *
        (∑ k₂ ∈ S, (a α k₂ : ℂ) * Complex.exp (Complex.I * (ξ + Real.pi) * k₂)) *
          Complex.exp (-Complex.I * (q : ℂ) * Real.pi) =
        ∑ k₁ ∈ S, ∑ k₂ ∈ S, ((a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁)) *
          ((a α k₂ : ℂ) * Complex.exp (Complex.I * (ξ + Real.pi) * k₂)) *
            Complex.exp (-Complex.I * (q : ℂ) * Real.pi) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_mul _ _ _
    rw [hprod1, hprod2, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have he1 : Complex.exp (-Complex.I * ξ * k₁) * Complex.exp (Complex.I * ξ * k₂) *
        Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ) =
        Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-Complex.I * ξ * k₁) * Complex.exp (Complex.I * (ξ + Real.pi) * k₂) *
        Complex.exp (-Complex.I * (q : ℂ) * Real.pi) *
        Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ) =
        Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi) *
          Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁)) *
          ((a α k₂ : ℂ) * Complex.exp (Complex.I * ξ * k₂)) *
          Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ) +
        ((a α k₁ : ℂ) * Complex.exp (-Complex.I * ξ * k₁)) *
          ((a α k₂ : ℂ) * Complex.exp (Complex.I * (ξ + Real.pi) * k₂)) *
          Complex.exp (-Complex.I * (q : ℂ) * Real.pi) *
          Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ)
        = ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
            (Complex.exp (-Complex.I * ξ * k₁) * Complex.exp (Complex.I * ξ * k₂) *
              Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ) +
            Complex.exp (-Complex.I * ξ * k₁) * Complex.exp (Complex.I * (ξ + Real.pi) * k₂) *
              Complex.exp (-Complex.I * (q : ℂ) * Real.pi) *
              Complex.exp (Complex.I * ((p - q : ℤ) : ℂ) * ξ)) := by ring
      _ = _ := by rw [he1, he2]; ring
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hexpand ξ] at hcomb_int
  have hcont_term : ∀ (α : Fin (r + 1)) (k₁ k₂ : ℤ), IntervalIntegrable (fun ξ : ℝ ↦
      ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
        ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
          Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)))
      volume (-Real.pi) Real.pi := fun α k₁ k₂ ↦
    (Continuous.const_mul
      (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      _).intervalIntegrable _ _
  have hswap1 :
      (∫ ξ in (-Real.pi)..Real.pi, ∑ α : Fin (r + 1), ∑ k₁ ∈ S, ∑ k₂ ∈ S,
        ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ))) =
      ∑ α : Fin (r + 1), ∫ ξ in (-Real.pi)..Real.pi, ∑ k₁ ∈ S, ∑ k₂ ∈ S,
        ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)) :=
    intervalIntegral_finset_sum_c Finset.univ
      (f := fun α ξ ↦ ∑ k₁ ∈ S, ∑ k₂ ∈ S, ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
        ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
          Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)))
      fun α _ ↦ by
        simpa [Finset.sum_fn] using IntervalIntegrable.sum S fun k₁ _ ↦
          by simpa [Finset.sum_fn] using IntervalIntegrable.sum S fun k₂ _ ↦ hcont_term α k₁ k₂
  rw [hswap1] at hcomb_int
  have halpha_int : ∀ α : Fin (r + 1),
      (∫ ξ in (-Real.pi)..Real.pi, ∑ k₁ ∈ S, ∑ k₂ ∈ S,
        ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ))) =
      (2 * Real.pi : ℂ) * (2 * ∑ k ∈ K, (a α (p + 2 * k) : ℂ) * (a α (q + 2 * k) : ℂ)) := by
    intro α
    rw [intervalIntegral_finset_sum_c S
      (f := fun k₁ ξ ↦ ∑ k₂ ∈ S, ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
        ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
          Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)))
      fun k₁ _ ↦ by
        simpa [Finset.sum_fn] using IntervalIntegrable.sum S fun k₂ _ ↦ hcont_term α k₁ k₂]
    have hinner_swap : ∀ k₁ ∈ S,
        (∫ ξ in (-Real.pi)..Real.pi, ∑ k₂ ∈ S, ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ))) =
        ∑ k₂ ∈ S, ∫ ξ in (-Real.pi)..Real.pi, ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)) :=
      fun k₁ _ ↦ intervalIntegral_finset_sum_c S
        (f := fun k₂ ξ ↦ ((a α k₁ : ℂ) * (a α k₂ : ℂ)) *
          ((1 + Complex.exp (Complex.I * ((k₂ - q : ℤ) : ℂ) * Real.pi)) *
            Complex.exp (Complex.I * ((p - q + k₂ - k₁ : ℤ) : ℂ) * ξ)))
        fun k₂ _ ↦ hcont_term α k₁ k₂
    rw [Finset.sum_congr rfl hinner_swap]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int_pi, one_add_exp_I_pi_mul]
    rw [Finset.sum_comm]
    have hinner_k2 : ∀ k₂ ∈ S,
        (∑ k₁ ∈ S, (a α k₁ : ℂ) * (a α k₂ : ℂ) *
          ((if 2 ∣ (k₂ - q) then (2 : ℂ) else 0) *
            (if p - q + k₂ - k₁ = 0 then (2 * Real.pi : ℂ) else 0))) =
        (2 * Real.pi : ℂ) *
          (if 2 ∣ (k₂ - q) then 2 * ((a α (p - q + k₂) : ℂ) * (a α k₂ : ℂ)) else 0) := by
      intro k₂ _
      have hsub_s : p - q + k₂ ∉ S → a α (p - q + k₂) = 0 := fun hnot ↦
        Finsupp.notMem_support_iff.mp fun hmem ↦
          hnot (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, hmem⟩)
      by_cases hdiv : 2 ∣ (k₂ - q)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv h,
          ite_eq_left_iff.mpr fun h ↦ absurd hdiv h]
        by_cases hmem : p - q + k₂ ∈ S
        · rw [Finset.sum_eq_single (p - q + k₂)
            (fun k₁ _ hk₁ ↦ by
              have hne : p - q + k₂ - k₁ ≠ 0 := by omega
              simp [hne])
            (fun h ↦ absurd hmem h)]
          simp; ring
        · rw [hsub_s hmem, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
          have hne : p - q + k₂ - k₁ ≠ 0 := fun heq ↦
            hmem (by rw [show p - q + k₂ = k₁ by omega]; exact hk₁)
          simp [hne]
      · simp [hdiv]
    rw [Finset.sum_congr rfl hinner_k2, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ (m - q) / 2)
      (fun m hm ↦ Finset.mem_image.mpr ⟨m, hm, rfl⟩)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        omega)
      (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        exact ⟨m, hm, rfl⟩)
      (fun m hm ↦ by
        have hd := (Finset.mem_filter.mp hm).2
        have hmq : q + 2 * ((m - q) / 2) = m := by omega
        have hmp : p + 2 * ((m - q) / 2) = p - q + m := by omega
        rw [hmq, hmp])
  simp_rw [halpha_int] at hcomb_int
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcomplex : 2 * ∑ α : Fin (r + 1), ∑ k ∈ K, (a α (p + 2 * k) : ℂ) * (a α (q + 2 * k) : ℂ) =
      if p = q then (1 : ℂ) else 0 := by
    have hmul : (2 * Real.pi : ℂ) *
        (2 * ∑ α : Fin (r + 1), ∑ k ∈ K, (a α (p + 2 * k) : ℂ) * (a α (q + 2 * k) : ℂ)) =
        (2 * Real.pi : ℂ) * (if p = q then (1 : ℂ) else 0) := by
      calc (2 * Real.pi : ℂ) *
          (2 * ∑ α : Fin (r + 1), ∑ k ∈ K, (a α (p + 2 * k) : ℂ) * (a α (q + 2 * k) : ℂ))
          = ∑ α : Fin (r + 1),
              (2 * Real.pi : ℂ) * (2 * ∑ k ∈ K, (a α (p + 2 * k) : ℂ) * (a α (q + 2 * k) : ℂ)) := by
            simp_rw [← mul_assoc, Finset.mul_sum]
        _ = if p = q then (2 * Real.pi : ℂ) else 0 := hcomb_int
        _ = (2 * Real.pi : ℂ) * (if p = q then (1 : ℂ) else 0) := by split_ifs <;> simp
    exact mul_left_cancel₀ h2pi hmul
  simp_rw [htsum_eq]
  apply Complex.ofReal_injective
  push_cast
  convert hcomplex using 1
  split_ifs <;> simp

/-- Downsampled 2D spatial UEP identity for `bsplineMask2D n` ($n \ge 1$):
$4 \sum_{\boldsymbol{\alpha} \in \{0, \dots, n\}^2} \sum_{\mathbf{k} \in \mathbb{Z}^2}
\mathbf{a}_{\boldsymbol{\alpha}}[\mathbf{p} + 2\mathbf{k}]\,
\mathbf{a}_{\boldsymbol{\alpha}}[\mathbf{q} + 2\mathbf{k}] = \delta_{\mathbf{p}, \mathbf{q}}$. -/
theorem uep2D_bsplineMask2D_downsampled_spatial {n : ℕ} (hn : 1 ≤ n) (p q : ℤ × ℤ) :
    4 * ∑ α : BandIdx n, ∑' k : ℤ × ℤ,
        bsplineMask2D n α (p.1 + 2 * k.1, p.2 + 2 * k.2) *
          bsplineMask2D n α (q.1 + 2 * k.1, q.2 + 2 * k.2) =
      if p = q then 1 else 0 := by
  classical
  have h1d := fun p' q' ↦ uep1D_downsampled_spatial (bsplineMask1D_isUEP1D hn) p' q'
  have hsum : ∀ (α : BandIdx n),
      (∑' k : ℤ × ℤ,
        bsplineMask2D n α (p.1 + 2 * k.1, p.2 + 2 * k.2) *
          bsplineMask2D n α (q.1 + 2 * k.1, q.2 + 2 * k.2)) =
      (∑' k₁ : ℤ, bsplineMask1D n α.1 (p.1 + 2 * k₁) * bsplineMask1D n α.1 (q.1 + 2 * k₁)) *
        (∑' k₂ : ℤ, bsplineMask1D n α.2 (p.2 + 2 * k₂) * bsplineMask1D n α.2 (q.2 + 2 * k₂)) := by
    intro α
    let S₁ : Finset ℤ := (bsplineMask1D n α.1).support.image fun m ↦ (m - q.1) / 2
    let S₂ : Finset ℤ := (bsplineMask1D n α.2).support.image fun m ↦ (m - q.2) / 2
    have hv1 : ∀ k₁ ∉ S₁, bsplineMask1D n α.1 (p.1 + 2 * k₁) *
        bsplineMask1D n α.1 (q.1 + 2 * k₁) = 0 := fun k₁ hk₁ ↦ by
      have hq : q.1 + 2 * k₁ ∉ (bsplineMask1D n α.1).support := fun hm ↦ hk₁ <|
        Finset.mem_image.mpr ⟨q.1 + 2 * k₁, hm, by omega⟩
      rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
    have hv2 : ∀ k₂ ∉ S₂, bsplineMask1D n α.2 (p.2 + 2 * k₂) *
        bsplineMask1D n α.2 (q.2 + 2 * k₂) = 0 := fun k₂ hk₂ ↦ by
      have hq : q.2 + 2 * k₂ ∉ (bsplineMask1D n α.2).support := fun hm ↦ hk₂ <|
        Finset.mem_image.mpr ⟨q.2 + 2 * k₂, hm, by omega⟩
      rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
    have hv12 : ∀ k : ℤ × ℤ, k ∉ S₁ ×ˢ S₂ →
        bsplineMask2D n α (p.1 + 2 * k.1, p.2 + 2 * k.2) *
          bsplineMask2D n α (q.1 + 2 * k.1, q.2 + 2 * k.2) = 0 := fun k hk ↦ by
      rw [Finset.mem_product, not_and_or] at hk
      rw [bsplineMask2D_apply, bsplineMask2D_apply]
      rcases hk with h1 | h2
      · have h0 := hv1 k.1 h1
        calc (bsplineMask1D n α.1 (p.1 + 2 * k.1) * bsplineMask1D n α.2 (p.2 + 2 * k.2)) *
              (bsplineMask1D n α.1 (q.1 + 2 * k.1) * bsplineMask1D n α.2 (q.2 + 2 * k.2))
            = (bsplineMask1D n α.1 (p.1 + 2 * k.1) * bsplineMask1D n α.1 (q.1 + 2 * k.1)) *
                (bsplineMask1D n α.2 (p.2 + 2 * k.2) * bsplineMask1D n α.2 (q.2 + 2 * k.2)) := by
              ring
          _ = 0 := by rw [h0, zero_mul]
      · have h0 := hv2 k.2 h2
        calc (bsplineMask1D n α.1 (p.1 + 2 * k.1) * bsplineMask1D n α.2 (p.2 + 2 * k.2)) *
              (bsplineMask1D n α.1 (q.1 + 2 * k.1) * bsplineMask1D n α.2 (q.2 + 2 * k.2))
            = (bsplineMask1D n α.1 (p.1 + 2 * k.1) * bsplineMask1D n α.1 (q.1 + 2 * k.1)) *
                (bsplineMask1D n α.2 (p.2 + 2 * k.2) * bsplineMask1D n α.2 (q.2 + 2 * k.2)) := by
              ring
          _ = 0 := by rw [h0, mul_zero]
    rw [(hasSum_sum_of_ne_finset_zero hv1).tsum_eq, (hasSum_sum_of_ne_finset_zero hv2).tsum_eq,
      (hasSum_sum_of_ne_finset_zero hv12).tsum_eq, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [bsplineMask2D_apply]; ring
  simp_rw [hsum, Fintype.sum_prod_type]
  rw [show 4 * ∑ α₁ : Fin (n + 1), ∑ α₂ : Fin (n + 1),
      (∑' k₁ : ℤ, bsplineMask1D n α₁ (p.1 + 2 * k₁) * bsplineMask1D n α₁ (q.1 + 2 * k₁)) *
        (∑' k₂ : ℤ, bsplineMask1D n α₂ (p.2 + 2 * k₂) * bsplineMask1D n α₂ (q.2 + 2 * k₂)) =
      (2 * ∑ α₁ : Fin (n + 1),
        ∑' k₁ : ℤ, bsplineMask1D n α₁ (p.1 + 2 * k₁) * bsplineMask1D n α₁ (q.1 + 2 * k₁)) *
      (2 * ∑ α₂ : Fin (n + 1),
        ∑' k₂ : ℤ, bsplineMask1D n α₂ (p.2 + 2 * k₂) * bsplineMask1D n α₂ (q.2 + 2 * k₂)) by
    rw [← Finset.sum_mul_sum]; ring]
  rw [h1d p.1 q.1, h1d p.2 q.2]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · simp [hpq, h1]
    · simp [hpq, h2]

private lemma qaFrameletPer_high_two_scale {n J : ℕ} (hn : 1 ≤ n) (α : BandIdx n)
    {m : ℕ} (hm : J ≤ m) (k : Grid (2 ^ m)) (x : ℝ × ℝ) :
    qaFrameletPer n J α (m : ℤ) (k.1.val, k.2.val) x = 2 * ∑ p : Grid (2 ^ (m + 1)),
      (∑' t : ℤ × ℤ, bsplineMask2D n α
        ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
         (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2)) *
        qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val) x := by
  classical
  have ha_pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℤ) + 1) := zpow_pos zero_lt_two _
  have hmJ : (J : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hm1J : (J : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : J ≤ m + 1)
  have hsh : qaShiftScale J (m : ℤ) = 2 := by
    rw [qaShiftScale_def, ite_eq_left_iff.mpr fun h ↦ absurd hmJ h]
  have hpre : qaScalePrefactor J (m : ℤ) = 2 * (2 : ℝ) ^ (m + 1) := by
    rw [qaScalePrefactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hmJ h, zpow_natCast, pow_succ]
    ring
  have hPhi_eq : ∀ p : Grid (2 ^ (m + 1)),
      qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val) x =
        (2 : ℝ) ^ (m + 1) *
          (bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.1.val : ℝ) x.1 *
           bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.2.val : ℝ) x.2) := fun p ↦ by
    rw [← periodizeUnit_cardinalBSpline2D_scale hn ha_pos (p.1.val, p.2.val) x,
      qaFrameletPer_apply, periodizeUnit_def, periodizeUnit_def, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [qaFramelet_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm1J h, framelet2D_zero hn,
      zpow_natCast]
    have hexp : (2 : ℝ) ^ ((m : ℤ) + 1) = (2 : ℝ) ^ (m + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [hexp]
    simp only [cardinalBSpline2D_apply, Int.cast_natCast]
  simp_rw [hPhi_eq]
  have hrhs_tsum : ∀ p : Grid (2 ^ (m + 1)),
      (∑' t : ℤ × ℤ, bsplineMask2D n α
        ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
         (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2)) *
        ((2 : ℝ) ^ (m + 1) *
          (bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.1.val : ℝ) x.1 *
           bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.2.val : ℝ) x.2)) =
      (2 : ℝ) ^ (m + 1) * ∑' t : ℤ × ℤ,
        bsplineMask2D n α
          ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
           (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
          (bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.1.val : ℝ) x.1 *
           bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.2.val : ℝ) x.2) := fun p ↦ by
    rw [mul_left_comm, ← tsum_mul_right]
  simp_rw [hrhs_tsum, ← Finset.mul_sum]
  rw [← mul_assoc, qaFrameletPer_eq_sum_bsplinePer1D hn α (m : ℤ), hsh, hpre, mul_assoc, mul_assoc]
  congr 1
  rw [show (2 : ℝ) ^ (m + 1) * ∑ p : Grid (2 ^ (m + 1)),
      ∑' t : ℤ × ℤ, bsplineMask2D n α
        ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
         (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
        (bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.1.val : ℝ) x.1 *
         bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.2.val : ℝ) x.2) =
      (2 : ℝ) ^ (m + 1) * ∑ p : Grid (2 ^ (m + 1)),
        ∑' t : ℤ × ℤ, bsplineMask2D n α
          ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
           (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
          (bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.1.val : ℝ) x.1 *
           bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.2.val : ℝ) x.2) from rfl]
  congr 1
  have hcast_exp : (2 : ℝ) ^ ((m : ℤ) + 1) = (2 : ℝ) ^ (m + 1) := by norm_cast
  have hbper_per : ∀ (c : ℝ) (z : ℤ),
      bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (c + (2 : ℝ) ^ (m + 1) * (z : ℝ)) =
        bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) c := fun c z ↦ by
    ext t
    rw [bsplinePer1D_apply, bsplinePer1D_apply, ← (Equiv.addLeft z).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    congr 1
    rw [hcast_exp]
    simp only [Equiv.coe_addLeft]
    push_cast; ring
  let bper2 : ℤ × ℤ → ℝ := fun r ↦
    bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (2 * (k.1.val : ℝ) + (r.1 : ℝ)) x.1 *
      bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (2 * (k.2.val : ℝ) + (r.2 : ℝ)) x.2
  have hbper2_per : ∀ (p : Grid (2 ^ (m + 1))) (t : ℤ × ℤ),
      bper2 ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
        (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) =
      bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.1.val : ℝ) x.1 *
        bsplinePer1D n ((2 : ℝ) ^ ((m : ℤ) + 1)) (p.2.val : ℝ) x.2 := fun p t ↦ by
    dsimp [bper2]
    have h1 : (2 : ℝ) * (k.1.val : ℝ) +
        (((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1 : ℤ) : ℝ) =
        (p.1.val : ℝ) + (2 : ℝ) ^ (m + 1) * (t.1 : ℝ) := by push_cast; ring
    have h2 : (2 : ℝ) * (k.2.val : ℝ) +
        (((p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2 : ℤ) : ℝ) =
        (p.2.val : ℝ) + (2 : ℝ) ^ (m + 1) * (t.2 : ℝ) := by push_cast; ring
    rw [h1, h2, hbper_per, hbper_per]
  let M : ℤ := ((2 ^ (m + 1) : ℕ) : ℤ)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_eq : (2 : ℤ) ^ (m + 1) = M := by simp [M]
  let e2D : Grid (2 ^ (m + 1)) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨p, t⟩ ↦
        ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + M * t.1,
         (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + M * t.2)
      invFun := fun r ↦
        ((⟨((r.1 + 2 * (k.1.val : ℤ)) % M).toNat, by
              have h0 := Int.emod_nonneg (r.1 + 2 * (k.1.val : ℤ)) hM_pos.ne'
              have hlt := Int.emod_lt_of_pos (r.1 + 2 * (k.1.val : ℤ)) hM_pos
              exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)⟩,
          ⟨((r.2 + 2 * (k.2.val : ℤ)) % M).toNat, by
              have h0 := Int.emod_nonneg (r.2 + 2 * (k.2.val : ℤ)) hM_pos.ne'
              have hlt := Int.emod_lt_of_pos (r.2 + 2 * (k.2.val : ℤ)) hM_pos
              exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)⟩),
         ((r.1 + 2 * (k.1.val : ℤ)) / M,
          (r.2 + 2 * (k.2.val : ℤ)) / M))
      left_inv := fun ⟨⟨p₁, p₂⟩, ⟨t₁, t₂⟩⟩ ↦ by
        have hp1_0 : 0 ≤ (p₁.val : ℤ) := Nat.cast_nonneg _
        have hp1_lt : (p₁.val : ℤ) < M := by dsimp [M]; exact_mod_cast p₁.isLt
        have hp2_0 : 0 ≤ (p₂.val : ℤ) := Nat.cast_nonneg _
        have hp2_lt : (p₂.val : ℤ) < M := by dsimp [M]; exact_mod_cast p₂.isLt
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · ext; dsimp
          rw [show (p₁.val : ℤ) - 2 * (k.1.val : ℤ) + M * t₁ +
              2 * (k.1.val : ℤ) = (p₁.val : ℤ) + M * t₁ by ring,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp1_0 hp1_lt, Int.toNat_natCast]
        · ext; dsimp
          rw [show (p₂.val : ℤ) - 2 * (k.2.val : ℤ) + M * t₂ +
              2 * (k.2.val : ℤ) = (p₂.val : ℤ) + M * t₂ by ring,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp2_0 hp2_lt, Int.toNat_natCast]
        · dsimp
          rw [show (p₁.val : ℤ) - 2 * (k.1.val : ℤ) + M * t₁ +
              2 * (k.1.val : ℤ) = (p₁.val : ℤ) + M * t₁ by ring,
            Int.add_mul_ediv_left _ _ hM_pos.ne', Int.ediv_eq_zero_of_lt hp1_0 hp1_lt, zero_add]
        · dsimp
          rw [show (p₂.val : ℤ) - 2 * (k.2.val : ℤ) + M * t₂ +
              2 * (k.2.val : ℤ) = (p₂.val : ℤ) + M * t₂ by ring,
            Int.add_mul_ediv_left _ _ hM_pos.ne', Int.ediv_eq_zero_of_lt hp2_0 hp2_lt, zero_add]
      right_inv := fun ⟨r₁, r₂⟩ ↦ by
        have hnn1 := Int.emod_nonneg (r₁ + 2 * (k.1.val : ℤ)) hM_pos.ne'
        have hnn2 := Int.emod_nonneg (r₂ + 2 * (k.2.val : ℤ)) hM_pos.ne'
        ext <;> dsimp
        · rw [Int.toNat_of_nonneg hnn1]
          linarith [Int.emod_add_mul_ediv (r₁ + 2 * (k.1.val : ℤ)) M]
        · rw [Int.toNat_of_nonneg hnn2]
          linarith [Int.emod_add_mul_ediv (r₂ + 2 * (k.2.val : ℤ)) M] }
  have hsum_fin : (∑ r ∈ (bsplineMask2D n α).support, bsplineMask2D n α r * bper2 r) =
      ∑' r : ℤ × ℤ, bsplineMask2D n α r * bper2 r :=
    ((hasSum_sum_of_ne_finset_zero fun r hr ↦ by
      rw [Finsupp.notMem_support_iff.mp hr, zero_mul]).tsum_eq).symm
  change (∑ r ∈ (bsplineMask2D n α).support, bsplineMask2D n α r * bper2 r) = _
  rw [hsum_fin]
  have hs_e2D : Summable fun q : Grid (2 ^ (m + 1)) × (ℤ × ℤ) ↦
      bsplineMask2D n α (e2D q) * bper2 (e2D q) := by
    change Summable ((fun r : ℤ × ℤ ↦ bsplineMask2D n α r * bper2 r) ∘ e2D)
    rw [e2D.summable_iff]
    refine summable_of_ne_finset_zero (s := (bsplineMask2D n α).support) fun r hr ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hr, zero_mul]
  rw [← e2D.tsum_eq, hs_e2D.tsum_prod' fun p ↦ ?_, tsum_fintype]
  · refine Finset.sum_congr rfl fun p _ ↦ tsum_congr fun t ↦ ?_
    dsimp only [e2D, Equiv.coe_fn_mk]
    rw [← hM_eq, hbper2_per p t]
  · refine summable_of_ne_finset_zero
        (s := (bsplineMask2D n α).support.preimage (fun t ↦ e2D (p, t))
          (fun t₁ _ t₂ _ h ↦ (Prod.ext_iff.mp (e2D.injective h)).2)) fun t ht ↦ ?_
    have hnot : e2D (p, t) ∉ (bsplineMask2D n α).support :=
      fun hm ↦ ht (Finset.mem_preimage.mpr hm)
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

private lemma integrable_finset_sum_r {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma integral_finset_sum_r {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs_int : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (mem_insert_self i s)) (integrable_finset_sum_r s hs_int), ih hs_int]

/-- Periodized tight-frame two-scale MRA telescoping identity: for every level $m \ge J$ and any
$g, h \in L_2(\Omega)$,
$\sum_{\mathbf{k} \in \mathrm{Grid}(2^m)} \sum_{\boldsymbol{\alpha}}
\langle g, \psi_{\boldsymbol{\alpha}, m, \mathbf{k}}^{\mathrm{per}} \rangle_{L_2(\Omega)}
\langle h, \psi_{\boldsymbol{\alpha}, m, \mathbf{k}}^{\mathrm{per}} \rangle_{L_2(\Omega)}
= \sum_{\mathbf{p} \in \mathrm{Grid}(2^{m+1})}
\langle g, \psi_{\mathbf{0}, m+1, \mathbf{p}}^{\mathrm{per}} \rangle_{L_2(\Omega)}
\langle h, \psi_{\mathbf{0}, m+1, \mathbf{p}}^{\mathrm{per}} \rangle_{L_2(\Omega)}$. -/
theorem mra_two_scale_bilinear_telescoping {n J : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : J ≤ m)
    {g h : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict unitSquare))
    (hh : MemLp h 2 (volume.restrict unitSquare)) :
    (∑ k : Grid (2 ^ m), ∑ α : BandIdx n,
      unitSquareL2Inner g (qaFrameletPer n J α (m : ℤ) (k.1.val, k.2.val)) *
        unitSquareL2Inner h (qaFrameletPer n J α (m : ℤ) (k.1.val, k.2.val))) =
      ∑ p : Grid (2 ^ (m + 1)),
        unitSquareL2Inner g (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
          unitSquareL2Inner h (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) := by
  classical
  let _ := isFiniteMeasure_restrict_unitSquare
  let C : BandIdx n → Grid (2 ^ m) → Grid (2 ^ (m + 1)) → ℝ := fun α k p ↦
    ∑' t : ℤ × ℤ, bsplineMask2D n α
      ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
       (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2)
  have hinner_expand : ∀ {u : ℝ × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict unitSquare))
      (α : BandIdx n) (k : Grid (2 ^ m)),
      unitSquareL2Inner u (qaFrameletPer n J α (m : ℤ) (k.1.val, k.2.val)) =
        2 * ∑ p : Grid (2 ^ (m + 1)), C α k p *
          unitSquareL2Inner u (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) := by
    intro u hu α k
    rw [unitSquareL2Inner_def]
    simp_rw [qaFrameletPer_high_two_scale hn α hm k, Finset.mul_sum]
    have hfun : (fun x : ℝ × ℝ ↦ ∑ p : Grid (2 ^ (m + 1)), u x * (2 * (C α k p *
        qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val) x))) =
        fun x : ℝ × ℝ ↦ ∑ p : Grid (2 ^ (m + 1)),
          (2 * C α k p) * (u x *
            qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val) x) := by
      ext x; refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfun, integral_finset_sum_r _ fun p _ ↦
      (integrable_mul_qaFrameletPer hn hu (0, 0) ((m + 1 : ℕ) : ℤ)
        (p.1.val, p.2.val)).const_mul (2 * C α k p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, unitSquareL2Inner_def]; ring
  have horth : ∀ p q : Grid (2 ^ (m + 1)),
      4 * ∑ k : Grid (2 ^ m), ∑ α : BandIdx n, C α k p * C α k q = if p = q then 1 else 0 := by
    intro p q
    let M₀ : ℤ := ((2 ^ m : ℕ) : ℤ)
    have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
    have hM₀_eq : (2 : ℤ) ^ m = M₀ := by simp [M₀]
    let e2D : Grid (2 ^ m) × (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := fun ⟨k, t⟩ ↦
          (M₀ * t.1 - (k.1.val : ℤ), M₀ * t.2 - (k.2.val : ℤ))
        invFun := fun s ↦
          ((⟨((-s.1) % M₀).toNat, by
                have h0 := Int.emod_nonneg (-s.1) hM₀_pos.ne'
                have hlt := Int.emod_lt_of_pos (-s.1) hM₀_pos
                exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)⟩,
            ⟨((-s.2) % M₀).toNat, by
                have h0 := Int.emod_nonneg (-s.2) hM₀_pos.ne'
                have hlt := Int.emod_lt_of_pos (-s.2) hM₀_pos
                exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)⟩),
           (-((-s.1) / M₀), -((-s.2) / M₀)))
        left_inv := fun ⟨⟨k₁, k₂⟩, ⟨t₁, t₂⟩⟩ ↦ by
          have hk1_0 : 0 ≤ (k₁.val : ℤ) := Nat.cast_nonneg _
          have hk2_0 : 0 ≤ (k₂.val : ℤ) := Nat.cast_nonneg _
          have hk1_lt : (k₁.val : ℤ) < M₀ := by dsimp [M₀]; exact_mod_cast k₁.isLt
          have hk2_lt : (k₂.val : ℤ) < M₀ := by dsimp [M₀]; exact_mod_cast k₂.isLt
          ext <;> dsimp
          · rw [show -(M₀ * t₁ - (k₁.val : ℤ)) =
                (k₁.val : ℤ) + M₀ * (-t₁) by ring,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk1_0 hk1_lt, Int.toNat_natCast]
          · rw [show -(M₀ * t₂ - (k₂.val : ℤ)) =
                (k₂.val : ℤ) + M₀ * (-t₂) by ring,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk2_0 hk2_lt, Int.toNat_natCast]
          · rw [show -(M₀ * t₁ - (k₁.val : ℤ)) =
                (k₁.val : ℤ) + M₀ * (-t₁) by ring,
              Int.add_mul_ediv_left _ _ hM₀_pos.ne', Int.ediv_eq_zero_of_lt hk1_0 hk1_lt, zero_add,
              neg_neg]
          · rw [show -(M₀ * t₂ - (k₂.val : ℤ)) =
                (k₂.val : ℤ) + M₀ * (-t₂) by ring,
              Int.add_mul_ediv_left _ _ hM₀_pos.ne', Int.ediv_eq_zero_of_lt hk2_0 hk2_lt, zero_add,
              neg_neg]
        right_inv := fun ⟨s₁, s₂⟩ ↦ by
          have hnn1 := Int.emod_nonneg (-s₁) hM₀_pos.ne'
          have hnn2 := Int.emod_nonneg (-s₂) hM₀_pos.ne'
          ext <;> dsimp
          · rw [Int.toNat_of_nonneg hnn1, mul_neg]
            linarith [Int.emod_add_mul_ediv (-s₁) M₀]
          · rw [Int.toNat_of_nonneg hnn2, mul_neg]
            linarith [Int.emod_add_mul_ediv (-s₂) M₀] }
    have hC_fin : ∀ (α : BandIdx n) (k : Grid (2 ^ m)) (r : Grid (2 ^ (m + 1))),
        let T : Finset (ℤ × ℤ) := (bsplineMask2D n α).support.preimage
          (fun t : ℤ × ℤ ↦ ((r.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
            (r.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2))
          fun t₁ _ t₂ _ h ↦ by
            have hp : (2 : ℤ) ^ (m + 1) ≠ 0 := by positivity
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (mul_left_cancel₀ hp (by linarith)) (mul_left_cancel₀ hp (by linarith))
        C α k r = ∑ t ∈ T, bsplineMask2D n α
          ((r.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
           (r.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) := fun α k r ↦
      (hasSum_sum_of_ne_finset_zero fun _ ht ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ ht (Finset.mem_preimage.mpr hm)).tsum_eq
    let K : Finset (ℤ × ℤ) :=
      ((Finset.univ : Finset (BandIdx n)).biUnion fun α ↦
        ((bsplineMask2D n α).support ×ˢ (bsplineMask2D n α).support)).image fun ⟨r₁, r₂⟩ ↦
          ((r₂.1 - (q.1.val : ℤ) - (r₁.1 - (p.1.val : ℤ))) / (2 : ℤ) ^ (m + 1),
           (r₂.2 - (q.2.val : ℤ) - (r₁.2 - (p.2.val : ℤ))) / (2 : ℤ) ^ (m + 1))
    let F : BandIdx n → Grid (2 ^ m) → ℤ × ℤ → ℤ × ℤ → ℝ := fun α k s t ↦
      bsplineMask2D n α
        ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
         (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
      bsplineMask2D n α
        ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.1 + s.1),
         (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.2 + s.2))
    have hF_vanish_s : ∀ (α : BandIdx n) (k : Grid (2 ^ m)) (s : ℤ × ℤ),
        s ∉ K → ∀ t : ℤ × ℤ, F α k s t = 0 := by
      intro α k s hs t
      by_cases h1 : ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
          (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) ∈
          (bsplineMask2D n α).support
      · by_cases h2 : ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.1 + s.1),
            (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.2 + s.2)) ∈
            (bsplineMask2D n α).support
        · exfalso; apply hs; rw [Finset.mem_image]
          refine ⟨(_, _), Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
            Finset.mem_product.mpr ⟨h1, h2⟩⟩, ?_⟩
          have hp : (2 : ℤ) ^ (m + 1) ≠ 0 := by positivity
          ext <;> dsimp
          · rw [show ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.1 + s.1)) -
                (q.1.val : ℤ) -
                (((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1) - (p.1.val : ℤ)) =
                s.1 * (2 : ℤ) ^ (m + 1) by ring, Int.mul_ediv_cancel _ hp]
          · rw [show ((q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.2 + s.2)) -
                (q.2.val : ℤ) -
                (((p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) - (p.2.val : ℤ)) =
                s.2 * (2 : ℤ) ^ (m + 1) by ring, Int.mul_ediv_cancel _ hp]
        · dsimp [F]; rw [Finsupp.notMem_support_iff.mp h2, mul_zero]
      · dsimp [F]; rw [Finsupp.notMem_support_iff.mp h1, zero_mul]
    have hinner_eq : ∀ (α : BandIdx n) (k : Grid (2 ^ m)),
        C α k p * C α k q = ∑ s ∈ K, ∑' t : ℤ × ℤ, F α k s t := fun α k ↦ by
      rw [hC_fin α k p, hC_fin α k q, Finset.sum_mul_sum]
      let T₁ := (bsplineMask2D n α).support.preimage
        (fun t : ℤ × ℤ ↦ ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
          (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2))
        fun t₁ _ t₂ _ h ↦ by
          have hp : (2 : ℤ) ^ (m + 1) ≠ 0 := by positivity
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (mul_left_cancel₀ hp (by linarith)) (mul_left_cancel₀ hp (by linarith))
      let T₂ := (bsplineMask2D n α).support.preimage
        (fun u : ℤ × ℤ ↦ ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.1,
          (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.2))
        fun u₁ _ u₂ _ h ↦ by
          have hp : (2 : ℤ) ^ (m + 1) ≠ 0 := by positivity
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (mul_left_cancel₀ hp (by linarith)) (mul_left_cancel₀ hp (by linarith))
      change (∑ t ∈ T₁, ∑ u ∈ T₂, _) = _
      have hrhs : ∀ s ∈ K, (∑' t : ℤ × ℤ, F α k s t) = ∑ t ∈ T₁, F α k s t := fun s _ ↦
        (hasSum_sum_of_ne_finset_zero fun t ht ↦ by
          dsimp [F]
          rw [Finsupp.notMem_support_iff.mp fun hm ↦ ht (Finset.mem_preimage.mpr hm),
            zero_mul]).tsum_eq
      have hsub_t2 : ∀ t ∈ T₁, ∀ u ∈ T₂, (u.1 - t.1, u.2 - t.2) ∈ K := fun t ht u hu ↦ by
        by_contra hnot
        have hz := hF_vanish_s α k (u.1 - t.1, u.2 - t.2) hnot t
        dsimp [F] at hz
        rw [show t.1 + (u.1 - t.1) = u.1 by ring, show t.2 + (u.2 - t.2) = u.2 by ring] at hz
        rcases mul_eq_zero.mp hz with h1 | h2
        · exact Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp ht) h1
        · exact Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp hu) h2
      have hsum_t2_eq : ∀ t ∈ T₁,
          (∑ u ∈ T₂,
            bsplineMask2D n α
              ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
               (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
            bsplineMask2D n α
              ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.1,
               (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.2)) =
          ∑ s ∈ K, F α k s t := fun t ht ↦ by
        let G₁ : Finset (ℤ × ℤ) := T₂.filter fun u ↦ F α k (u.1 - t.1, u.2 - t.2) t ≠ 0
        let G₂ : Finset (ℤ × ℤ) := K.filter fun s ↦ F α k s t ≠ 0
        have hF_u : ∀ u : ℤ × ℤ,
            bsplineMask2D n α
              ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
               (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
            bsplineMask2D n α
              ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.1,
               (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.2) =
            F α k (u.1 - t.1, u.2 - t.2) t := fun u ↦ by
          dsimp only [F]
          rw [show t.1 + (u.1 - t.1) = u.1 by ring, show t.2 + (u.2 - t.2) = u.2 by ring]
        have hL1 : (∑ u ∈ T₂,
            bsplineMask2D n α
              ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
               (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
            bsplineMask2D n α
              ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.1,
               (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.2)) =
            ∑ u ∈ T₂, F α k (u.1 - t.1, u.2 - t.2) t := Finset.sum_congr rfl fun u _ ↦ hF_u u
        have hL2 : (∑ u ∈ T₂, F α k (u.1 - t.1, u.2 - t.2) t) =
            ∑ u ∈ G₁, F α k (u.1 - t.1, u.2 - t.2) t := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot ↦ by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
        have hR : (∑ s ∈ K, F α k s t) = ∑ s ∈ G₂, F α k s t := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun s _ hnot ↦ by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
        rw [hL1, hL2, hR]
        refine Finset.sum_bij (fun u _ ↦ (u.1 - t.1, u.2 - t.2))
          (fun u hu ↦ by
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨hsub_t2 t ht u hu.1, hu.2⟩)
          (fun u₁ _ u₂ _ h ↦ by
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (by linarith) (by linarith))
          (fun s hs ↦ by
            rw [Finset.mem_filter] at hs
            have hne2 : bsplineMask2D n α
                ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.1 + s.1),
                 (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.2 + s.2)) ≠ 0 := by
              intro hz
              apply hs.2
              dsimp only [F]
              rw [hz, mul_zero]
            have hu2 : (t.1 + s.1, t.2 + s.2) ∈ T₂ :=
              Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr hne2)
            refine ⟨(t.1 + s.1, t.2 + s.2), Finset.mem_filter.mpr ⟨hu2, ?_⟩, by ext <;> ring⟩
            simpa only [add_sub_cancel_left] using hs.2)
          (fun _ _ ↦ rfl)
      calc ∑ t ∈ T₁, ∑ u ∈ T₂,
            bsplineMask2D n α
              ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
               (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2) *
            bsplineMask2D n α
              ((q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.1,
               (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * u.2)
          = ∑ t ∈ T₁, ∑ s ∈ K, F α k s t := Finset.sum_congr rfl hsum_t2_eq
        _ = ∑ s ∈ K, ∑ t ∈ T₁, F α k s t := Finset.sum_comm
        _ = ∑ s ∈ K, ∑' t : ℤ × ℤ, F α k s t := Finset.sum_congr rfl fun s hs ↦ (hrhs s hs).symm
    have hshift_eq : ∀ α : BandIdx n, ∀ s : ℤ × ℤ,
        (∑ k : Grid (2 ^ m), ∑' t : ℤ × ℤ, F α k s t) =
          ∑' r : ℤ × ℤ, bsplineMask2D n α
            ((p.1.val : ℤ) + 2 * r.1, (p.2.val : ℤ) + 2 * r.2) *
          bsplineMask2D n α
            (((q.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.1) + 2 * r.1,
             ((q.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.2) + 2 * r.2) := by
      intro α s
      let g' : ℤ × ℤ → ℝ := fun r ↦
        bsplineMask2D n α ((p.1.val : ℤ) + 2 * r.1, (p.2.val : ℤ) + 2 * r.2) *
          bsplineMask2D n α
            (((q.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.1) + 2 * r.1,
             ((q.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.2) + 2 * r.2)
      have hF_g : ∀ (k : Grid (2 ^ m)) (t : ℤ × ℤ), F α k s t = g' (e2D (k, t)) := fun k t ↦ by
        dsimp [F, g', e2D]
        have h2pow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := pow_succ' 2 m
        have hp1 : (p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1 =
            (p.1.val : ℤ) + 2 * (M₀ * t.1 - (k.1.val : ℤ)) := by
          rw [h2pow, hM₀_eq]; ring
        have hp2 : (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2 =
            (p.2.val : ℤ) + 2 * (M₀ * t.2 - (k.2.val : ℤ)) := by
          rw [h2pow, hM₀_eq]; ring
        have hq1 : (q.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.1 + s.1) =
            ((q.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.1) + 2 * (M₀ * t.1 - (k.1.val : ℤ)) := by
          rw [h2pow, hM₀_eq]; ring
        have hq2 : (q.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * (t.2 + s.2) =
            ((q.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.2) + 2 * (M₀ * t.2 - (k.2.val : ℤ)) := by
          rw [h2pow, hM₀_eq]; ring
        rw [hp1, hp2, hq1, hq2]
      have hs_g' : Summable g' := by
        refine summable_of_ne_finset_zero (s := (bsplineMask2D n α).support.preimage
          (fun r : ℤ × ℤ ↦ ((p.1.val : ℤ) + 2 * r.1, (p.2.val : ℤ) + 2 * r.2))
          fun r₁ _ r₂ _ h ↦ by
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (by omega) (by omega)) fun r hr ↦ ?_
        dsimp [g']
        rw [Finsupp.notMem_support_iff.mp fun hm ↦ hr (Finset.mem_preimage.mpr hm), zero_mul]
      have hs_e2D : Summable fun kt : Grid (2 ^ m) × (ℤ × ℤ) ↦ F α kt.1 s kt.2 := by
        simp_rw [hF_g]
        exact e2D.summable_iff.mpr hs_g'
      have hts := e2D.tsum_eq g'
      have hsplit := hs_e2D.tsum_prod' fun k ↦ summable_of_ne_finset_zero
        (s := (bsplineMask2D n α).support.preimage
          (fun t : ℤ × ℤ ↦ ((p.1.val : ℤ) - 2 * (k.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.1,
            (p.2.val : ℤ) - 2 * (k.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * t.2))
          fun t₁ _ t₂ _ h ↦ by
            have hp : (2 : ℤ) ^ (m + 1) ≠ 0 := by positivity
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (mul_left_cancel₀ hp (by linarith)) (mul_left_cancel₀ hp (by linarith)))
        fun t ht ↦ by
          dsimp [F]
          rw [Finsupp.notMem_support_iff.mp fun hm ↦ ht (Finset.mem_preimage.mpr hm), zero_mul]
      calc (∑ k : Grid (2 ^ m), ∑' t : ℤ × ℤ, F α k s t)
          = ∑' k : Grid (2 ^ m), ∑' t : ℤ × ℤ, F α k s t := (tsum_fintype _).symm
        _ = ∑' kt : Grid (2 ^ m) × (ℤ × ℤ), F α kt.1 s kt.2 := hsplit.symm
        _ = ∑' kt : Grid (2 ^ m) × (ℤ × ℤ), g' (e2D kt) := tsum_congr fun kt ↦ hF_g kt.1 kt.2
        _ = ∑' r : ℤ × ℤ, g' r := hts
    simp_rw [hinner_eq]
    have hrearr : (∑ k : Grid (2 ^ m), ∑ α : BandIdx n, ∑ s ∈ K, ∑' t : ℤ × ℤ, F α k s t) =
        ∑ s ∈ K, ∑ α : BandIdx n, ∑ k : Grid (2 ^ m), ∑' t : ℤ × ℤ, F α k s t := by
      rw [show (∑ k : Grid (2 ^ m), ∑ α : BandIdx n, ∑ s ∈ K, ∑' t : ℤ × ℤ, F α k s t) =
          ∑ k : Grid (2 ^ m), ∑ s ∈ K, ∑ α : BandIdx n, ∑' t : ℤ × ℤ, F α k s t from
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    rw [hrearr]
    have hsum_step : ∀ s ∈ K,
        4 * ∑ α : BandIdx n, ∑ k : Grid (2 ^ m), ∑' t : ℤ × ℤ, F α k s t =
          if (p.1.val : ℤ) = (q.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.1 ∧
            (p.2.val : ℤ) = (q.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.2 then 1 else 0 := by
      intro s _
      simp_rw [hshift_eq]
      simpa [Prod.ext_iff] using uep2D_bsplineMask2D_downsampled_spatial hn
        (p.1.val, p.2.val) ((q.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.1,
          (q.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.2)
    rw [Finset.mul_sum, Finset.sum_congr rfl hsum_step]
    have hcond_iff : ∀ s : ℤ × ℤ,
        ((p.1.val : ℤ) = (q.1.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.1 ∧
         (p.2.val : ℤ) = (q.2.val : ℤ) + (2 : ℤ) ^ (m + 1) * s.2) ↔
          p = q ∧ s = (0, 0) := fun s ↦ by
      have hp1_0 : 0 ≤ (p.1.val : ℤ) := Nat.cast_nonneg _
      have hp2_0 : 0 ≤ (p.2.val : ℤ) := Nat.cast_nonneg _
      have hq1_0 : 0 ≤ (q.1.val : ℤ) := Nat.cast_nonneg _
      have hq2_0 : 0 ≤ (q.2.val : ℤ) := Nat.cast_nonneg _
      have hp1_lt : (p.1.val : ℤ) < (2 : ℤ) ^ (m + 1) := by exact_mod_cast p.1.isLt
      have hp2_lt : (p.2.val : ℤ) < (2 : ℤ) ^ (m + 1) := by exact_mod_cast p.2.isLt
      have hq1_lt : (q.1.val : ℤ) < (2 : ℤ) ^ (m + 1) := by exact_mod_cast q.1.isLt
      have hq2_lt : (q.2.val : ℤ) < (2 : ℤ) ^ (m + 1) := by exact_mod_cast q.2.isLt
      constructor
      · rintro ⟨h1, h2⟩
        have hs1 : s.1 = 0 := by nlinarith
        have hs2 : s.2 = 0 := by nlinarith
        have hpq1 : p.1 = q.1 :=
          Fin.ext (Int.ofNat.inj (by rw [hs1, mul_zero, add_zero] at h1; exact h1))
        have hpq2 : p.2 = q.2 :=
          Fin.ext (Int.ofNat.inj (by rw [hs2, mul_zero, add_zero] at h2; exact h2))
        exact ⟨Prod.ext hpq1 hpq2, Prod.ext hs1 hs2⟩
      · rintro ⟨rfl, rfl⟩; simp
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte]
      have h00_mem : (0, 0) ∈ K := by
        obtain ⟨r0, hr0⟩ : ∃ r0 : ℤ × ℤ, r0 ∈ (bsplineMask2D n (0, 0)).support := by
          by_contra hnot
          have h0 : bsplineMask2D n (0, 0) = 0 := by
            ext x; by_contra hx; exact hnot ⟨x, Finsupp.mem_support_iff.mpr hx⟩
          have h1 := filter2DL1Norm_bsplineMask2D_zero n
          rw [h0, filter2DL1Norm_def, Finsupp.support_zero, Finset.sum_empty] at h1
          norm_num at h1
        rw [Finset.mem_image]
        refine ⟨(r0, r0), Finset.mem_biUnion.mpr ⟨(0, 0), Finset.mem_univ _,
          Finset.mem_product.mpr ⟨hr0, hr0⟩⟩, ?_⟩
        ext <;> simp
      rw [Finset.sum_eq_single (0, 0)
        (fun s _ hs ↦ by
          have hc := hcond_iff s
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (hc.mp h).2 hs])
        (fun h ↦ absurd h00_mem h)]
      simp
    · simp only [hpq, ↓reduceIte]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hcond_iff s).mp h).1 hpq]
  simp_rw [hinner_expand hg, hinner_expand hh]
  calc ∑ k : Grid (2 ^ m), ∑ α : BandIdx n,
        (2 * ∑ p : Grid (2 ^ (m + 1)), C α k p *
          unitSquareL2Inner g (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val))) *
        (2 * ∑ q : Grid (2 ^ (m + 1)), C α k q *
          unitSquareL2Inner h (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val)))
      = ∑ p : Grid (2 ^ (m + 1)), ∑ q : Grid (2 ^ (m + 1)),
          (4 * ∑ k : Grid (2 ^ m), ∑ α : BandIdx n, C α k p * C α k q) *
            (unitSquareL2Inner g
              (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
             unitSquareL2Inner h
              (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val))) := by
        simp_rw [show ∀ (k : Grid (2 ^ m)) (α : BandIdx n),
            (2 * ∑ p : Grid (2 ^ (m + 1)), C α k p *
              unitSquareL2Inner g
                (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val))) *
            (2 * ∑ q : Grid (2 ^ (m + 1)), C α k q *
              unitSquareL2Inner h
                (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val))) =
            ∑ p : Grid (2 ^ (m + 1)), ∑ q : Grid (2 ^ (m + 1)),
              (4 * (C α k p * C α k q)) *
                (unitSquareL2Inner g
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
                 unitSquareL2Inner h
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val))) from
          fun k α ↦ by
            rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (α : BandIdx n) p ↦ ∑ q : Grid (2 ^ (m + 1)), _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (α : BandIdx n) q ↦ _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        calc ∑ k : Grid (2 ^ m), ∑ α : BandIdx n,
              (4 * (C α k p * C α k q)) *
                (unitSquareL2Inner g
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
                 unitSquareL2Inner h
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val)))
            = (∑ k : Grid (2 ^ m), ∑ α : BandIdx n, 4 * (C α k p * C α k q)) *
                (unitSquareL2Inner g
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
                 unitSquareL2Inner h
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val))) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
          _ = (4 * ∑ k : Grid (2 ^ m), ∑ α : BandIdx n, C α k p * C α k q) *
                (unitSquareL2Inner g
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
                 unitSquareL2Inner h
                  (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (q.1.val, q.2.val))) := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ = ∑ p : Grid (2 ^ (m + 1)),
          unitSquareL2Inner g (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
            unitSquareL2Inner h
              (qaFrameletPer n J (0, 0) ((m + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [horth p]
        rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Ne.symm hqp])
          (fun h ↦ absurd (Finset.mem_univ p) h)]
        simp

end Papers.arxiv_2208_10416
