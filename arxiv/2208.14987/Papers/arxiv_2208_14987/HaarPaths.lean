module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_14987.GaussianIsonormal
public import Papers.arxiv_2208_14987.HaarBasis

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Haar Antiderivatives and Full-Measure Good Haar Path Domain

Constructs oriented Haar antiderivatives $\int_0^y \psi_{\mathrm{idx}}(u)\,\mathrm{d}u$ and the
measurable, Cameron–Martin shift-invariant full-measure subspace `GoodHaarDomain ⊆ ℕ → ℝ`
supporting the Lévy–Ciesielski two-sided Brownian path construction in `HaarWiener.lean`.

## Main declarations

* `haarAntideriv`, `haarAntideriv_eq_inner`, `continuous_haarAntideriv`,
  `abs_haarAntideriv_wavelet_le`: oriented Haar antiderivatives, support characterizations, and
  uniform level bounds.
* `scalingPrefixSum`, `negScalingPrefixSum`, `GoodHaarPath`, `GoodHaarDomain`,
  `measurableSet_goodHaarPath`, `goodHaarPath_zero`, `goodHaarPath_single`, `goodHaarPath_shift`,
  `goodHaarPath_ae`: Borel–Cantelli full-measure path space invariant under Cameron–Martin shifts.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Sections `1–2`: Haar-coordinate domain for continuous, shift-covariant two-sided Brownian
    motion supporting the non-vacuity witness `exists_isSheGreenKernel_nontrivial` in
    `WienerNonVacuity.lean`.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Haar Antiderivatives, Support Properties, and Dyadic Level Bounds -/

section HaarAntiderivatives

/-- Oriented antiderivative $\int_0^y \psi_{\mathrm{idx}}(u)\,\mathrm{d}u$ of a Haar basis
function. -/
noncomputable def haarAntideriv (idx : HaarIndex) (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, haarFun idx u

/-- Definitional expansion of `haarAntideriv`. -/
lemma haarAntideriv_def (idx : HaarIndex) (y : ℝ) :
    haarAntideriv idx y = ∫ u in (0 : ℝ)..y, haarFun idx u := by
  unfold haarAntideriv; rfl

/-- `haarAntideriv idx` vanishes at `0`. -/
@[simp] lemma haarAntideriv_zero (idx : HaarIndex) : haarAntideriv idx 0 = 0 := by
  simp [haarAntideriv]

private lemma integrable_haarFun (idx : HaarIndex) : Integrable (haarFun idx) volume := by
  cases idx with
  | scaling k =>
    have hfun : haarFun (.scaling k) =
        (Set.Ioc (k : ℝ) (k + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) :=
      funext fun u ↦ haarFun_scaling k u
    rw [hfun]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  | wavelet k j m =>
    have h1 : Integrable
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    have h2 : Integrable
        ((Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    have hfun : haarFun (.wavelet k j m) = fun u : ℝ ↦ (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u -
          (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u) :=
      funext fun u ↦ haarFun_wavelet k j m u
    rw [hfun]
    exact (h1.sub h2).const_mul ((2 : ℝ) ^ ((j : ℝ) / 2))

private lemma intervalIntegrable_haarFun (idx : HaarIndex) (a b : ℝ) :
    IntervalIntegrable (haarFun idx) volume a b :=
  (integrable_haarFun idx).intervalIntegrable

/-- Continuity of `haarAntideriv idx` on $\mathbb{R}$. -/
lemma continuous_haarAntideriv (idx : HaarIndex) : Continuous (haarAntideriv idx) :=
  intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_haarFun idx a b) 0

/-- `haarAntideriv idx y` equals the $L^2(\mathbb{R})$ inner product of the basis element
`haarHilbertBasis (haarEquiv.symm idx)` with `signedIndicatorLp y`. -/
theorem haarAntideriv_eq_inner (idx : HaarIndex) (y : ℝ) :
    haarAntideriv idx y =
      inner ℝ (haarHilbertBasis (haarEquiv.symm idx)) (signedIndicatorLp y) := by
  rw [haarHilbertBasis_apply, Equiv.apply_symm_apply, MeasureTheory.L2.inner_def]
  have hcongr : (fun u : ℝ ↦ inner ℝ (haarLp idx u) (signedIndicatorLp y u)) =ᵐ[volume]
      fun u : ℝ ↦ haarFun idx u * signedIndicator y u := by
    filter_upwards [coeFn_haarLp idx, coeFn_signedIndicatorLp y] with u hu₁ hu₂
    rw [hu₁, hu₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, integral_signedIndicator_mul_eq_intervalIntegral, haarAntideriv_def]

private lemma haarFun_wavelet_eq_zero_of_notMem {k : ℤ} {j : ℕ} {m : Fin (2 ^ j)} {u : ℝ}
    (hu : u ∉ Set.Ioc (dyadicLeft k j m) (dyadicRight k j m)) :
    haarFun (.wavelet k j m) u = 0 := by
  have h1 : u ∉ Set.Ioc (dyadicLeft k j m) (dyadicMid k j m) := fun h ↦
    hu (Set.Ioc_subset_Ioc_right (dyadicMid_lt_dyadicRight k j m).le h)
  have h2 : u ∉ Set.Ioc (dyadicMid k j m) (dyadicRight k j m) := fun h ↦
    hu (Set.Ioc_subset_Ioc_left (dyadicLeft_lt_dyadicMid k j m).le h)
  simp [haarFun_wavelet, h1, h2]

private lemma abs_haarFun_wavelet_le (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) (u : ℝ) :
    |haarFun (.wavelet k j m) u| ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by
  have hdisj : Disjoint (Set.Ioc (dyadicLeft k j m) (dyadicMid k j m))
      (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hdiff : |(Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u -
      (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u| ≤
      1 := by
    by_cases h1 : u ∈ Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)
    · have h2 : u ∉ Set.Ioc (dyadicMid k j m) (dyadicRight k j m) :=
        Set.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · by_cases h2 : u ∈ Set.Ioc (dyadicMid k j m) (dyadicRight k j m)
      · simp [h1, h2]
      · simp [h1, h2]
  rw [haarFun_wavelet, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hdiff

private lemma integral_haarFun_wavelet (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) :
    (∫ u : ℝ, haarFun (.wavelet k j m) u) = 0 := by
  have h1 : Integrable
      ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable
      ((Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hpi : (fun u : ℝ ↦ haarFun (.wavelet k j m) u) =
      fun u : ℝ ↦ (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((Set.Ioc (dyadicLeft k j m) (dyadicMid k j m)).indicator (fun _ ↦ (1 : ℝ)) u -
          (Set.Ioc (dyadicMid k j m) (dyadicRight k j m)).indicator (fun _ ↦ (1 : ℝ)) u) :=
    funext fun u ↦ haarFun_wavelet k j m u
  rw [hpi, integral_const_mul, integral_sub h1 h2,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicLeft_lt_dyadicMid k j m).le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicMid_lt_dyadicRight k j m).le)]
  rw [dyadicLeft_def, dyadicMid_def, dyadicRight_def]
  ring

private lemma haarAntideriv_wavelet_eq_zero_of_le_left (k : ℤ) (j : ℕ) (m : Fin (2 ^ j))
    {y : ℝ} (hy : y ≤ dyadicLeft k j m) :
    haarAntideriv (.wavelet k j m) y = 0 := by
  rw [haarAntideriv_def]
  by_cases hk : 0 ≤ k
  · have hdl : (0 : ℝ) ≤ dyadicLeft k j m :=
      (by exact_mod_cast hk : (0 : ℝ) ≤ (k : ℝ)).trans (int_le_dyadicLeft k j m)
    rcases le_total 0 y with hy0 | hy0
    · rw [intervalIntegral.integral_of_le hy0]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        haarFun_wavelet_eq_zero_of_notMem fun hmem ↦ ?_
      linarith [hu.2, hmem.1]
    · rw [intervalIntegral.integral_of_ge hy0, neg_eq_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        haarFun_wavelet_eq_zero_of_notMem fun hmem ↦ ?_
      linarith [hu.2, hmem.1, hdl]
  · have hk_le : k + 1 ≤ 0 := by omega
    have hdr : dyadicRight k j m ≤ 0 :=
      (dyadicRight_le_int_add_one k j m).trans (by exact_mod_cast hk_le)
    have hyle : y ≤ 0 := hy.trans ((dyadicLeft_lt_dyadicRight k j m).le.trans hdr)
    rw [intervalIntegral.integral_of_ge hyle]
    have hsub : Set.Ioc (dyadicLeft k j m) (dyadicRight k j m) ⊆ Set.Ioc y 0 :=
      Set.Ioc_subset_Ioc hy hdr
    have hind : (Set.Ioc y 0).indicator (haarFun (.wavelet k j m)) = haarFun (.wavelet k j m) := by
      ext u
      by_cases hu : u ∈ Set.Ioc (dyadicLeft k j m) (dyadicRight k j m)
      · exact Set.indicator_of_mem (hsub hu) _
      · rw [haarFun_wavelet_eq_zero_of_notMem hu, Set.indicator_apply_eq_zero]
        intro _; exact haarFun_wavelet_eq_zero_of_notMem hu
    rw [← integral_indicator measurableSet_Ioc, hind, integral_haarFun_wavelet, neg_zero]

private lemma haarAntideriv_wavelet_eq_zero_of_right_le (k : ℤ) (j : ℕ) (m : Fin (2 ^ j))
    {y : ℝ} (hy : dyadicRight k j m ≤ y) :
    haarAntideriv (.wavelet k j m) y = 0 := by
  rw [haarAntideriv_def]
  by_cases hk : 0 ≤ k
  · have hdl : (0 : ℝ) ≤ dyadicLeft k j m :=
      (by exact_mod_cast hk : (0 : ℝ) ≤ (k : ℝ)).trans (int_le_dyadicLeft k j m)
    have hy0 : 0 ≤ y := hdl.trans ((dyadicLeft_lt_dyadicRight k j m).le.trans hy)
    rw [intervalIntegral.integral_of_le hy0]
    have hsub : Set.Ioc (dyadicLeft k j m) (dyadicRight k j m) ⊆ Set.Ioc 0 y :=
      Set.Ioc_subset_Ioc hdl hy
    have hind : (Set.Ioc 0 y).indicator (haarFun (.wavelet k j m)) = haarFun (.wavelet k j m) := by
      ext u
      by_cases hu : u ∈ Set.Ioc (dyadicLeft k j m) (dyadicRight k j m)
      · exact Set.indicator_of_mem (hsub hu) _
      · rw [haarFun_wavelet_eq_zero_of_notMem hu, Set.indicator_apply_eq_zero]
        intro _; exact haarFun_wavelet_eq_zero_of_notMem hu
    rw [← integral_indicator measurableSet_Ioc, hind, integral_haarFun_wavelet]
  · have hk_le : k + 1 ≤ 0 := by omega
    have hdr : dyadicRight k j m ≤ 0 :=
      (dyadicRight_le_int_add_one k j m).trans (by exact_mod_cast hk_le)
    rcases le_total 0 y with hy0 | hy0
    · rw [intervalIntegral.integral_of_le hy0]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        haarFun_wavelet_eq_zero_of_notMem fun hmem ↦ ?_
      linarith [hu.1, hmem.2, hdr]
    · rw [intervalIntegral.integral_of_ge hy0, neg_eq_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        haarFun_wavelet_eq_zero_of_notMem fun hmem ↦ ?_
      linarith [hu.1, hmem.2, hy]

/-- If `haarAntideriv (.wavelet k j m) y ≠ 0`, then `y` lies in the open dyadic support
`(dyadicLeft k j m, dyadicRight k j m)`. -/
lemma mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero {k : ℤ} {j : ℕ}
    {m : Fin (2 ^ j)} {y : ℝ} (hne : haarAntideriv (.wavelet k j m) y ≠ 0) :
    y ∈ Set.Ioo (dyadicLeft k j m) (dyadicRight k j m) := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hne (haarAntideriv_wavelet_eq_zero_of_le_left k j m (not_lt.mp hle))
  · by_contra hle
    exact hne (haarAntideriv_wavelet_eq_zero_of_right_le k j m (not_lt.mp hle))

/-- Any point inside a dyadic wavelet support interval `(dyadicLeft k j m, dyadicRight k j m)` has
integer floor `k`. -/
lemma floor_eq_of_mem_Ioo_dyadic {k : ℤ} {j : ℕ} {m : Fin (2 ^ j)} {y : ℝ}
    (hy : y ∈ Set.Ioo (dyadicLeft k j m) (dyadicRight k j m)) :
    ⌊y⌋ = k := by
  rw [Int.floor_eq_iff]
  exact ⟨(int_le_dyadicLeft k j m).trans hy.1.le,
    hy.2.trans_le (dyadicRight_le_int_add_one k j m)⟩

/-- At any fixed scale `j`, open dyadic intervals `(dyadicLeft k j m, dyadicRight k j m)` are
pairwise disjoint. -/
lemma eq_of_mem_Ioo_dyadic {k₁ k₂ : ℤ} {j : ℕ} {m₁ m₂ : Fin (2 ^ j)} {y : ℝ}
    (h1 : y ∈ Set.Ioo (dyadicLeft k₁ j m₁) (dyadicRight k₁ j m₁))
    (h2 : y ∈ Set.Ioo (dyadicLeft k₂ j m₂) (dyadicRight k₂ j m₂)) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  have hk : k₁ = k₂ := (floor_eq_of_mem_Ioo_dyadic h1).symm.trans (floor_eq_of_mem_Ioo_dyadic h2)
  refine ⟨hk, ?_⟩
  subst hk
  by_contra hne
  have hval : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hne
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · have hle : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt
    have hdr : dyadicRight k₁ j m₁ ≤ dyadicLeft k₁ j m₂ := by
      rw [dyadicRight_def, dyadicLeft_def]
      linarith [div_le_div_of_nonneg_right hle h2j.le]
    linarith [h1.2, h2.1]
  · have hle : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hlt
    have hdr : dyadicRight k₁ j m₂ ≤ dyadicLeft k₁ j m₁ := by
      rw [dyadicRight_def, dyadicLeft_def]
      linarith [div_le_div_of_nonneg_right hle h2j.le]
    linarith [h2.2, h1.1]

/-- Uniform dyadic level bound `|haarAntideriv (.wavelet k j m) y| ≤ (1/2) * 2^(-j/2)`. -/
lemma abs_haarAntideriv_wavelet_le (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)) (y : ℝ) :
    |haarAntideriv (.wavelet k j m) y| ≤ (1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  by_cases hmem : y ∈ Set.Ioo (dyadicLeft k j m) (dyadicRight k j m)
  · have h2pos : (0 : ℝ) < 2 := by norm_num
    have hrpow : (2 : ℝ) ^ ((j : ℝ) / 2) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) =
        (1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      rw [mul_left_comm, ← Real.rpow_add h2pos]
      congr 2; ring
    by_cases hmid : y ≤ dyadicMid k j m
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_haarFun (.wavelet k j m) 0 (dyadicLeft k j m))
        (intervalIntegrable_haarFun (.wavelet k j m) (dyadicLeft k j m) y)
      rw [← haarAntideriv_def, ← haarAntideriv_def,
        haarAntideriv_wavelet_eq_zero_of_le_left k j m le_rfl, zero_add] at hsplit
      rw [← hsplit, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 : ℝ) ^ ((j : ℝ) / 2))
        (fun u _ ↦ abs_haarFun_wavelet_le k j m u)).trans ?_
      have hlen : |y - dyadicLeft k j m| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hmem.1.le)]
        have hstep : dyadicMid k j m - dyadicLeft k j m = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [dyadicMid_def, dyadicLeft_def, Real.rpow_neg h2pos.le, Real.rpow_natCast]
          ring
        linarith
      exact (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq hrpow
    · have hmid' : dyadicMid k j m ≤ y := (not_le.mp hmid).le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_haarFun (.wavelet k j m) 0 y)
        (intervalIntegrable_haarFun (.wavelet k j m) y (dyadicRight k j m))
      rw [← haarAntideriv_def, ← haarAntideriv_def,
        haarAntideriv_wavelet_eq_zero_of_right_le k j m le_rfl] at hsplit
      have heq : haarAntideriv (.wavelet k j m) y =
          -∫ u in y..(dyadicRight k j m), haarFun (.wavelet k j m) u := by linarith
      rw [heq, abs_neg, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 : ℝ) ^ ((j : ℝ) / 2))
        (fun u _ ↦ abs_haarFun_wavelet_le k j m u)).trans ?_
      have hlen : |dyadicRight k j m - y| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hmem.2.le)]
        have hstep : dyadicRight k j m - dyadicMid k j m = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [dyadicRight_def, dyadicMid_def, Real.rpow_neg h2pos.le, Real.rpow_natCast]
          ring
        linarith
      exact (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq hrpow
  · have hz : haarAntideriv (.wavelet k j m) y = 0 := by
      by_contra hne
      exact hmem (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hne)
    rw [hz, abs_zero]
    positivity

/-- Exact piecewise evaluation of `haarAntideriv (.scaling k) y` for `0 ≤ y`. -/
lemma haarAntideriv_scaling_of_nonneg {k : ℤ} {y : ℝ} (hy : 0 ≤ y) :
    haarAntideriv (.scaling k) y =
      if (k : ℝ) + 1 ≤ y then if 0 ≤ k then 1 else 0
      else if (k : ℝ) ≤ y ∧ 0 ≤ k then y - (k : ℝ)
      else 0 := by
  rw [haarAntideriv_def, intervalIntegral.integral_of_le hy]
  have hpi : haarFun (.scaling k) =
      (Set.Ioc (k : ℝ) (k + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) :=
    funext fun u ↦ haarFun_scaling k u
  rw [← integral_indicator measurableSet_Ioc, hpi, Set.indicator_indicator]
  by_cases hk0 : 0 ≤ k
  · have hk0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    by_cases hk1 : (k : ℝ) + 1 ≤ y
    · have hinter : Set.Ioc (0 : ℝ) y ∩ Set.Ioc (k : ℝ) (k + 1) = Set.Ioc (k : ℝ) (k + 1) :=
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hk0' hk1)
      rw [hinter, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      simp [hk0, hk1]
    · by_cases hk2 : (k : ℝ) ≤ y
      · have hinter : Set.Ioc (0 : ℝ) y ∩ Set.Ioc (k : ℝ) (k + 1) = Set.Ioc (k : ℝ) y := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc]
          have h2 : y ≤ (k : ℝ) + 1 := (not_le.mp hk1).le
          exact ⟨fun ⟨⟨_, huy⟩, hku, _⟩ ↦ ⟨hku, huy⟩,
            fun ⟨hku, huy⟩ ↦ ⟨⟨hk0'.trans_lt hku, huy⟩, hku, huy.trans h2⟩⟩
        rw [hinter, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hk2)]
        simp [hk0, hk1, hk2]
      · have hinter : Set.Ioc (0 : ℝ) y ∩ Set.Ioc (k : ℝ) (k + 1) = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          intro ⟨⟨_, huy⟩, hku, _⟩
          linarith [not_le.mp hk2]
        rw [hinter]
        simp [hk0, hk1, hk2]
  · have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
    have hinter : Set.Ioc (0 : ℝ) y ∩ Set.Ioc (k : ℝ) (k + 1) = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨hu0, _⟩, _, huk⟩
      linarith
    rw [hinter]
    simp [hk0]

/-- Exact piecewise evaluation of `haarAntideriv (.scaling k) y` for `y < 0`. -/
lemma haarAntideriv_scaling_of_neg {k : ℤ} {y : ℝ} (hy : y < 0) :
    haarAntideriv (.scaling k) y =
      if k < 0 then
        if y ≤ (k : ℝ) then -1
        else if y ≤ (k : ℝ) + 1 then y - ((k : ℝ) + 1)
        else 0
      else 0 := by
  rw [haarAntideriv_def, intervalIntegral.integral_of_ge hy.le]
  have hpi : haarFun (.scaling k) =
      (Set.Ioc (k : ℝ) (k + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) :=
    funext fun u ↦ haarFun_scaling k u
  rw [← integral_indicator measurableSet_Ioc, hpi, Set.indicator_indicator]
  by_cases hk0 : k < 0
  · have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
    by_cases hyk : y ≤ (k : ℝ)
    · have hinter : Set.Ioc y 0 ∩ Set.Ioc (k : ℝ) (k + 1) = Set.Ioc (k : ℝ) (k + 1) :=
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hyk hk1)
      rw [hinter, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      simp [hk0, hyk]
    · by_cases hyk1 : y ≤ (k : ℝ) + 1
      · have hinter : Set.Ioc y 0 ∩ Set.Ioc (k : ℝ) (k + 1) = Set.Ioc y ((k : ℝ) + 1) := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc]
          have hky : (k : ℝ) < y := not_le.mp hyk
          exact ⟨fun ⟨⟨hyu, _⟩, _, huk⟩ ↦ ⟨hyu, huk⟩,
            fun ⟨hyu, huk⟩ ↦ ⟨⟨hyu, huk.trans hk1⟩, hky.trans hyu, huk⟩⟩
        rw [hinter, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hyk1)]
        simp only [hk0, ↓reduceIte, hyk, hyk1]
        ring
      · have hinter : Set.Ioc y 0 ∩ Set.Ioc (k : ℝ) (k + 1) = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          intro ⟨⟨hyu, _⟩, _, huk⟩
          linarith [not_le.mp hyk1]
        rw [hinter]
        simp [hk0, hyk, hyk1]
  · have hk0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk0)
    have hinter : Set.Ioc y 0 ∩ Set.Ioc (k : ℝ) (k + 1) = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨_, hu0⟩, hku, _⟩
      linarith
    rw [hinter]
    simp [hk0]

/-- Vanishing of scaling antiderivatives outside `Finset.Icc (-(K : ℤ) - 1) K` when
`y ∈ Set.Icc (-K) K`. -/
lemma haarAntideriv_scaling_zero_of_notMem_Icc {k : ℤ} {K : ℕ} {y : ℝ}
    (hy : y ∈ Set.Icc (-(K : ℝ)) (K : ℝ)) (hk : k ∉ Finset.Icc (-(K : ℤ) - 1) (K : ℤ)) :
    haarAntideriv (.scaling k) y = 0 := by
  rcases eq_or_ne y 0 with rfl | hne
  · exact haarAntideriv_zero _
  · rcases hy with ⟨hyL, hyR⟩
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases lt_or_gt_of_ne hne with hy_neg | hy_pos
    · rw [haarAntideriv_scaling_of_neg hy_neg]
      rcases hk with hlt | hgt
      · have hk1 : (k : ℝ) + 1 < y := by
          have hk' : (k : ℝ) < -(K : ℝ) - 1 := by exact_mod_cast hlt
          linarith
        have hk2 : ¬ (y ≤ (k : ℝ)) := by linarith
        have hk3 : ¬ (y ≤ (k : ℝ) + 1) := by linarith
        simp [hk2, hk3]
      · have hk0 : ¬ (k < 0) := by omega
        simp [hk0]
    · rw [haarAntideriv_scaling_of_nonneg hy_pos.le]
      rcases hk with hlt | hgt
      · have hk0 : ¬ (0 ≤ k) := by omega
        simp [hk0]
      · have hk' : (K : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        have hky : ¬ ((k : ℝ) ≤ y) := by linarith
        have hky1 : ¬ ((k : ℝ) + 1 ≤ y) := by linarith
        simp [hky, hky1]

/-- Vanishing of wavelet antiderivatives outside `Finset.Icc (-(K : ℤ) - 1) K` when
`y ∈ Set.Icc (-K) K`. -/
lemma haarAntideriv_wavelet_zero_of_notMem_Icc {k : ℤ} {j : ℕ} {m : Fin (2 ^ j)}
    {K : ℕ} {y : ℝ} (hy : y ∈ Set.Icc (-(K : ℝ)) (K : ℝ))
    (hk : k ∉ Finset.Icc (-(K : ℤ) - 1) (K : ℤ)) :
    haarAntideriv (.wavelet k j m) y = 0 := by
  by_contra hne
  have hmem := mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hne
  have hfl := floor_eq_of_mem_Ioo_dyadic hmem
  have hlo : -(K : ℤ) - 1 ≤ ⌊y⌋ := by
    have : (-(K : ℝ) - 1) < (⌊y⌋ : ℝ) := by linarith [hy.1, Int.lt_floor_add_one y]
    exact_mod_cast this.le
  have hhi : ⌊y⌋ ≤ (K : ℤ) := by
    exact_mod_cast (Int.floor_le y).trans hy.2
  rw [hfl] at hlo hhi
  exact hk (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

end HaarAntiderivatives

/-! ### 2. Good Haar Paths, Shift Invariance, and Full Gaussian Measure -/

section GoodHaarPaths

/-- Partial sum of the nonnegative Haar scaling coordinates
`∑_{0 ≤ k < n} ω (haarEquiv.symm (.scaling k))`. -/
noncomputable def scalingPrefixSum (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ω (haarEquiv.symm (.scaling k))

/-- Definitional expansion of `scalingPrefixSum`. -/
lemma scalingPrefixSum_def (ω : ℕ → ℝ) (n : ℕ) :
    scalingPrefixSum ω n = ∑ k ∈ Finset.range n, ω (haarEquiv.symm (.scaling k)) := by
  unfold scalingPrefixSum; rfl

/-- Partial sum of the negative Haar scaling coordinates
`∑_{0 ≤ k < n} ω (haarEquiv.symm (.scaling (-(k + 1))))`. -/
noncomputable def negScalingPrefixSum (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))

/-- Definitional expansion of `negScalingPrefixSum`. -/
lemma negScalingPrefixSum_def (ω : ℕ → ℝ) (n : ℕ) :
    negScalingPrefixSum ω n =
      ∑ k ∈ Finset.range n, ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))) := by
  unfold negScalingPrefixSum; rfl

/-- Measurability of `scalingPrefixSum · n`. -/
lemma measurable_scalingPrefixSum (n : ℕ) : Measurable (fun ω : ℕ → ℝ ↦ scalingPrefixSum ω n) := by
  unfold scalingPrefixSum
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _

/-- Measurability of `negScalingPrefixSum · n`. -/
lemma measurable_negScalingPrefixSum (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ ↦ negScalingPrefixSum ω n) := by
  unfold negScalingPrefixSum
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _

/-- Increasing sequence of growth slopes `1/3 - 1/(6*(q+1))` remaining strictly below `1/3`. -/
noncomputable def haarSlope (q : ℕ) : ℝ :=
  1 / 3 - 1 / (6 * ((q : ℝ) + 1))

lemma haarSlope_nonneg (q : ℕ) : 0 ≤ haarSlope q := by
  unfold haarSlope
  have h1 : (6 : ℝ) ≤ 6 * ((q : ℝ) + 1) := by nlinarith
  have h2 : 1 / (6 * ((q : ℝ) + 1)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h1
  linarith

lemma haarSlope_lt_one_third (q : ℕ) : haarSlope q < 1 / 3 := by
  unfold haarSlope
  have h : (0 : ℝ) < 1 / (6 * ((q : ℝ) + 1)) := by positivity
  linarith

lemma haarSlope_zero : haarSlope 0 = 1 / 6 := by
  unfold haarSlope; norm_num

private lemma haarSlope_add_step (q : ℕ) :
    haarSlope q + 1 / (12 * ((q : ℝ) + 1)) = haarSlope (2 * q + 1) := by
  unfold haarSlope
  have hq : (q : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hq]
  ring

/-- Good Haar sequence predicate guaranteeing uniform convergence of the Lévy–Ciesielski Haar
series on compact intervals, linear path growth, full `piGaussianMeasure`, and invariance under
Cameron–Martin shifts along $L^2(\mathbb{R})$. -/
def GoodHaarPath (ω : ℕ → ℝ) : Prop :=
  (∃ C : ℕ, ∀ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
    |ω (haarEquiv.symm (.wavelet k j m))| ≤
      (C : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)) ∧
  (∃ C q : ℕ, ∀ n : ℕ,
    |scalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope q * (n : ℝ) ∧
    |ω (haarEquiv.symm (.scaling n))| ≤ (C : ℝ) + haarSlope q * (n : ℝ) ∧
    |negScalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope q * (n : ℝ) ∧
    |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤ (C : ℝ) + haarSlope q * (n : ℝ))

/-- Measurable subtype of good Haar coordinate sequences. -/
abbrev GoodHaarDomain : Type := {ω : ℕ → ℝ // GoodHaarPath ω}

/-- Extract the wavelet coordinate bound from `GoodHaarPath`. -/
lemma goodHaarPath_wavelet {ω : ℕ → ℝ} (hω : GoodHaarPath ω) :
    ∃ C : ℕ, ∀ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
      |ω (haarEquiv.symm (.wavelet k j m))| ≤
        (C : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1) :=
  hω.1

/-- Extract the scaling coordinate and prefix-sum linear growth bound from `GoodHaarPath`. -/
lemma goodHaarPath_scaling {ω : ℕ → ℝ} (hω : GoodHaarPath ω) :
    ∃ C q : ℕ, ∀ n : ℕ,
      |scalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope q * (n : ℝ) ∧
      |ω (haarEquiv.symm (.scaling n))| ≤ (C : ℝ) + haarSlope q * (n : ℝ) ∧
      |negScalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope q * (n : ℝ) ∧
      |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤ (C : ℝ) + haarSlope q * (n : ℝ) :=
  hω.2

/-- The set `{ω : ℕ → ℝ | GoodHaarPath ω}` is measurable in `ℕ → ℝ`. -/
lemma measurableSet_goodHaarPath : MeasurableSet {ω : ℕ → ℝ | GoodHaarPath ω} := by
  have hset : {ω : ℕ → ℝ | GoodHaarPath ω} =
      (⋃ C : ℕ, ⋂ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
        {ω : ℕ → ℝ | |ω (haarEquiv.symm (.wavelet k j m))| ≤
          (C : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)}) ∩
      (⋃ C : ℕ, ⋃ q : ℕ, ⋂ n : ℕ,
        {ω : ℕ → ℝ | |scalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope q * (n : ℝ)} ∩
        {ω : ℕ → ℝ | |ω (haarEquiv.symm (.scaling n))| ≤ (C : ℝ) + haarSlope q * (n : ℝ)} ∩
        {ω : ℕ → ℝ | |negScalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope q * (n : ℝ)} ∩
        {ω : ℕ → ℝ | |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤
          (C : ℝ) + haarSlope q * (n : ℝ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, GoodHaarPath]
    refine and_congr_right fun _ ↦ exists₂_congr fun _ _ ↦ ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
    · exact ⟨⟨⟨(h n).1, (h n).2.1⟩, (h n).2.2.1⟩, (h n).2.2.2⟩
    · exact ⟨(h n).1.1.1, (h n).1.1.2, (h n).1.2, (h n).2⟩
  rw [hset]
  refine (MeasurableSet.iUnion fun C ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun m ↦
      measurableSet_le (measurable_pi_apply _).norm measurable_const).inter
    (MeasurableSet.iUnion fun C ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iInter fun n ↦ ?_)
  exact (((measurableSet_le (measurable_scalingPrefixSum n).norm measurable_const).inter
    (measurableSet_le (measurable_pi_apply _).norm measurable_const)).inter
    (measurableSet_le (measurable_negScalingPrefixSum n).norm measurable_const)).inter
    (measurableSet_le (measurable_pi_apply _).norm measurable_const)

/-- The zero sequence satisfies `GoodHaarPath`. -/
lemma goodHaarPath_zero : GoodHaarPath 0 := by
  refine ⟨⟨0, fun k j m ↦ ?_⟩, ⟨0, 0, fun n ↦ ?_⟩⟩
  · have hlog : 0 ≤ Real.log ((k.natAbs : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k.natAbs : ℝ) by positivity])
    simp only [Pi.zero_apply, abs_zero, Nat.cast_zero, zero_add]
    positivity
  · simp only [scalingPrefixSum, negScalingPrefixSum, Pi.zero_apply, Finset.sum_const_zero,
      abs_zero, Nat.cast_zero, zero_add, and_self]
    exact mul_nonneg (haarSlope_nonneg 0) (Nat.cast_nonneg n)

/-- The single-coordinate sequence `n ↦ if n = 0 then 1 else 0` satisfies `GoodHaarPath`. -/
lemma goodHaarPath_single : GoodHaarPath (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) := by
  let ω₀ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hcoord : ∀ m : ℕ, |ω₀ m| ≤ 1 := fun m ↦ by
    dsimp only [ω₀]; split_ifs <;> norm_num
  have hsum_pos : ∀ n : ℕ, |scalingPrefixSum ω₀ n| ≤ 1 := fun n ↦ by
    unfold scalingPrefixSum
    calc |∑ k ∈ Finset.range n, ω₀ (haarEquiv.symm (.scaling k))|
        ≤ ∑ k ∈ Finset.range n, |ω₀ (haarEquiv.symm (.scaling k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, (if haarEquiv.symm (.scaling k) = 0 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [ω₀]; split_ifs <;> norm_num
      _ ≤ 1 := by
          rw [Finset.sum_boole]
          have hcard : ((Finset.range n).filter
              (fun k : ℕ ↦ haarEquiv.symm (.scaling k) = 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter] at ha hb
            have heq := haarEquiv.symm.injective (ha.2.trans hb.2.symm)
            injection heq with heq'
            exact Int.ofNat.inj heq'
          exact_mod_cast hcard
  have hsum_neg : ∀ n : ℕ, |negScalingPrefixSum ω₀ n| ≤ 1 := fun n ↦ by
    unfold negScalingPrefixSum
    calc |∑ k ∈ Finset.range n, ω₀ (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))|
        ≤ ∑ k ∈ Finset.range n, |ω₀ (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n,
            (if haarEquiv.symm (.scaling (-((k : ℤ) + 1))) = 0 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [ω₀]; split_ifs <;> norm_num
      _ ≤ 1 := by
          rw [Finset.sum_boole]
          have hcard : ((Finset.range n).filter
              (fun k : ℕ ↦ haarEquiv.symm (.scaling (-((k : ℤ) + 1))) = 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter] at ha hb
            have heq := haarEquiv.symm.injective (ha.2.trans hb.2.symm)
            injection heq with heq'
            omega
          exact_mod_cast hcard
  refine ⟨⟨1, fun k j m ↦ ?_⟩, ⟨1, 0, fun n ↦ ?_⟩⟩
  · have hlog : 0 ≤ Real.log ((k.natAbs : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k.natAbs : ℝ) by positivity])
    calc |ω₀ (haarEquiv.symm (.wavelet k j m))| ≤ 1 := hcoord _
      _ ≤ (1 : ℕ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1) := by
          simp only [Nat.cast_one]; linarith [show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity]
  · have hn : 0 ≤ haarSlope 0 * (n : ℝ) := mul_nonneg (haarSlope_nonneg 0) (Nat.cast_nonneg n)
    refine ⟨(hsum_pos n).trans (by simp; linarith), (hcoord _).trans (by simp; linarith),
      (hsum_neg n).trans (by simp; linarith), (hcoord _).trans (by simp; linarith)⟩

/-- `GoodHaarDomain` is nontrivial. -/
instance instNontrivial_goodHaarDomain : Nontrivial GoodHaarDomain where
  exists_pair_ne := ⟨⟨0, goodHaarPath_zero⟩, ⟨_, goodHaarPath_single⟩, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp at h0⟩

/-- `GoodHaarDomain` is nonempty. -/
instance instNonempty_goodHaarDomain : Nonempty GoodHaarDomain :=
  ⟨⟨0, goodHaarPath_zero⟩⟩

/-- Cameron–Martin shifts preserve `GoodHaarPath`. -/
theorem goodHaarPath_shift {ω : ℕ → ℝ} (hω : GoodHaarPath ω)
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    GoodHaarPath (piGaussianShift haarHilbertBasis h ω) := by
  rcases hω with ⟨⟨Cw, hCw⟩, ⟨Cs, q, hCs⟩⟩
  have hcoord_le : ∀ n : ℕ, |haarHilbertBasis.repr h n| ≤ ‖h‖ := fun n ↦ by
    rw [haarHilbertBasis.repr_apply_apply]
    refine (abs_real_inner_le_norm (haarHilbertBasis n) h).trans_eq ?_
    rw [haarHilbertBasis.orthonormal.norm_eq_one, one_mul]
  let Cw' : ℕ := Cw + ⌈‖h‖⌉₊
  refine ⟨⟨Cw', fun k j m ↦ ?_⟩, ?_⟩
  · have hC : (Cw : ℝ) + ‖h‖ ≤ (Cw' : ℝ) := by
      dsimp [Cw']; push_cast; linarith [Nat.le_ceil ‖h‖]
    calc |piGaussianShift haarHilbertBasis h ω (haarEquiv.symm (.wavelet k j m))|
        ≤ |ω (haarEquiv.symm (.wavelet k j m))| +
            |haarHilbertBasis.repr h (haarEquiv.symm (.wavelet k j m))| := by
          rw [piGaussianShift_apply]; exact abs_add_le _ _
      _ ≤ ((Cw : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)) + ‖h‖ :=
          add_le_add (hCw k j m) (hcoord_le _)
      _ ≤ (Cw' : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1) := by linarith
  · let ε : ℝ := 1 / (12 * ((q : ℝ) + 1))
    have hε : 0 < ε := by positivity
    let Cs' : ℕ := Cs + ⌈‖h‖ + ‖h‖ ^ 2 / (4 * ε)⌉₊
    have hC_shift : ∀ (f : ℕ → ℤ) (hf : Function.Injective f) (n : ℕ),
        ∑ k ∈ Finset.range n, |haarHilbertBasis.repr h (haarEquiv.symm (.scaling (f k)))| ≤
          ‖h‖ ^ 2 / (4 * ε) + ε * (n : ℝ) := fun f hf n ↦ by
      let idx : ℕ → ℕ := fun k ↦ haarEquiv.symm (.scaling (f k))
      have hidx : Function.Injective idx := fun a b hab ↦ by
        have h1 := haarEquiv.symm.injective hab
        injection h1 with h2
        exact hf h2
      have hsq_sum : (∑ k ∈ Finset.range n, |haarHilbertBasis.repr h (idx k)|) ^ 2 ≤
          (n : ℝ) * ∑ k ∈ Finset.range n, (haarHilbertBasis.repr h (idx k)) ^ 2 := by
        have hcs := sq_sum_le_card_mul_sum_sq
          (s := Finset.range n) (f := fun k ↦ |haarHilbertBasis.repr h (idx k)|)
        simpa [sq_abs] using hcs
      have hsub_le : ∑ k ∈ Finset.range n, (haarHilbertBasis.repr h (idx k)) ^ 2 ≤ ‖h‖ ^ 2 := by
        have hsum_img : (∑ k ∈ Finset.range n, (haarHilbertBasis.repr h (idx k)) ^ 2) =
            ∑ m ∈ (Finset.range n).image idx, (haarHilbertBasis.repr h m) ^ 2 :=
          (Finset.sum_image (f := fun m ↦ (haarHilbertBasis.repr h m) ^ 2)
            (fun a _ b _ hab ↦ hidx hab)).symm
        have htsum : ∑' m : ℕ, (haarHilbertBasis.repr h m) ^ 2 = ‖h‖ ^ 2 := by
          rw [← haarHilbertBasis.repr.norm_map h, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
          exact tsum_congr fun m ↦ by simp [sq]
        have hs_in : Summable fun m : ℕ ↦
            inner ℝ (haarHilbertBasis.repr h m) (haarHilbertBasis.repr h m) :=
          lp.summable_inner (haarHilbertBasis.repr h) (haarHilbertBasis.repr h)
        have hs_sq : Summable fun m : ℕ ↦ (haarHilbertBasis.repr h m) ^ 2 := by
          simpa [sq] using hs_in
        rw [hsum_img, ← htsum]
        exact Summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _) hs_sq
      have hsq_le : (∑ k ∈ Finset.range n, |haarHilbertBasis.repr h (idx k)|) ^ 2 ≤
          (n : ℝ) * ‖h‖ ^ 2 := hsq_sum.trans (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg n))
      have hroot : ∑ k ∈ Finset.range n, |haarHilbertBasis.repr h (idx k)| ≤
          Real.sqrt n * ‖h‖ := by
        have h1 := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg h)] at h1
        exact h1
      have hamgm : 0 ≤ (2 * ε * Real.sqrt n - ‖h‖) ^ 2 := sq_nonneg _
      have hquad : 4 * ε * (Real.sqrt n * ‖h‖) ≤ 4 * ε ^ 2 * (n : ℝ) + ‖h‖ ^ 2 := by
        have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        nlinarith [hamgm, hsqn]
      have hdiv : Real.sqrt n * ‖h‖ ≤ ‖h‖ ^ 2 / (4 * ε) + ε * (n : ℝ) := by
        rw [← sub_nonneg]
        have h4 : 0 < 4 * ε := by positivity
        have hnum : 4 * ε * (‖h‖ ^ 2 / (4 * ε) + ε * (n : ℝ) - Real.sqrt n * ‖h‖) =
            (4 * ε ^ 2 * (n : ℝ) + ‖h‖ ^ 2) - 4 * ε * (Real.sqrt n * ‖h‖) := by
          field_simp [h4.ne']; ring
        exact nonneg_of_mul_nonneg_right (hnum ▸ sub_nonneg.mpr hquad) h4
      exact hroot.trans hdiv
    have hCs_le : (Cs : ℝ) + ‖h‖ ^ 2 / (4 * ε) ≤ (Cs' : ℝ) := by
      dsimp [Cs']; push_cast
      linarith [Nat.le_ceil (‖h‖ + ‖h‖ ^ 2 / (4 * ε)), norm_nonneg h]
    have hCs_single : (Cs : ℝ) + ‖h‖ ≤ (Cs' : ℝ) := by
      dsimp [Cs']; push_cast
      have hnn : 0 ≤ ‖h‖ ^ 2 / (4 * ε) := by positivity
      linarith [Nat.le_ceil (‖h‖ + ‖h‖ ^ 2 / (4 * ε))]
    have hslope_le : haarSlope q + ε = haarSlope (2 * q + 1) := haarSlope_add_step q
    refine ⟨Cs', 2 * q + 1, fun n ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · have hsum_eq : scalingPrefixSum (piGaussianShift haarHilbertBasis h ω) n =
          scalingPrefixSum ω n +
            ∑ k ∈ Finset.range n, haarHilbertBasis.repr h (haarEquiv.symm (.scaling k)) := by
        unfold scalingPrefixSum; simp_rw [piGaussianShift_apply, Finset.sum_add_distrib]
      rw [hsum_eq]
      have h1 := abs_add_le (scalingPrefixSum ω n)
        (∑ k ∈ Finset.range n, haarHilbertBasis.repr h (haarEquiv.symm (.scaling k)))
      have h2 := Finset.abs_sum_le_sum_abs
        (fun k : ℕ ↦ haarHilbertBasis.repr h (haarEquiv.symm (.scaling k))) (Finset.range n)
      have h3 := hC_shift (fun k : ℕ ↦ (k : ℤ)) (fun a b hab ↦ Int.ofNat.inj hab) n
      calc |scalingPrefixSum ω n +
            ∑ k ∈ Finset.range n, haarHilbertBasis.repr h (haarEquiv.symm (.scaling k))|
          ≤ |scalingPrefixSum ω n| +
              ∑ k ∈ Finset.range n, |haarHilbertBasis.repr h (haarEquiv.symm (.scaling k))| :=
            h1.trans (add_le_add le_rfl h2)
        _ ≤ ((Cs : ℝ) + haarSlope q * (n : ℝ)) + (‖h‖ ^ 2 / (4 * ε) + ε * (n : ℝ)) :=
            add_le_add (hCs n).1 h3
        _ ≤ (Cs' : ℝ) + haarSlope (2 * q + 1) * (n : ℝ) := by
            rw [← hslope_le]; nlinarith [hCs_le]
    · calc |piGaussianShift haarHilbertBasis h ω (haarEquiv.symm (.scaling n))|
          ≤ |ω (haarEquiv.symm (.scaling n))| +
              |haarHilbertBasis.repr h (haarEquiv.symm (.scaling n))| := by
            rw [piGaussianShift_apply]; exact abs_add_le _ _
        _ ≤ ((Cs : ℝ) + haarSlope q * (n : ℝ)) + ‖h‖ := add_le_add (hCs n).2.1 (hcoord_le _)
        _ ≤ (Cs' : ℝ) + haarSlope (2 * q + 1) * (n : ℝ) := by
            rw [← hslope_le]
            nlinarith [hCs_single, show 0 ≤ ε * (n : ℝ) by positivity]
    · have hsum_eq : negScalingPrefixSum (piGaussianShift haarHilbertBasis h ω) n =
          negScalingPrefixSum ω n +
            ∑ k ∈ Finset.range n,
              haarHilbertBasis.repr h (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))) := by
        unfold negScalingPrefixSum; simp_rw [piGaussianShift_apply, Finset.sum_add_distrib]
      rw [hsum_eq]
      have h1 := abs_add_le (negScalingPrefixSum ω n)
        (∑ k ∈ Finset.range n,
          haarHilbertBasis.repr h (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))))
      have h2 := Finset.abs_sum_le_sum_abs
        (fun k : ℕ ↦ haarHilbertBasis.repr h (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))))
        (Finset.range n)
      have h3 := hC_shift (fun k : ℕ ↦ -((k : ℤ) + 1)) (fun a b hab ↦ by
        have hab' : (a : ℤ) = (b : ℤ) := by dsimp at hab; omega
        exact Int.ofNat.inj hab') n
      calc |negScalingPrefixSum ω n +
            ∑ k ∈ Finset.range n,
              haarHilbertBasis.repr h (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))|
          ≤ |negScalingPrefixSum ω n| +
              ∑ k ∈ Finset.range n,
                |haarHilbertBasis.repr h (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))| :=
            h1.trans (add_le_add le_rfl h2)
        _ ≤ ((Cs : ℝ) + haarSlope q * (n : ℝ)) + (‖h‖ ^ 2 / (4 * ε) + ε * (n : ℝ)) :=
            add_le_add (hCs n).2.2.1 h3
        _ ≤ (Cs' : ℝ) + haarSlope (2 * q + 1) * (n : ℝ) := by
            rw [← hslope_le]; nlinarith [hCs_le]
    · calc |piGaussianShift haarHilbertBasis h ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))|
          ≤ |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| +
              |haarHilbertBasis.repr h (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| := by
            rw [piGaussianShift_apply]; exact abs_add_le _ _
        _ ≤ ((Cs : ℝ) + haarSlope q * (n : ℝ)) + ‖h‖ := add_le_add (hCs n).2.2.2 (hcoord_le _)
        _ ≤ (Cs' : ℝ) + haarSlope (2 * q + 1) * (n : ℝ) := by
            rw [← hslope_le]
            nlinarith [hCs_single, show 0 ≤ ε * (n : ℝ) by positivity]

/-- Under `piGaussianMeasure`, each coordinate has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_coord_piGaussianMeasure (m : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω m) (gaussianReal 0 1) piGaussianMeasure :=
  ⟨(measurable_pi_apply m).aemeasurable, by
    rw [piGaussianMeasure_def]
    exact Measure.infinitePi_map_eval _ m⟩

private lemma piLpIsonormal_haarBasis_ae_eq (m : ℕ) :
    piLpIsonormal haarHilbertBasis (haarHilbertBasis m) =ᵐ[piGaussianMeasure]
      (fun ω : ℕ → ℝ ↦ ω m) := by
  filter_upwards [ae_tendsto_partialSum_piLpIsonormal haarHilbertBasis (haarHilbertBasis m)]
    with ω hω
  have hconst : ∀ N ≥ m + 1,
      (∑ n ∈ Finset.range N, haarHilbertBasis.repr (haarHilbertBasis m) n * ω n) = ω m := by
    intro N hN
    have hm_mem : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hm_mem]
    have hself : haarHilbertBasis.repr (haarHilbertBasis m) m = 1 := by
      rw [HilbertBasis.repr_self, lp.single_apply]
      simp
    have hrest : ∑ n ∈ (Finset.range N).erase m,
        haarHilbertBasis.repr (haarHilbertBasis m) n * ω n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne : n ≠ m := (Finset.mem_erase.mp hn).1
      rw [HilbertBasis.repr_self, lp.single_apply]
      simp [hne]
    rw [hself, one_mul, hrest, add_zero]
  have htend : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, haarHilbertBasis.repr (haarHilbertBasis m) n * ω n)
      atTop (𝓝 (ω m)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun N hN ↦ (hconst N hN).symm⟩)
  exact tendsto_nhds_unique hω htend

/-- Under `piGaussianMeasure`, `scalingPrefixSum · n` has centered Gaussian law with variance
`n`. -/
theorem hasLaw_scalingPrefixSum (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ scalingPrefixSum ω n) (gaussianReal 0 n) piGaussianMeasure := by
  let h_n : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ k ∈ Finset.range n, haarHilbertBasis (haarEquiv.symm (.scaling k))
  have hae : piLpIsonormal haarHilbertBasis h_n =ᵐ[piGaussianMeasure]
      (fun ω ↦ scalingPrefixSum ω n) := by
    have hall : ∀ᵐ ω ∂piGaussianMeasure, ∀ k ∈ Finset.range n,
        piLpIsonormal haarHilbertBasis (haarHilbertBasis (haarEquiv.symm (.scaling k))) ω =
          ω (haarEquiv.symm (.scaling k)) :=
      (ae_ball_iff (Finset.range n).countable_toSet).mpr fun k _ ↦
        piLpIsonormal_haarBasis_ae_eq _
    filter_upwards [hall] with ω hω
    dsimp only [h_n]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ hω k hk
  have hnorm : ‖h_n‖₊ ^ 2 = (n : ℝ≥0) := by
    apply NNReal.coe_injective
    push_cast
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [h_n]
    rw [sum_inner]
    calc ∑ k ∈ Finset.range n, inner ℝ (haarHilbertBasis (haarEquiv.symm (.scaling k)))
          (∑ k' ∈ Finset.range n, haarHilbertBasis (haarEquiv.symm (.scaling k')))
        = ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
            inner ℝ (haarHilbertBasis (haarEquiv.symm (.scaling k)))
              (haarHilbertBasis (haarEquiv.symm (.scaling k'))) := by
          refine Finset.sum_congr rfl fun k _ ↦ inner_sum _ _ _
      _ = ∑ k ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_eq_single k]
          · rw [real_inner_self_eq_norm_sq, haarHilbertBasis.orthonormal.1 _, one_pow]
          · intro k' _ hne
            refine haarHilbertBasis.orthonormal.2 fun h ↦ hne ?_
            have h1 := haarEquiv.symm.injective h
            injection h1 with h2
            exact Int.ofNat.inj h2.symm
          · intro hnot; exact (hnot hk).elim
      _ = (n : ℝ) := by simp
  rw [← hnorm]
  exact ((isIsonormalProcess_piLpIsonormal haarHilbertBasis).hasLaw h_n).congr hae.symm

/-- Under `piGaussianMeasure`, `negScalingPrefixSum · n` has centered Gaussian law with variance
`n`. -/
theorem hasLaw_negScalingPrefixSum (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ negScalingPrefixSum ω n) (gaussianReal 0 n) piGaussianMeasure := by
  let h_n : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ k ∈ Finset.range n, haarHilbertBasis (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))
  have hae : piLpIsonormal haarHilbertBasis h_n =ᵐ[piGaussianMeasure]
      (fun ω ↦ negScalingPrefixSum ω n) := by
    have hall : ∀ᵐ ω ∂piGaussianMeasure, ∀ k ∈ Finset.range n,
        piLpIsonormal haarHilbertBasis
            (haarHilbertBasis (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))) ω =
          ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))) :=
      (ae_ball_iff (Finset.range n).countable_toSet).mpr fun k _ ↦
        piLpIsonormal_haarBasis_ae_eq _
    filter_upwards [hall] with ω hω
    dsimp only [h_n]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ hω k hk
  have hnorm : ‖h_n‖₊ ^ 2 = (n : ℝ≥0) := by
    apply NNReal.coe_injective
    push_cast
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [h_n]
    rw [sum_inner]
    calc ∑ k ∈ Finset.range n,
          inner ℝ (haarHilbertBasis (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))))
            (∑ k' ∈ Finset.range n,
              haarHilbertBasis (haarEquiv.symm (.scaling (-((k' : ℤ) + 1)))))
        = ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
            inner ℝ (haarHilbertBasis (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))))
              (haarHilbertBasis (haarEquiv.symm (.scaling (-((k' : ℤ) + 1))))) := by
          refine Finset.sum_congr rfl fun k _ ↦ inner_sum _ _ _
      _ = ∑ k ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_eq_single k]
          · rw [real_inner_self_eq_norm_sq, haarHilbertBasis.orthonormal.1 _, one_pow]
          · intro k' _ hne
            refine haarHilbertBasis.orthonormal.2 fun h ↦ hne ?_
            have h1 := haarEquiv.symm.injective h
            injection h1 with h2
            omega
          · intro hnot; exact (hnot hk).elim
      _ = (n : ℝ) := by simp
  rw [← hnorm]
  exact ((isIsonormalProcess_piLpIsonormal haarHilbertBasis).hasLaw h_n).congr hae.symm

/-- Chernoff upper tail bound for `|X|` under `HasLaw X (gaussianReal 0 v) piGaussianMeasure`. -/
theorem measure_abs_ge_le_of_hasLaw_gaussianReal {X : (ℕ → ℝ) → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) piGaussianMeasure) (t a : ℝ) (ht : 0 ≤ t) :
    piGaussianMeasure {ω : ℕ → ℝ | a ≤ |X ω|} ≤
      ENNReal.ofReal (2 * Real.exp ((v : ℝ) * t ^ 2 / 2 - t * a)) := by
  have hint_pos : Integrable (fun ω ↦ Real.exp (t * X ω)) piGaussianMeasure :=
    hX.integrable_fun_comp (integrable_exp_mul_gaussianReal t)
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-t) * X ω)) piGaussianMeasure :=
    hX.integrable_fun_comp (integrable_exp_mul_gaussianReal (-t))
  have hint : Integrable (fun ω ↦ Real.exp (t * |X ω|)) piGaussianMeasure :=
    (hint_pos.add hint_neg).mono'
      (hX.aemeasurable.norm.const_mul t).exp.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        rcases abs_choice (X ω) with h | h
        · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le)
  have hmgf_pos : (∫ ω, Real.exp (t * X ω) ∂piGaussianMeasure) =
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have h := mgf_gaussianReal hX t
    simpa [mgf, zero_mul, zero_add] using h
  have hmgf_neg : (∫ ω, Real.exp ((-t) * X ω) ∂piGaussianMeasure) =
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have h := mgf_gaussianReal hX (-t)
    simpa [mgf, zero_mul, zero_add, neg_sq] using h
  have hint_abs : (∫ ω, Real.exp (t * |X ω|) ∂piGaussianMeasure) ≤
      2 * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have hle : (∫ ω, Real.exp (t * |X ω|) ∂piGaussianMeasure) ≤
        ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) ∂piGaussianMeasure :=
      integral_mono hint (hint_pos.add hint_neg) fun ω ↦ by
        rcases abs_choice (X ω) with h | h
        · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    rw [integral_add hint_pos hint_neg, hmgf_pos, hmgf_neg] at hle
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := piGaussianMeasure)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (t * a))
  have hset : {ω : ℕ → ℝ | a ≤ |X ω|} ⊆ {ω : ℕ → ℝ | Real.exp (t * a) ≤ Real.exp (t * |X ω|)} :=
    fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
  have hreal_le : piGaussianMeasure.real {ω : ℕ → ℝ | a ≤ |X ω|} ≤
      2 * Real.exp ((v : ℝ) * t ^ 2 / 2 - t * a) := by
    have hm1 : piGaussianMeasure.real {ω : ℕ → ℝ | a ≤ |X ω|} ≤
        piGaussianMeasure.real {ω : ℕ → ℝ | Real.exp (t * a) ≤ Real.exp (t * |X ω|)} :=
      measureReal_mono hset
    have hm2 : Real.exp (t * a) *
        piGaussianMeasure.real {ω : ℕ → ℝ | Real.exp (t * a) ≤ Real.exp (t * |X ω|)} ≤
        2 * Real.exp ((v : ℝ) * t ^ 2 / 2) := hmarkov.trans hint_abs
    have hdiv : piGaussianMeasure.real {ω : ℕ → ℝ | Real.exp (t * a) ≤ Real.exp (t * |X ω|)} ≤
        (2 * Real.exp ((v : ℝ) * t ^ 2 / 2)) * Real.exp (-(t * a)) := by
      have hexp_pos := Real.exp_pos (t * a)
      calc piGaussianMeasure.real {ω : ℕ → ℝ | Real.exp (t * a) ≤ Real.exp (t * |X ω|)}
          = Real.exp (-(t * a)) * (Real.exp (t * a) *
              piGaussianMeasure.real {ω : ℕ → ℝ | Real.exp (t * a) ≤ Real.exp (t * |X ω|)}) := by
            rw [Real.exp_neg, inv_mul_cancel_left₀ hexp_pos.ne']
        _ ≤ Real.exp (-(t * a)) * (2 * Real.exp ((v : ℝ) * t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hm2 (Real.exp_pos _).le
        _ = (2 * Real.exp ((v : ℝ) * t ^ 2 / 2)) * Real.exp (-(t * a)) := by ring
    refine hm1.trans (hdiv.trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  rw [← ENNReal.ofReal_toReal (measure_ne_top piGaussianMeasure _), ← MeasureTheory.measureReal_def]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma wavelet_good_ae :
    ∀ᵐ ω ∂piGaussianMeasure, ∃ C : ℕ, ∀ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
      |ω (haarEquiv.symm (.wavelet k j m))| ≤
        (C : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1) := by
  let WIdx := (Σ p : ℤ × ℕ, Fin (2 ^ p.2))
  let _ : Countable WIdx := inferInstance
  let _ : Encodable WIdx := Encodable.ofCountable WIdx
  let eW : ℕ ≃ WIdx := Nonempty.some (Function.Embedding.antisymm
    ⟨fun n : ℕ ↦ ⟨((n : ℤ), 0), ⟨0, by norm_num⟩⟩, fun a b h ↦ by
      injection h with h1
      injection h1 with h2
      exact Int.ofNat.inj h2⟩
    (Encodable.encode' WIdx))
  let thr : WIdx → ℝ := fun p ↦ 2 * (p.1.2 : ℝ) + 2 * Real.log ((p.1.1.natAbs : ℝ) + 1)
  let s : ℕ → Set (ℕ → ℝ) := fun i ↦
    let p := eW i
    {ω : ℕ → ℝ | thr p ≤ |ω (haarEquiv.symm (.wavelet p.1.1 p.1.2 p.2))|}
  have hbound : ∀ i : ℕ, piGaussianMeasure (s i) ≤
      ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-thr (eW i))) := fun i ↦ by
    let p := eW i
    have hlaw := hasLaw_coord_piGaussianMeasure (haarEquiv.symm (.wavelet p.1.1 p.1.2 p.2))
    refine (measure_abs_ge_le_of_hasLaw_gaussianReal hlaw 1 (thr p) zero_le_one).trans_eq ?_
    congr 1
    dsimp only [p]
    rw [mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one]
    ring_nf
  have hu : Summable (fun p : WIdx ↦ 2 * Real.exp (1 / 2) * Real.exp (-thr p)) := by
    have hterm : (fun p : WIdx ↦ 2 * Real.exp (1 / 2) * Real.exp (-thr p)) =
        fun p : WIdx ↦ (2 * Real.exp (1 / 2)) *
          ((Real.exp (-2)) ^ p.1.2 * (((p.1.1.natAbs : ℝ) + 1) ^ 2)⁻¹) := by
      ext ⟨⟨k, j⟩, m⟩
      have hpos : (0 : ℝ) < (k.natAbs : ℝ) + 1 := by positivity
      dsimp only [thr]
      rw [neg_add, Real.exp_add, show -(2 * (j : ℝ)) = (j : ℝ) * (-2) by ring, Real.exp_nat_mul,
        Real.exp_neg, show -(2 * Real.log ((k.natAbs : ℝ) + 1)) =
          -(((2 : ℕ) : ℝ) * Real.log ((k.natAbs : ℝ) + 1)) by norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]
    rw [hterm]
    refine Summable.mul_left _ ?_
    have hgeom : Summable (fun j : ℕ ↦ (2 : ℝ) ^ j * (Real.exp (-2)) ^ j) := by
      have hr : (2 : ℝ) * Real.exp (-2) < 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        rw [Real.exp_neg]
        calc (2 : ℝ) * (Real.exp 2)⁻¹ ≤ 2 * (4 : ℝ)⁻¹ := by gcongr
          _ < 1 := by norm_num
      have h0 : 0 ≤ (2 : ℝ) * Real.exp (-2) := by positivity
      simpa [mul_pow] using summable_geometric_of_lt_one h0 hr
    have hk_sum : Summable (fun k : ℤ ↦ (((k.natAbs : ℝ) + 1) ^ 2)⁻¹) := by
      let eZ : ℤ ≃ ℕ ⊕ ℕ :=
        { toFun := fun k ↦ match k with
            | Int.ofNat n => Sum.inl n
            | Int.negSucc n => Sum.inr n
          invFun := fun s ↦ match s with
            | Sum.inl n => Int.ofNat n
            | Sum.inr n => Int.negSucc n
          left_inv := fun k ↦ by cases k <;> rfl
          right_inv := fun s ↦ by rcases s with n | n <;> rfl }
      have hnat0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr one_lt_two
      have hnat1 : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
        have h := (summable_nat_add_iff 1).mpr hnat0
        exact h.congr fun n ↦ by push_cast; rfl
      have hnat2 : Summable (fun n : ℕ ↦ (((n : ℝ) + 2) ^ 2)⁻¹) := by
        have h := (summable_nat_add_iff 1).mpr hnat1
        exact h.congr fun n ↦ by push_cast; ring_nf
      rw [← Equiv.summable_iff eZ.symm]
      refine Summable.sum _ ?_ ?_
      · refine hnat1.congr fun n ↦ ?_
        change (((n : ℝ) + 1) ^ 2)⁻¹ = ((((eZ.symm (Sum.inl n)).natAbs : ℝ) + 1) ^ 2)⁻¹
        rfl
      · refine hnat2.congr fun n ↦ ?_
        change (((n : ℝ) + 2) ^ 2)⁻¹ = ((((Int.negSucc n).natAbs : ℝ) + 1) ^ 2)⁻¹
        have hnatabs : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hnatabs]
        push_cast; ring_nf
    have hprod : Summable (fun p : ℤ × ℕ ↦ (2 : ℝ) ^ p.2 * (Real.exp (-2)) ^ p.2 *
        (((p.1.natAbs : ℝ) + 1) ^ 2)⁻¹) :=
      (hk_sum.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr
        fun p ↦ by ring
    refine (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ HasSum.summable (hasSum_fintype _), ?_⟩
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hu_nat : Summable (fun i : ℕ ↦ 2 * Real.exp (1 / 2) * Real.exp (-thr (eW i))) :=
    (Equiv.summable_iff eW).mpr hu
  have htsum_le : (∑' i : ℕ, piGaussianMeasure (s i)) ≤
      ENNReal.ofReal (∑' i : ℕ, 2 * Real.exp (1 / 2) * Real.exp (-thr (eW i))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hu_nat]
    exact tsum_le_tsum hbound
  have htsum_ne : (∑' i : ℕ, piGaussianMeasure (s i)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne htsum_le
  filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨N, hN⟩ := hω
  let M : ℝ := ∑ i ∈ Finset.range N,
    |ω (haarEquiv.symm (.wavelet (eW i).1.1 (eW i).1.2 (eW i).2))|
  refine ⟨⌈M⌉₊, fun k j m ↦ ?_⟩
  let i : ℕ := eW.symm ⟨(k, j), m⟩
  by_cases hi : i < N
  · have hle_M : |ω (haarEquiv.symm (.wavelet k j m))| ≤ M := by
      have hterm : |ω (haarEquiv.symm (.wavelet k j m))| =
          |ω (haarEquiv.symm (.wavelet (eW i).1.1 (eW i).1.2 (eW i).2))| := by
        dsimp only [i]; rw [Equiv.apply_symm_apply]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun r : ℕ ↦ |ω (haarEquiv.symm (.wavelet (eW r).1.1 (eW r).1.2 (eW r).2))|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hi)
    have hlog : 0 ≤ Real.log ((k.natAbs : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k.natAbs : ℝ) by positivity])
    linarith [Nat.le_ceil M, show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity]
  · have hnot : ω ∉ s i := hN i (not_lt.mp hi)
    dsimp only [s, i] at hnot
    rw [Equiv.apply_symm_apply, Set.mem_ofPred_eq, not_le] at hnot
    dsimp only [thr] at hnot
    linarith [show (0 : ℝ) ≤ (⌈M⌉₊ : ℝ) by positivity]

private lemma scaling_good_ae :
    ∀ᵐ ω ∂piGaussianMeasure, ∃ C : ℕ, ∀ n : ℕ,
      |scalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope 0 * (n : ℝ) ∧
      |ω (haarEquiv.symm (.scaling n))| ≤ (C : ℝ) + haarSlope 0 * (n : ℝ) ∧
      |negScalingPrefixSum ω n| ≤ (C : ℝ) + haarSlope 0 * (n : ℝ) ∧
      |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤ (C : ℝ) + haarSlope 0 * (n : ℝ) := by
  have hevent_pref : ∀ᵐ ω ∂piGaussianMeasure, ∀ᶠ n in atTop,
      |scalingPrefixSum ω n| ≤ (1 / 6 : ℝ) * (n : ℝ) := by
    let s : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | (1 / 6 : ℝ) * (n : ℝ) < |scalingPrefixSum ω n|}
    have hu : Summable (fun n : ℕ ↦ 2 * Real.exp (-(1 / 72 : ℝ) * (n : ℝ))) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 72 : ℝ) < 0))).mul_left 2).congr
        fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf
    have htsum_le : (∑' n : ℕ, piGaussianMeasure (s n)) ≤
        ENNReal.ofReal (∑' n : ℕ, 2 * Real.exp (-(1 / 72 : ℝ) * (n : ℝ))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hu]
      refine tsum_le_tsum fun n ↦ ?_
      have hmono : piGaussianMeasure (s n) ≤
          piGaussianMeasure {ω : ℕ → ℝ | (1 / 6 : ℝ) * (n : ℝ) ≤ |scalingPrefixSum ω n|} :=
        measure_mono fun ω (hω : (1 / 6 : ℝ) * (n : ℝ) < |scalingPrefixSum ω n|) ↦ hω.le
      refine hmono.trans ((measure_abs_ge_le_of_hasLaw_gaussianReal (hasLaw_scalingPrefixSum n)
        (1 / 6) ((1 / 6) * n) (by norm_num)).trans_eq ?_)
      congr 1; simp only [NNReal.coe_natCast]; ring_nf
    have htsum : (∑' n : ℕ, piGaussianMeasure (s n)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne htsum_le
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    filter_upwards [hω] with n hn
    exact not_lt.mp hn
  have hevent_neg_pref : ∀ᵐ ω ∂piGaussianMeasure, ∀ᶠ n in atTop,
      |negScalingPrefixSum ω n| ≤ (1 / 6 : ℝ) * (n : ℝ) := by
    let s : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | (1 / 6 : ℝ) * (n : ℝ) < |negScalingPrefixSum ω n|}
    have hu : Summable (fun n : ℕ ↦ 2 * Real.exp (-(1 / 72 : ℝ) * (n : ℝ))) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 72 : ℝ) < 0))).mul_left 2).congr
        fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf
    have htsum_le : (∑' n : ℕ, piGaussianMeasure (s n)) ≤
        ENNReal.ofReal (∑' n : ℕ, 2 * Real.exp (-(1 / 72 : ℝ) * (n : ℝ))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hu]
      refine tsum_le_tsum fun n ↦ ?_
      have hmono : piGaussianMeasure (s n) ≤
          piGaussianMeasure {ω : ℕ → ℝ | (1 / 6 : ℝ) * (n : ℝ) ≤ |negScalingPrefixSum ω n|} :=
        measure_mono fun ω (hω : (1 / 6 : ℝ) * (n : ℝ) < |negScalingPrefixSum ω n|) ↦ hω.le
      refine hmono.trans ((measure_abs_ge_le_of_hasLaw_gaussianReal (hasLaw_negScalingPrefixSum n)
        (1 / 6) ((1 / 6) * n) (by norm_num)).trans_eq ?_)
      congr 1; simp only [NNReal.coe_natCast]; ring_nf
    have htsum : (∑' n : ℕ, piGaussianMeasure (s n)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne htsum_le
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    filter_upwards [hω] with n hn
    exact not_lt.mp hn
  have hevent_single (f : ℕ → ℤ) :
      ∀ᵐ ω ∂piGaussianMeasure, ∀ᶠ n : ℕ in atTop,
        |ω (haarEquiv.symm (.scaling (f n)))| ≤ (1 / 6 : ℝ) * (n : ℝ) := by
    let s : ℕ → Set (ℕ → ℝ) := fun n ↦
      {ω | (1 / 6 : ℝ) * (n : ℝ) < |ω (haarEquiv.symm (.scaling (f n)))|}
    have hu : Summable (fun n : ℕ ↦
        2 * Real.exp (1 / 2) * Real.exp (-(1 / 6 : ℝ) * (n : ℝ))) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 6 : ℝ) < 0))).mul_left
        (2 * Real.exp (1 / 2))).congr fun n ↦ by
          rw [← Real.exp_nat_mul, mul_assoc]; ring_nf
    have htsum_le : (∑' n : ℕ, piGaussianMeasure (s n)) ≤
        ENNReal.ofReal (∑' n : ℕ, 2 * Real.exp (1 / 2) * Real.exp (-(1 / 6 : ℝ) * (n : ℝ))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hu]
      refine tsum_le_tsum fun n ↦ ?_
      have hmono : piGaussianMeasure (s n) ≤
          piGaussianMeasure
            {ω : ℕ → ℝ | (1 / 6 : ℝ) * (n : ℝ) ≤ |ω (haarEquiv.symm (.scaling (f n)))|} :=
        measure_mono fun ω
          (hω : (1 / 6 : ℝ) * (n : ℝ) < |ω (haarEquiv.symm (.scaling (f n)))|) ↦ hω.le
      refine hmono.trans ((measure_abs_ge_le_of_hasLaw_gaussianReal
        (hasLaw_coord_piGaussianMeasure (haarEquiv.symm (.scaling (f n))))
        1 ((1 / 6) * n) zero_le_one).trans_eq ?_)
      congr 1; rw [mul_assoc, ← Real.exp_add]; simp only [NNReal.coe_one]; ring_nf
    have htsum : (∑' n : ℕ, piGaussianMeasure (s n)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne htsum_le
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    filter_upwards [hω] with n hn
    exact not_lt.mp hn
  have hevent_pos_single := hevent_single (fun n ↦ (n : ℤ))
  have hevent_neg_single := hevent_single (fun n ↦ -((n : ℤ) + 1))
  filter_upwards [hevent_pref, hevent_pos_single, hevent_neg_pref,
    hevent_neg_single] with ω h1 h2 h3 h4
  rw [Filter.eventually_atTop] at h1 h2 h3 h4
  obtain ⟨(N₁ : ℕ), hN₁⟩ := h1
  obtain ⟨(N₂ : ℕ), hN₂⟩ := h2
  obtain ⟨(N₃ : ℕ), hN₃⟩ := h3
  obtain ⟨(N₄ : ℕ), hN₄⟩ := h4
  let N : ℕ := max (max N₁ N₂) (max N₃ N₄)
  let M : ℝ := ∑ n ∈ Finset.range N,
    (|scalingPrefixSum ω n| + |ω (haarEquiv.symm (.scaling n))| +
      |negScalingPrefixSum ω n| + |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))|)
  refine ⟨⌈M⌉₊, fun n ↦ ?_⟩
  rw [haarSlope_zero]
  by_cases hn : n < N
  · have hmem := Finset.mem_range.mpr hn
    have hsum_le : |scalingPrefixSum ω n| + |ω (haarEquiv.symm (.scaling n))| +
        |negScalingPrefixSum ω n| + |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤ M :=
      Finset.single_le_sum
        (f := fun k : ℕ ↦ |scalingPrefixSum ω k| + |ω (haarEquiv.symm (.scaling k))| +
          |negScalingPrefixSum ω k| + |ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))|)
        (fun _ _ ↦ by positivity) hmem
    have hM_le : M ≤ (⌈M⌉₊ : ℝ) + (1 / 6 : ℝ) * (n : ℝ) := by
      linarith [Nat.le_ceil M, show (0 : ℝ) ≤ (1 / 6 : ℝ) * (n : ℝ) by positivity]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (scalingPrefixSum ω n),
      abs_nonneg (ω (haarEquiv.symm (.scaling n))),
      abs_nonneg (negScalingPrefixSum ω n),
      abs_nonneg (ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1)))))]
  · have hn_ge : N ≤ n := not_lt.mp hn
    have hC0 : (0 : ℝ) ≤ (⌈M⌉₊ : ℝ) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [hN₁ n ((le_max_left N₁ N₂).trans (le_max_left _ _) |>.trans hn_ge)]
    · linarith [hN₂ n ((le_max_right N₁ N₂).trans (le_max_left _ _) |>.trans hn_ge)]
    · linarith [hN₃ n ((le_max_left N₃ N₄).trans (le_max_right _ _) |>.trans hn_ge)]
    · linarith [hN₄ n ((le_max_right N₃ N₄).trans (le_max_right _ _) |>.trans hn_ge)]

/-- `GoodHaarPath` holds almost everywhere under `piGaussianMeasure`. -/
theorem goodHaarPath_ae : ∀ᵐ ω ∂piGaussianMeasure, GoodHaarPath ω := by
  filter_upwards [wavelet_good_ae, scaling_good_ae] with ω hw ⟨C, hq⟩
  exact ⟨hw, C, 0, hq⟩

end GoodHaarPaths

end Papers.arxiv_2208_14987
