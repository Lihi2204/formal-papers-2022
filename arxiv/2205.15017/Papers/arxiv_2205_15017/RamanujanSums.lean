module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camosso Simone, "The half-form
   $\sqrt{dx}$", arXiv:2205.15017 (v1), https://arxiv.org/abs/2205.15017. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_15017.EulerMaclaurin

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Expansions of Ramanujan's Square-Root Sums

Formalizes the two Ramanujan asymptotic expansions cited in Section II (Eqs. (4) and (5),
`\label{Ramanujan1}` and `\label{Ramanujan2}`) of S. Camosso, *The half-form $\sqrt{dx}$*
(`arXiv:2205.15017v1`):

- $\sum_{k=1}^n \sqrt{k} = \frac{2}{3}n\sqrt{n} + \frac{1}{2}\sqrt{n} -
  \frac{\zeta(3/2)}{4\pi} + \frac{1}{24\sqrt{n}} - \frac{1}{1920 n^{5/2}} +
  O\!\left(n^{-7/2}\right)$ (`sum_sqrt_asymptotic`), establishing the $O(n^{-5/2})$ remainder
  (`sum_sqrt_isBigO`) and showing that the printed $o(n^{-5/2})$ remainder does not hold
  (`sum_sqrt_not_isLittleO`).
- $\sum_{k=1}^n \frac{1}{\sqrt{k}} = 2\sqrt{n} + \frac{1}{2\sqrt{n}} + \zeta(1/2) -
  \frac{1}{24 n^{3/2}} + O\!\left(n^{-5/2}\right)$ (`sum_inv_sqrt_asymptotic`), establishing the
  $O(n^{-3/2})$ remainder (`sum_inv_sqrt_isBigO`) and showing that the printed $o(n^{-3/2})$
  remainder does not hold (`sum_inv_sqrt_not_isLittleO`).

## Main declarations

- `Papers.«arxiv-2205.15017».sum_sqrt_asymptotic`, `Papers.«arxiv-2205.15017».sum_sqrt_isBigO`,
  `Papers.«arxiv-2205.15017».sum_sqrt_not_isLittleO`: full asymptotic expansion and remainder
  disproof for Eq. (4) (`\label{Ramanujan1}`).
- `Papers.«arxiv-2205.15017».sum_inv_sqrt_asymptotic`,
  `Papers.«arxiv-2205.15017».sum_inv_sqrt_isBigO`,
  `Papers.«arxiv-2205.15017».sum_inv_sqrt_not_isLittleO`: full asymptotic expansion and remainder
  disproof for Eq. (5) (`\label{Ramanujan2}`).

## Source correspondence

* `main.tex` (`arXiv:2205.15017v1`):
  - Eq. (4) (`\label{Ramanujan1}`, lines 104–109): `sum_sqrt_asymptotic`, `sum_sqrt_isBigO`,
    `sum_sqrt_not_isLittleO`.
  - Eq. (5) (`\label{Ramanujan2}`, lines 113–118): `sum_inv_sqrt_asymptotic`,
    `sum_inv_sqrt_isBigO`, `sum_inv_sqrt_not_isLittleO`.

## Formalization notes

* In Eq. (4) (`main.tex` line 107, `\label{Ramanujan1}`), the remainder is written $o(n^{-5/2})$,
  whereas the Euler–Maclaurin expansion gives $-\frac{1}{1920} n^{-5/2} + O(n^{-7/2})$, which is
  $O(n^{-5/2})$ (`sum_sqrt_isBigO`) and not $o(n^{-5/2})$ (`sum_sqrt_not_isLittleO`).
* In Eq. (5) (`main.tex` line 116, `\label{Ramanujan2}`), the remainder is written $o(n^{-3/2})$,
  whereas the Euler–Maclaurin expansion gives $-\frac{1}{24} n^{-3/2} + O(n^{-5/2})$, which is
  $O(n^{-3/2})$ (`sum_inv_sqrt_isBigO`) and not $o(n^{-3/2})$ (`sum_inv_sqrt_not_isLittleO`).
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2205_15017

/-! ### Ramanujan's Reciprocal Square-Root Sum (`\label{Ramanujan2}`) -/

private noncomputable def invSqrtEMTerm (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, bernoulliKernel3 t * rpowDerivFun (-(15 / 8 : ℝ)) (-(7 / 2 : ℝ)) k t

private lemma invSqrtEMTerm_abs_le {k : ℕ} (hk : 1 ≤ k) :
    |invSqrtEMTerm k| ≤ (15 / 16 : ℝ) * (k : ℝ) ^ (-(7 / 2 : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖bernoulliKernel3 t * rpowDerivFun (-(15 / 8 : ℝ)) (-(7 / 2 : ℝ)) k t‖ ≤
        (15 / 16 : ℝ) * (k : ℝ) ^ (-(7 / 2 : ℝ)) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hq := abs_bernoulliKernel3_le ⟨ht.1.le, ht.2⟩
    have hle : (k : ℝ) ≤ (k : ℝ) + t := by linarith [ht.1]
    have hrpow : ((k : ℝ) + t) ^ (-(7 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(7 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk_pos hle (by norm_num)
    have hrhs_abs :
        |rpowDerivFun (-(15 / 8 : ℝ)) (-(7 / 2 : ℝ)) k t| =
          (15 / 8 : ℝ) * ((k : ℝ) + t) ^ (-(7 / 2 : ℝ)) := by
      rw [rpowDerivFun_apply, abs_mul, abs_of_neg (by norm_num : -(15 / 8 : ℝ) < 0),
        abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
      ring
    have hrhs_le :
        (15 / 8 : ℝ) * ((k : ℝ) + t) ^ (-(7 / 2 : ℝ)) ≤
          (15 / 8 : ℝ) * (k : ℝ) ^ (-(7 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, hrhs_abs]
    have hnn : 0 ≤ (15 / 8 : ℝ) * ((k : ℝ) + t) ^ (-(7 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht.1]) _)
    calc
      |bernoulliKernel3 t| * ((15 / 8 : ℝ) * ((k : ℝ) + t) ^ (-(7 / 2 : ℝ)))
          ≤ (1 / 2 : ℝ) * ((15 / 8 : ℝ) * (k : ℝ) ^ (-(7 / 2 : ℝ))) :=
            mul_le_mul hq hrhs_le hnn (by norm_num)
      _ = (15 / 16 : ℝ) * (k : ℝ) ^ (-(7 / 2 : ℝ)) := by ring
  simpa [invSqrtEMTerm, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma invSqrtEM_unit_step {k : ℕ} (hk : 1 ≤ k) :
    ((Real.sqrt (k : ℝ))⁻¹ + (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹) / 2 -
        (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) =
      (-(1 / 24 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) -
        -(1 / 24 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) + invSqrtEMTerm k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h01 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun 1 (-(1 / 2 : ℝ)) k)
        (rpowDerivFun (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun 1 (-(1 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have h12 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) k)
        (rpowDerivFun (3 / 4 : ℝ) (-(5 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have h23 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun (3 / 4 : ℝ) (-(5 / 2 : ℝ)) k)
        (rpowDerivFun (-(15 / 8 : ℝ)) (-(7 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun (3 / 4 : ℝ) (-(5 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have hstep := em_unit_step_three h01 h12 h23
    (continuousOn_rpowDerivFun (-(15 / 8 : ℝ)) (-(7 / 2 : ℝ)) hk)
  have hint : ∫ t in (0 : ℝ)..1, rpowDerivFun 1 (-(1 / 2 : ℝ)) k t =
      2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt ((k : ℝ) + x))
          (rpowDerivFun 1 (-(1 / 2 : ℝ)) k t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : (k : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hd := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos)).comp t
        ((hasDerivAt_id t).const_add (k : ℝ))).const_mul 2
      have h_eq : (fun x : ℝ ↦ 2 * Real.sqrt ((k : ℝ) + x)) =
          fun x : ℝ ↦ 2 * ((k : ℝ) + x) ^ (1 / 2 : ℝ) := by
        ext x; rw [Real.sqrt_eq_rpow]
      rw [h_eq]
      refine hd.congr_deriv ?_
      rw [rpowDerivFun_apply, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_rpowDerivFun 1 (-(1 / 2 : ℝ)) hk).intervalIntegrable_of_Icc zero_le_one)
    simpa [add_zero, Nat.cast_add, Nat.cast_one] using hftc
  have hv0 : rpowDerivFun 1 (-(1 / 2 : ℝ)) k 0 = (Real.sqrt (k : ℝ))⁻¹ := by
    rw [rpowDerivFun_apply, add_zero, one_mul, Real.rpow_neg hk_pos.le, Real.sqrt_eq_rpow]
  have hv1 : rpowDerivFun 1 (-(1 / 2 : ℝ)) k 1 = (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [rpowDerivFun_apply, one_mul, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hk1_pos.le, Real.sqrt_eq_rpow]
  have hd0 : rpowDerivFun (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) k 0 / 12 =
      -(1 / 24 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [rpowDerivFun_apply, add_zero]; ring
  have hd1 : rpowDerivFun (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) k 1 / 12 =
      -(1 / 24 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [rpowDerivFun_apply, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]; ring
  rw [hint, hv0, hv1] at hstep
  dsimp [invSqrtEMTerm]
  linarith

private lemma invSqrtEM_finite_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (k : ℝ))⁻¹ -
        (2 * Real.sqrt (n : ℝ) + 1 / (2 * Real.sqrt (n : ℝ)) - 1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ))) =
      (-2 + 1 / 2 + 1 / 24) + ∑ k ∈ Finset.Icc 1 (n - 1), invSqrtEMTerm k := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Real.sqrt_one]
    ring
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h_icc_left :
        ∑ k ∈ Finset.Icc 1 (m + 1), (Real.sqrt (k : ℝ))⁻¹ =
          ∑ k ∈ Finset.Icc 1 m, (Real.sqrt (k : ℝ))⁻¹ + (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega) _
    have h_icc_right :
        ∑ k ∈ Finset.Icc 1 (m + 1 - 1), invSqrtEMTerm k =
          ∑ k ∈ Finset.Icc 1 (m - 1), invSqrtEMTerm k + invSqrtEMTerm m := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (a := 1) (b := m - 1) (by omega)]
      rw [show m - 1 + 1 = m by omega]
    rw [h_icc_left, h_icc_right]
    have hstep := invSqrtEM_unit_step hm
    have hpow_m : ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ = (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (Real.rpow_neg hm_pos.le (3 / 2)).symm
    have hpow_m1 : (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (Real.rpow_neg hm1_pos.le (3 / 2)).symm
    have hstep' :
        ((Real.sqrt (m : ℝ))⁻¹ + (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹) / 2 -
            (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) =
          -(1 / 24 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ +
            (1 / 24 : ℝ) * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ + invSqrtEMTerm m := by
      rw [hpow_m, hpow_m1]
      linarith
    have h1 : 1 / (24 * (m : ℝ) ^ (3 / 2 : ℝ)) = (1 / 24 : ℝ) * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      ring
    have h2 : 1 / (24 * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =
        (1 / 24 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
    have h3 : 1 / (2 * Real.sqrt (m : ℝ)) = (1 / 2 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ := by ring
    have h4 : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by ring
    linarith

private lemma invSqrt_const_eq_zeta :
    (-2 + 1 / 2 + 1 / 24 : ℝ) + ∑' k : ℕ, invSqrtEMTerm (k + 1) =
      (riemannZeta (1 / 2 : ℂ)).re := by
  let C : ℝ := (-2 + 1 / 2 + 1 / 24 : ℝ) + ∑' k : ℕ, invSqrtEMTerm (k + 1)
  have hsum : Summable invSqrtEMTerm :=
    summable_tail_of_le (by norm_num) fun k hk ↦ invSqrtEMTerm_abs_le hk
  have hdiff_tend : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (k : ℝ))⁻¹ -
        (2 * Real.sqrt (n : ℝ) + 1 / (2 * Real.sqrt (n : ℝ))))
      atTop (𝓝 C) := by
    have htail := isBigO_tail_of_le (C := (15 / 16 : ℝ)) (q := (7 / 2 : ℝ))
      (by norm_num) (by norm_num) fun k hk ↦ invSqrtEMTerm_abs_le hk
    have htail_lim : Tendsto (fun n : ℕ ↦ ∑' m : ℕ, invSqrtEMTerm (n + m)) atTop (𝓝 0) := by
      rcases htail.bound with ⟨B, hB⟩
      have hB' : ∀ᶠ n : ℕ in atTop,
          ‖∑' m : ℕ, invSqrtEMTerm (n + m)‖ ≤ B * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        filter_upwards [hB] with n hn
        simpa [show (1 : ℝ) - 7 / 2 = -(5 / 2 : ℝ) by norm_num, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)))] using hn
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hB' ?_)
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := B)).mul ht
    have hpow_lim : Tendsto (fun n : ℕ ↦ 1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop
      have h_eq : ∀ᶠ n : ℕ in atTop,
          1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ)) = (1 / 24 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
        ring
      rw [tendsto_congr' h_eq]
      simpa using (tendsto_const_nhds (x := (1 / 24 : ℝ))).mul ht
    have h_ev : ∀ᶠ n : ℕ in atTop,
        ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (k : ℝ))⁻¹ -
            (2 * Real.sqrt (n : ℝ) + 1 / (2 * Real.sqrt (n : ℝ))) =
          C - 1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ)) - ∑' m : ℕ, invSqrtEMTerm (n + m) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := invSqrtEM_finite_sum hn
      have h2 := tsum_shift_eq_sub hsum hn
      dsimp [C]
      linarith
    rw [tendsto_congr' h_ev]
    simpa using ((tendsto_const_nhds.sub hpow_lim).sub htail_lim)
  have heta_re : (eta2 (1 / 2 : ℂ)).re = (1 - Real.sqrt 2) * (riemannZeta (1 / 2 : ℂ)).re := by
    rw [eta2_eq_etaZeta_of_half.1]
    have h2pow : (2 : ℂ) ^ (1 - (1 / 2 : ℂ)) = (Real.sqrt 2 : ℂ) := by
      rw [show (1 : ℂ) - (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    rw [h2pow]
    have h1 : 1 - (Real.sqrt 2 : ℂ) = ((1 - Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  have heta_lim : Tendsto
      (fun M : ℕ ↦ ((1 + ∑ m ∈ Finset.range M, eta2Term m (1 / 2 : ℂ)) / 2).re)
      atTop (𝓝 (eta2 (1 / 2 : ℂ)).re) := by
    have hsum_e := summable_eta2Term (s := (1 / 2 : ℂ)) (by norm_num)
    have ht : Tendsto (fun M : ℕ ↦ (1 + ∑ m ∈ Finset.range M, eta2Term m (1 / 2 : ℂ)) / 2)
        atTop (𝓝 (eta2 (1 / 2 : ℂ))) := by
      rw [eta2_def]
      exact ((tendsto_const_nhds (x := (1 : ℂ))).add hsum_e.hasSum.tendsto_sum_nat).div_const 2
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have heta_alt : ∀ M : ℕ, 1 ≤ M →
      ((1 + ∑ m ∈ Finset.range M, eta2Term m (1 / 2 : ℂ)) / 2).re =
        (∑ k ∈ Finset.Icc 1 (2 * M), (Real.sqrt (k : ℝ))⁻¹ -
          Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 M, (Real.sqrt (k : ℝ))⁻¹) +
          (Real.sqrt ((2 * M + 1 : ℕ) : ℝ))⁻¹ / 2 := by
    intro M hM
    rw [eta2Term_finite_sum_eq M (1 / 2 : ℂ)]
    have hcast_k : ∀ k : ℕ, (((k : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))).re = (Real.sqrt (k : ℝ))⁻¹ := by
      intro k
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show -(1 / 2 : ℂ) = ((- (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hk0, Complex.ofReal_re, Real.rpow_neg hk0, Real.sqrt_eq_rpow]
    have h2pow : ((2 : ℂ) ^ (1 - (1 / 2 : ℂ))) = (Real.sqrt 2 : ℂ) := by
      rw [show (1 : ℂ) - (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have hdiv : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z ↦ by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    rw [hdiv, Complex.add_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re,
      h2pow, Complex.re_ofReal_mul, Complex.re_sum, hcast_k]
    have htail_re : (((2 * (M : ℝ) + 1 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))).re =
        (Real.sqrt ((2 * M + 1 : ℕ) : ℝ))⁻¹ := by
      rw [show ((2 * (M : ℝ) + 1 : ℝ) : ℂ) = (((2 * M + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
      exact hcast_k (2 * M + 1)
    rw [htail_re]
    ring
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hdiff_2M := hdiff_tend.comp htwo
  have htail_0 : Tendsto (fun M : ℕ ↦ (Real.sqrt ((2 * M + 1 : ℕ) : ℝ))⁻¹ / 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun M : ℕ ↦ Real.sqrt ((2 * M + 1 : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
          Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop))).congr (fun _ ↦ rfl)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq |>.div_const 2
  have hsqrt_0 : Tendsto (fun M : ℕ ↦
      1 / (2 * Real.sqrt ((2 * M : ℕ) : ℝ)) -
        Real.sqrt 2 * (1 / (2 * Real.sqrt (M : ℝ)))) atTop (𝓝 0) := by
    have hsq2M : Tendsto (fun M : ℕ ↦ Real.sqrt ((2 * M : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp htwo)).congr (fun _ ↦ rfl)
    have hsqM : Tendsto (fun M : ℕ ↦ Real.sqrt (M : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr (fun _ ↦ rfl)
    have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (2 * Real.sqrt ((2 * M : ℕ) : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hsq2M)
    have h2 : Tendsto (fun M : ℕ ↦ Real.sqrt 2 * ((1 : ℝ) / (2 * Real.sqrt (M : ℝ)))) atTop
        (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hsqM)
      simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt 2)).mul hsub
    simpa only [sub_zero] using h1.sub h2
  have heta_C : Tendsto
      (fun M : ℕ ↦ ((1 + ∑ m ∈ Finset.range M, eta2Term m (1 / 2 : ℂ)) / 2).re)
      atTop (𝓝 ((1 - Real.sqrt 2) * C)) := by
    have hev : ∀ᶠ M : ℕ in atTop,
        ((1 + ∑ m ∈ Finset.range M, eta2Term m (1 / 2 : ℂ)) / 2).re =
          ((∑ k ∈ Finset.Icc 1 (2 * M), (Real.sqrt (k : ℝ))⁻¹ -
              (2 * Real.sqrt ((2 * M : ℕ) : ℝ) + 1 / (2 * Real.sqrt ((2 * M : ℕ) : ℝ)))) -
            Real.sqrt 2 * (∑ k ∈ Finset.Icc 1 M, (Real.sqrt (k : ℝ))⁻¹ -
              (2 * Real.sqrt (M : ℝ) + 1 / (2 * Real.sqrt (M : ℝ))))) +
            (1 / (2 * Real.sqrt ((2 * M : ℕ) : ℝ)) -
              Real.sqrt 2 * (1 / (2 * Real.sqrt (M : ℝ)))) +
            (Real.sqrt ((2 * M + 1 : ℕ) : ℝ))⁻¹ / 2 := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [heta_alt M hM]
      have h2sq : 2 * Real.sqrt ((2 * M : ℕ) : ℝ) - Real.sqrt 2 * (2 * Real.sqrt (M : ℝ)) = 0 := by
        push_cast
        rw [Real.sqrt_mul (by norm_num)]
        ring
      linarith
    rw [tendsto_congr' hev]
    simpa [sub_mul, one_mul, add_zero] using
      ((hdiff_2M.sub (tendsto_const_nhds.mul hdiff_tend)).add hsqrt_0).add htail_0
  have heq := tendsto_nhds_unique heta_lim heta_C
  rw [heta_re] at heq
  have hne : (1 - Real.sqrt 2 : ℝ) ≠ 0 := by
    intro h
    have hsq : Real.sqrt 2 = 1 := by linarith
    have : (Real.sqrt 2) ^ 2 = 1 ^ 2 := by rw [hsq]
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  exact mul_left_cancel₀ hne heq.symm

/-- Full Euler–Maclaurin asymptotic expansion for Ramanujan's reciprocal square-root series
`\label{Ramanujan2}`:
$\sum_{k=1}^n \frac{1}{\sqrt{k}} = 2\sqrt{n} + \frac{1}{2\sqrt{n}} + \zeta(1/2) -
\frac{1}{24 n^{3/2}} + O\!\left(n^{-5/2}\right)$. -/
theorem sum_inv_sqrt_asymptotic :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
        (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re -
          1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ))))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hsum : Summable invSqrtEMTerm :=
    summable_tail_of_le (by norm_num) fun k hk ↦ invSqrtEMTerm_abs_le hk
  have htail := isBigO_tail_of_le (C := (15 / 16 : ℝ)) (q := (7 / 2 : ℝ))
    (by norm_num) (by norm_num) fun k hk ↦ invSqrtEMTerm_abs_le hk
  have hev : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
        (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re -
          1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ))))
      =ᶠ[atTop] fun n : ℕ ↦ -(∑' m : ℕ, invSqrtEMTerm (n + m)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := invSqrtEM_finite_sum hn
    have h2 := tsum_shift_eq_sub hsum hn
    have h3 := invSqrt_const_eq_zeta
    linarith
  refine IsBigO.congr' ?_ hev.symm EventuallyEq.rfl
  simpa [show (1 : ℝ) - 7 / 2 = -(5 / 2 : ℝ) by norm_num] using htail.neg_left

/-- Valid big-$O$ remainder bound for `\label{Ramanujan2}`:
$\sum_{k=1}^n \frac{1}{\sqrt{k}} - \left(2\sqrt{n} + \frac{1}{2\sqrt{n}} + \zeta(1/2)\right) =
O\!\left(n^{-3/2}\right)$. -/
theorem sum_inv_sqrt_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
        (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
        (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re))
      =ᶠ[atTop] fun n : ℕ ↦ -(1 / 24 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
        (∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
          (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re -
            1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  refine IsBigO.congr' (isBigO_add_const_mul_of_le (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)
    sum_inv_sqrt_asymptotic) h_eq.symm EventuallyEq.rfl

/-- Disproof of the printed $o(n^{-3/2})$ remainder in `main.tex` line 116 (`\label{Ramanujan2}`):
the remainder has a nonzero $-\frac{1}{24} n^{-3/2}$ leading term. -/
theorem sum_inv_sqrt_not_isLittleO :
    ¬ ((fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
        (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
        (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re))
      =ᶠ[atTop] fun n : ℕ ↦ -(1 / 24 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
        (∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ -
          (2 * Real.sqrt n + 1 / (2 * Real.sqrt n) + (riemannZeta (1 / 2 : ℂ)).re -
            1 / (24 * (n : ℝ) ^ (3 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  intro h
  exact not_isLittleO_add_const_mul_of_lt (by norm_num : -(1 / 24 : ℝ) ≠ 0)
    (by norm_num : (3 / 2 : ℝ) < 5 / 2) sum_inv_sqrt_asymptotic (h.congr' h_eq EventuallyEq.rfl)

/-! ### Ramanujan's Square-Root Sum (`\label{Ramanujan1}`) -/

private noncomputable def sqrtEMTerm (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, bernoulliKernel5 t * rpowDerivFun (105 / 32 : ℝ) (-(9 / 2 : ℝ)) k t

private lemma sqrtEMTerm_abs_le {k : ℕ} (hk : 1 ≤ k) :
    |sqrtEMTerm k| ≤ (35 / 128 : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖bernoulliKernel5 t * rpowDerivFun (105 / 32 : ℝ) (-(9 / 2 : ℝ)) k t‖ ≤
        (35 / 128 : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ)) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hq := abs_bernoulliKernel5_le ⟨ht.1.le, ht.2⟩
    have hle : (k : ℝ) ≤ (k : ℝ) + t := by linarith [ht.1]
    have hrpow : ((k : ℝ) + t) ^ (-(9 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(9 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk_pos hle (by norm_num)
    have hrhs_abs :
        |rpowDerivFun (105 / 32 : ℝ) (-(9 / 2 : ℝ)) k t| =
          (105 / 32 : ℝ) * ((k : ℝ) + t) ^ (-(9 / 2 : ℝ)) := by
      rw [rpowDerivFun_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 32),
        abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
    have hrhs_le :
        (105 / 32 : ℝ) * ((k : ℝ) + t) ^ (-(9 / 2 : ℝ)) ≤
          (105 / 32 : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, hrhs_abs]
    have hnn : 0 ≤ (105 / 32 : ℝ) * ((k : ℝ) + t) ^ (-(9 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht.1]) _)
    calc
      |bernoulliKernel5 t| * ((105 / 32 : ℝ) * ((k : ℝ) + t) ^ (-(9 / 2 : ℝ)))
          ≤ (1 / 12 : ℝ) * ((105 / 32 : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ))) :=
            mul_le_mul hq hrhs_le hnn (by norm_num)
      _ = (35 / 128 : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ)) := by ring
  simpa [sqrtEMTerm, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma sqrtEM_unit_step {k : ℕ} (hk : 1 ≤ k) :
    (Real.sqrt (k : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) / 2 -
        ((2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) -
          (2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ)) =
      ((1 / 24 : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ -
        (1 / 24 : ℝ) * (Real.sqrt (k : ℝ))⁻¹) -
      ((1 / 1920 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) -
        (1 / 1920 : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ))) + sqrtEMTerm k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h01 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun 1 (1 / 2 : ℝ) k)
        (rpowDerivFun (1 / 2 : ℝ) (-(1 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun 1 (1 / 2 : ℝ) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have h12 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun (1 / 2 : ℝ) (-(1 / 2 : ℝ)) k)
        (rpowDerivFun (-(1 / 4 : ℝ)) (-(3 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun (1 / 2 : ℝ) (-(1 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have h23 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun (-(1 / 4 : ℝ)) (-(3 / 2 : ℝ)) k)
        (rpowDerivFun (3 / 8 : ℝ) (-(5 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun (-(1 / 4 : ℝ)) (-(3 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have h34 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun (3 / 8 : ℝ) (-(5 / 2 : ℝ)) k)
        (rpowDerivFun (-(15 / 16 : ℝ)) (-(7 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun (3 / 8 : ℝ) (-(5 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have h45 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (rpowDerivFun (-(15 / 16 : ℝ)) (-(7 / 2 : ℝ)) k)
        (rpowDerivFun (105 / 32 : ℝ) (-(9 / 2 : ℝ)) k t) t := fun t ht ↦ by
    refine (hasDerivAt_rpowDerivFun (-(15 / 16 : ℝ)) (-(7 / 2 : ℝ)) hk ht).congr_deriv ?_
    simp only [rpowDerivFun_apply]
    norm_num
  have hstep := em_unit_step_five h01 h12 h23 h34 h45
    (continuousOn_rpowDerivFun (105 / 32 : ℝ) (-(9 / 2 : ℝ)) hk)
  have hint : ∫ t in (0 : ℝ)..1, rpowDerivFun 1 (1 / 2 : ℝ) k t =
      (2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) -
        (2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * ((k : ℝ) + x) ^ (3 / 2 : ℝ))
          (rpowDerivFun 1 (1 / 2 : ℝ) k t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : (k : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hd := ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos)).comp t
        ((hasDerivAt_id t).const_add (k : ℝ))).const_mul (2 / 3 : ℝ)
      refine hd.congr_deriv ?_
      rw [rpowDerivFun_apply, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_rpowDerivFun 1 (1 / 2 : ℝ) hk).intervalIntegrable_of_Icc zero_le_one)
    have h32_0 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h32_1 : ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
        ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [add_zero, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, h32_0, h32_1] at hftc
    linarith
  have hv0 : rpowDerivFun 1 (1 / 2 : ℝ) k 0 = Real.sqrt (k : ℝ) := by
    rw [rpowDerivFun_apply, add_zero, one_mul, Real.sqrt_eq_rpow]
  have hv1 : rpowDerivFun 1 (1 / 2 : ℝ) k 1 = Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [rpowDerivFun_apply, one_mul, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.sqrt_eq_rpow]
  have hd0 : rpowDerivFun (1 / 2 : ℝ) (-(1 / 2 : ℝ)) k 0 / 12 =
      (1 / 24 : ℝ) * (Real.sqrt (k : ℝ))⁻¹ := by
    rw [rpowDerivFun_apply, add_zero, Real.rpow_neg hk_pos.le, Real.sqrt_eq_rpow]; ring
  have hd1 : rpowDerivFun (1 / 2 : ℝ) (-(1 / 2 : ℝ)) k 1 / 12 =
      (1 / 24 : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [rpowDerivFun_apply, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hk1_pos.le, Real.sqrt_eq_rpow]; ring
  have h3_0 : rpowDerivFun (3 / 8 : ℝ) (-(5 / 2 : ℝ)) k 0 / 720 =
      (1 / 1920 : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [rpowDerivFun_apply, add_zero]; ring
  have h3_1 : rpowDerivFun (3 / 8 : ℝ) (-(5 / 2 : ℝ)) k 1 / 720 =
      (1 / 1920 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [rpowDerivFun_apply, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]; ring
  rw [hint, hv0, hv1] at hstep
  dsimp [sqrtEMTerm]
  linarith

private lemma sqrtEM_finite_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ) -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n +
          1 / (24 * Real.sqrt n) - 1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ))) =
      (-(2 / 3 : ℝ) + 1 / 2 - 1 / 24 + 1 / 1920) + ∑ k ∈ Finset.Icc 1 (n - 1), sqrtEMTerm k := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Real.sqrt_one]
    ring
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h_icc_left :
        ∑ k ∈ Finset.Icc 1 (m + 1), Real.sqrt (k : ℝ) =
          ∑ k ∈ Finset.Icc 1 m, Real.sqrt (k : ℝ) + Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega) _
    have h_icc_right :
        ∑ k ∈ Finset.Icc 1 (m + 1 - 1), sqrtEMTerm k =
          ∑ k ∈ Finset.Icc 1 (m - 1), sqrtEMTerm k + sqrtEMTerm m := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (a := 1) (b := m - 1) (by omega)]
      rw [show m - 1 + 1 = m by omega]
    rw [h_icc_left, h_icc_right]
    have hstep := sqrtEM_unit_step hm
    have hpow_m : ((m : ℝ) ^ (5 / 2 : ℝ))⁻¹ = (m : ℝ) ^ (-(5 / 2 : ℝ)) :=
      (Real.rpow_neg hm_pos.le (5 / 2)).symm
    have hpow_m1 : (((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) :=
      (Real.rpow_neg hm1_pos.le (5 / 2)).symm
    have h1 : 1 / (1920 * (m : ℝ) ^ (5 / 2 : ℝ)) =
        (1 / 1920 : ℝ) * (m : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [← hpow_m]; ring
    have h2 : 1 / (1920 * ((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) =
        (1 / 1920 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [← hpow_m1]; ring
    have h3 : 1 / (24 * Real.sqrt (m : ℝ)) = (1 / 24 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ := by ring
    have h4 : 1 / (24 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
        (1 / 24 : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by ring
    linarith

private lemma sqrt_const_eq_zeta :
    (-(2 / 3 : ℝ) + 1 / 2 - 1 / 24 + 1 / 1920 : ℝ) + ∑' k : ℕ, sqrtEMTerm (k + 1) =
      (riemannZeta (-(1 / 2 : ℂ))).re := by
  let C : ℝ := (-(2 / 3 : ℝ) + 1 / 2 - 1 / 24 + 1 / 1920 : ℝ) + ∑' k : ℕ, sqrtEMTerm (k + 1)
  have hsum : Summable sqrtEMTerm :=
    summable_tail_of_le (by norm_num) fun k hk ↦ sqrtEMTerm_abs_le hk
  have hdiff_tend : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ) -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n))
      atTop (𝓝 C) := by
    have htail := isBigO_tail_of_le (C := (35 / 128 : ℝ)) (q := (9 / 2 : ℝ))
      (by norm_num) (by norm_num) fun k hk ↦ sqrtEMTerm_abs_le hk
    have htail_lim : Tendsto (fun n : ℕ ↦ ∑' m : ℕ, sqrtEMTerm (n + m)) atTop (𝓝 0) := by
      rcases htail.bound with ⟨B, hB⟩
      have hB' : ∀ᶠ n : ℕ in atTop,
          ‖∑' m : ℕ, sqrtEMTerm (n + m)‖ ≤ B * (n : ℝ) ^ (-(7 / 2 : ℝ)) := by
        filter_upwards [hB] with n hn
        simpa [show (1 : ℝ) - 9 / 2 = -(7 / 2 : ℝ) by norm_num, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-(7 / 2 : ℝ)))] using hn
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hB' ?_)
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := B)).mul ht
    have hsqN : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr (fun _ ↦ rfl)
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / (24 * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 24) hsqN)
    have hpow_lim : Tendsto (fun n : ℕ ↦ 1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp tendsto_natCast_atTop_atTop
      have h_eq : ∀ᶠ n : ℕ in atTop,
          1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ)) = (1 / 1920 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
        ring
      rw [tendsto_congr' h_eq]
      simpa using (tendsto_const_nhds (x := (1 / 1920 : ℝ))).mul ht
    have h_ev : ∀ᶠ n : ℕ in atTop,
        ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ) -
            ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n) =
          C + 1 / (24 * Real.sqrt (n : ℝ)) - 1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ)) -
            ∑' m : ℕ, sqrtEMTerm (n + m) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := sqrtEM_finite_sum hn
      have h2 := tsum_shift_eq_sub hsum hn
      dsimp [C]
      linarith
    rw [tendsto_congr' h_ev]
    simpa using (((tendsto_const_nhds.add hinv_lim).sub hpow_lim).sub htail_lim)
  have heta_re :
      (eta2 (-(1 / 2 : ℂ))).re = (1 - 2 * Real.sqrt 2) * (riemannZeta (-(1 / 2 : ℂ))).re := by
    rw [eta2_eq_etaZeta_of_half.2]
    have h2pow : (2 : ℂ) ^ (1 - (-(1 / 2 : ℂ))) = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
      have h32 : (1 : ℂ) - -(1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h32, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h2pow]
    have h1 : 1 - ((2 * Real.sqrt 2 : ℝ) : ℂ) = ((1 - 2 * Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  have heta_lim : Tendsto
      (fun M : ℕ ↦ ((1 + ∑ m ∈ Finset.range M, eta2Term m (-(1 / 2 : ℂ))) / 2).re)
      atTop (𝓝 (eta2 (-(1 / 2 : ℂ))).re) := by
    have hsum_e := summable_eta2Term (s := -(1 / 2 : ℂ)) (by norm_num)
    have ht : Tendsto (fun M : ℕ ↦ (1 + ∑ m ∈ Finset.range M, eta2Term m (-(1 / 2 : ℂ))) / 2)
        atTop (𝓝 (eta2 (-(1 / 2 : ℂ)))) := by
      rw [eta2_def]
      exact ((tendsto_const_nhds (x := (1 : ℂ))).add hsum_e.hasSum.tendsto_sum_nat).div_const 2
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have heta_alt : ∀ M : ℕ, 1 ≤ M →
      ((1 + ∑ m ∈ Finset.range M, eta2Term m (-(1 / 2 : ℂ))) / 2).re =
        (∑ k ∈ Finset.Icc 1 (2 * M), Real.sqrt (k : ℝ) -
          2 * Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 M, Real.sqrt (k : ℝ)) +
          Real.sqrt ((2 * M + 1 : ℕ) : ℝ) / 2 := by
    intro M hM
    rw [eta2Term_finite_sum_eq M (-(1 / 2 : ℂ))]
    have hcast_k : ∀ k : ℕ, (((k : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ)))).re = Real.sqrt (k : ℝ) := by
      intro k
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [neg_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hk0, Complex.ofReal_re, Real.sqrt_eq_rpow]
    have h2pow : ((2 : ℂ) ^ (1 - (-(1 / 2 : ℂ)))) = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
      have h32 : (1 : ℂ) - -(1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h32, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hdiv : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z ↦ by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    rw [hdiv, Complex.add_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re,
      h2pow, Complex.re_ofReal_mul, Complex.re_sum, hcast_k]
    have htail_re : (((2 * (M : ℝ) + 1 : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ)))).re =
        Real.sqrt ((2 * M + 1 : ℕ) : ℝ) := by
      rw [show ((2 * (M : ℝ) + 1 : ℝ) : ℂ) = (((2 * M + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
      exact hcast_k (2 * M + 1)
    rw [htail_re]
    ring
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hdiff_2M := hdiff_tend.comp htwo
  have hsqrt_diff : Tendsto
      (fun M : ℕ ↦ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) / 2 - Real.sqrt ((2 * M : ℕ) : ℝ) / 2)
      atTop (𝓝 0) := by
    have h_eq : ∀ᶠ M : ℕ in atTop,
        Real.sqrt ((2 * M + 1 : ℕ) : ℝ) / 2 - Real.sqrt ((2 * M : ℕ) : ℝ) / 2 =
          1 / (2 * (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) + Real.sqrt ((2 * M : ℕ) : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hpos1 : 0 ≤ ((2 * M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpos2 : 0 ≤ ((2 * M : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsum_pos : 0 < Real.sqrt ((2 * M + 1 : ℕ) : ℝ) + Real.sqrt ((2 * M : ℕ) : ℝ) := by
        positivity
      have hsq1 : Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * Real.sqrt ((2 * M + 1 : ℕ) : ℝ) =
          ((2 * M + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hpos1
      have hsq2 : Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) =
          ((2 * M : ℕ) : ℝ) := Real.mul_self_sqrt hpos2
      have hdiff_sq :
          (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) - Real.sqrt ((2 * M : ℕ) : ℝ)) *
            (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) + Real.sqrt ((2 * M : ℕ) : ℝ)) = 1 := by
        have hsub_nat : ((2 * M + 1 : ℕ) : ℝ) - ((2 * M : ℕ) : ℝ) = 1 := by push_cast; ring
        nlinarith
      field_simp [hsum_pos.ne']
      linarith
    rw [tendsto_congr' h_eq]
    have hsq2M1 : Tendsto (fun M : ℕ ↦ Real.sqrt ((2 * M + 1 : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
          Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop))).congr (fun _ ↦ rfl)
    have hsq2M : Tendsto (fun M : ℕ ↦ Real.sqrt ((2 * M : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp htwo)).congr (fun _ ↦ rfl)
    exact tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (hsq2M1.atTop_add_atTop hsq2M))
  have heta_C : Tendsto
      (fun M : ℕ ↦ ((1 + ∑ m ∈ Finset.range M, eta2Term m (-(1 / 2 : ℂ))) / 2).re)
      atTop (𝓝 ((1 - 2 * Real.sqrt 2) * C)) := by
    have hev : ∀ᶠ M : ℕ in atTop,
        ((1 + ∑ m ∈ Finset.range M, eta2Term m (-(1 / 2 : ℂ))) / 2).re =
          ((∑ k ∈ Finset.Icc 1 (2 * M), Real.sqrt (k : ℝ) -
              ((2 / 3 : ℝ) * ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) +
                (1 / 2 : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ))) -
            2 * Real.sqrt 2 * (∑ k ∈ Finset.Icc 1 M, Real.sqrt (k : ℝ) -
              ((2 / 3 : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) + (1 / 2 : ℝ) * Real.sqrt (M : ℝ)))) +
            (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) / 2 - Real.sqrt ((2 * M : ℕ) : ℝ) / 2) := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [heta_alt M hM]
      have hlead :
          (2 / 3 : ℝ) * ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) -
            2 * Real.sqrt 2 * ((2 / 3 : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ)) = 0 := by
        push_cast
        rw [Real.sqrt_mul (by norm_num)]
        ring
      have hhalf :
          (1 / 2 : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) -
            2 * Real.sqrt 2 * ((1 / 2 : ℝ) * Real.sqrt (M : ℝ)) =
              -(Real.sqrt ((2 * M : ℕ) : ℝ) / 2) := by
        push_cast
        rw [Real.sqrt_mul (by norm_num)]
        ring
      linarith
    rw [tendsto_congr' hev]
    simpa [sub_mul, one_mul, add_zero] using
      (hdiff_2M.sub (tendsto_const_nhds.mul hdiff_tend)).add hsqrt_diff
  have heq := tendsto_nhds_unique heta_lim heta_C
  rw [heta_re] at heq
  have hne : (1 - 2 * Real.sqrt 2 : ℝ) ≠ 0 := by
    intro h
    have hsq : Real.sqrt 2 = 1 / 2 := by linarith
    have : (Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hsq]
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  exact mul_left_cancel₀ hne heq.symm

/-- Full Euler–Maclaurin asymptotic expansion for Ramanujan's square-root series
`\label{Ramanujan1}`:
$\sum_{k=1}^n \sqrt{k} = \frac{2}{3}n\sqrt{n} + \frac{1}{2}\sqrt{n} -
\frac{\zeta(3/2)}{4\pi} + \frac{1}{24\sqrt{n}} - \frac{1}{1920 n^{5/2}} +
O\!\left(n^{-7/2}\right)$. -/
theorem sum_sqrt_asymptotic :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
          (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n) -
          1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ))))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 2 : ℝ)) := by
  have hsum : Summable sqrtEMTerm :=
    summable_tail_of_le (by norm_num) fun k hk ↦ sqrtEMTerm_abs_le hk
  have htail := isBigO_tail_of_le (C := (35 / 128 : ℝ)) (q := (9 / 2 : ℝ))
    (by norm_num) (by norm_num) fun k hk ↦ sqrtEMTerm_abs_le hk
  have hev : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
          (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n) -
          1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ))))
      =ᶠ[atTop] fun n : ℕ ↦ -(∑' m : ℕ, sqrtEMTerm (n + m)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := sqrtEM_finite_sum hn
    have h2 := tsum_shift_eq_sub hsum hn
    have h3 := sqrt_const_eq_zeta
    rw [riemannZeta_neg_one_half_re, neg_div] at h3
    linarith
  refine IsBigO.congr' ?_ hev.symm EventuallyEq.rfl
  simpa [show (1 : ℝ) - 9 / 2 = -(7 / 2 : ℝ) by norm_num] using htail.neg_left

/-- Valid big-$O$ remainder bound for `\label{Ramanujan1}`:
$\sum_{k=1}^n \sqrt{k} - \left(\frac{2}{3}n\sqrt{n} + \frac{1}{2}\sqrt{n} -
\frac{\zeta(3/2)}{4\pi} + \frac{1}{24\sqrt{n}}\right) = O\!\left(n^{-5/2}\right)$. -/
theorem sum_sqrt_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
          (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n)))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have h_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
          (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n)))
      =ᶠ[atTop] fun n : ℕ ↦ -(1 / 1920 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) +
        (∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
          ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
            (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n) -
            1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  refine IsBigO.congr' (isBigO_add_const_mul_of_le (by norm_num : (5 / 2 : ℝ) ≤ 7 / 2)
    sum_sqrt_asymptotic) h_eq.symm EventuallyEq.rfl

/-- Disproof of the printed $o(n^{-5/2})$ remainder in `main.tex` line 107 (`\label{Ramanujan1}`):
the remainder has a nonzero $-\frac{1}{1920} n^{-5/2}$ leading term. -/
theorem sum_sqrt_not_isLittleO :
    ¬ ((fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
          (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have h_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
        ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
          (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n)))
      =ᶠ[atTop] fun n : ℕ ↦ -(1 / 1920 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) +
        (∑ k ∈ Finset.Icc 1 n, Real.sqrt k -
          ((2 / 3 : ℝ) * n * Real.sqrt n + (1 / 2 : ℝ) * Real.sqrt n -
            (riemannZeta (3 / 2 : ℂ)).re / (4 * π) + 1 / (24 * Real.sqrt n) -
            1 / (1920 * (n : ℝ) ^ (5 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  intro h
  exact not_isLittleO_add_const_mul_of_lt (by norm_num : -(1 / 1920 : ℝ) ≠ 0)
    (by norm_num : (5 / 2 : ℝ) < 7 / 2) sum_sqrt_asymptotic (h.congr' h_eq EventuallyEq.rfl)

end Papers.arxiv_2205_15017
