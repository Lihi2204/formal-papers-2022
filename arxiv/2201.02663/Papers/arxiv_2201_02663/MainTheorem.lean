module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Kalyabin, "Remainder in Modified
   Mertens Formula and Ramanujan Inequality", arXiv:2201.02663 (v1),
   https://arxiv.org/abs/2201.02663. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.Defs
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.NicolasOscillation
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.RobinCriterion
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta
public import Papers.arxiv_2201_02663.ExtremalPrimeFactorizationTail
public import Papers.arxiv_2201_02663.PrimePowerTail

import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.LiminfLimsup

/-!
# Main Theorem and Discrete Criteria

This module formalizes Section 3 (the proof of the Main Theorem), the Main Theorem of Section 1
(`(1.8)`–`(1.10)`), and Section 4, Remark 1 (discrete prime-sequence formulations) of Gennadiy
Kalyabin, *Remainder in Modified Mertens Formula and Ramanujan Inequality* (`arXiv:2201.02663v1`).
Section 4, Remark 2, the Corollary `(4.2)`–`(4.6)`, and the compiled-source discrepancy witnesses
live in `Papers.arxiv_2201_02663.PrimeReciprocalCorollary`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_02663`:
* Conditions `(1.8)`–`(1.10)` and discrete variants:
  `ModifiedMertensUpperBound`, `ModifiedMertensLowerBound`, `modifiedMertensScaled`,
  `modifiedMertensLimsup`, `ModifiedMertensLimsupFinite`, `DiscreteModifiedMertensUpperBound`,
  `DiscreteModifiedMertensLowerBound`, `discreteModifiedMertensLimsup`.
* Under standard Lean axioms core theorems:
  `riemannHypothesis_of_modifiedMertensUpperBound`,
  `riemannHypothesis_of_modifiedMertensLowerBound`,
  `modifiedMertensUpperBound_of_modifiedMertensLimsup_lt_top`,
  `riemannHypothesis_of_modifiedMertensLimsup_lt_top`,
  `modifiedMertensUpperBound_iff_discrete`, `modifiedMertensLowerBound_iff_discrete`,
  `modifiedMertensLimsup_le_iff_discrete_le`, `modifiedMertensLimsup_lt_top_iff_discrete`,
  `infinite_modifiedMertensRem_nth_prime_gt_of_lt_limsup`,
  `not_ramanujanInequality_of_two_sqrt_two_lt_limsup`,
  `modifiedMertensLimsup_le_two_sqrt_two_of_ramanujanInequality`,
  `ramanujanInequality_imp_riemannHypothesis`, `robinInequality_imp_riemannHypothesis`,
  `modifiedMertensUpperBound_of_riemannHypothesis`,
  `modifiedMertensLowerBound_of_riemannHypothesis`,
  `riemannHypothesis_iff_modifiedMertensUpperBound`,
  `riemannHypothesis_iff_modifiedMertensLowerBound`.
* Main Theorem and spectral gap (using `PaperLib.Nat.robinInequality_of_rh` for `RH → RRI`):
  `robinInequality_iff_riemannHypothesis`, `ramanujanInequality_iff_riemannHypothesis`,
  `robinInequality_iff_ramanujanInequality`, `robinInequality_iff_modifiedMertensUpperBound`,
  `robinInequality_iff_modifiedMertensLowerBound`,
  `robinInequality_iff_modifiedMertensLimsup_lt_top`,
  `modifiedMertensLimsup_le_two_sqrt_two_of_lt_top`,
  `not_two_sqrt_two_lt_modifiedMertensLimsup_lt_top`, `main_theorem`,
  `robinInequality_iff_discrete_conditions`,
  `discreteModifiedMertensLimsup_le_two_sqrt_two_of_lt_top`.

## Source correspondence

* `arXiv:2201.02663v1`, Section 1, Theorem `(1.8)`–`(1.10)`: `ModifiedMertensUpperBound`,
  `ModifiedMertensLowerBound`, `modifiedMertensLimsup`, `ModifiedMertensLimsupFinite`,
  `robinInequality_iff_modifiedMertensUpperBound`, `robinInequality_iff_modifiedMertensLowerBound`,
  `robinInequality_iff_modifiedMertensLimsup_lt_top`,
  `modifiedMertensLimsup_le_two_sqrt_two_of_lt_top`,
  `not_two_sqrt_two_lt_modifiedMertensLimsup_lt_top`, `main_theorem`.
* `arXiv:2201.02663v1`, Section 3, Sufficiency & Necessity `(3.1)`–`(3.3)`:
  `riemannHypothesis_of_modifiedMertensUpperBound`,
  `riemannHypothesis_of_modifiedMertensLowerBound`,
  `modifiedMertensUpperBound_of_modifiedMertensLimsup_lt_top`,
  `riemannHypothesis_of_modifiedMertensLimsup_lt_top`,
  `infinite_modifiedMertensRem_nth_prime_gt_of_lt_limsup`,
  `not_ramanujanInequality_of_two_sqrt_two_lt_limsup`,
  `modifiedMertensLimsup_le_two_sqrt_two_of_ramanujanInequality`,
  `modifiedMertensUpperBound_of_riemannHypothesis`,
  `modifiedMertensLowerBound_of_riemannHypothesis`.
* `arXiv:2201.02663v1`, Section 4, Remark 1: `DiscreteModifiedMertensUpperBound`,
  `DiscreteModifiedMertensLowerBound`, `discreteModifiedMertensLimsup`,
  `modifiedMertensUpperBound_iff_discrete`, `modifiedMertensLowerBound_iff_discrete`,
  `modifiedMertensLimsup_le_iff_discrete_le`, `modifiedMertensLimsup_lt_top_iff_discrete`,
  `robinInequality_iff_discrete_conditions`,
  `discreteModifiedMertensLimsup_le_two_sqrt_two_of_lt_top`.

## Formalization Notes

See `README.md#formalization-notes` and `PrimeReciprocalCorollary.lean` for the real-valued
domain $x \ge 3$ of $\log\log\theta(x)$ vs. printed $x > 1$ in `(1.8)`–`(1.9)`, and the corrected
logarithmic exponent in `(3.3)`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2201_02663

/-! ### Private `EReal` `limsup` and Prime-Interval Helpers -/

private lemma ereal_exists_between_coe_real {a b : EReal} (h : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  cases a using EReal.rec with
  | bot =>
    cases b using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe x =>
    cases b using EReal.rec with
    | bot => exact absurd h (not_lt_of_ge bot_le)
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp h
      exact ⟨(x + y) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma ereal_limsup_lt_top_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Filter.limsup (fun a ↦ (f a : EReal)) l < (⊤ : EReal) ↔
      ∃ M : ℝ, ∀ᶠ a in l, f a ≤ M := by
  constructor
  · intro hlt
    obtain ⟨y, hy1, _⟩ := ereal_exists_between_coe_real hlt
    have hev : ∀ᶠ a in l, (f a : EReal) < (y : EReal) :=
      Filter.eventually_lt_of_limsup_lt hy1
    exact ⟨y, hev.mono fun a ha ↦ (EReal.coe_lt_coe_iff.mp ha).le⟩
  · rintro ⟨M, hM⟩
    exact (Filter.limsup_le_of_le (by isBoundedDefault)
      (hM.mono fun a ha ↦ EReal.coe_le_coe_iff.mpr ha)).trans_lt (EReal.coe_lt_top M)

private lemma ereal_limsup_le_coe_iff {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ} :
    Filter.limsup (fun a ↦ (f a : EReal)) l ≤ (c : EReal) ↔
      ∀ M : ℝ, c < M → ∀ᶠ a in l, f a ≤ M := by
  rw [Filter.limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)]
  constructor
  · intro h M hM
    exact (h (M : EReal) (EReal.coe_lt_coe_iff.mpr hM)).mono fun a ha ↦
      EReal.coe_le_coe_iff.mp ha
  · intro h y hy
    cases y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Filter.Eventually.of_forall fun _ ↦ le_top
    | coe M =>
      exact (h M (EReal.coe_lt_coe_iff.mp hy)).mono fun a ha ↦ EReal.coe_le_coe_iff.mpr ha

private lemma ereal_frequently_gt_of_coe_lt_limsup {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : (c : EReal) < Filter.limsup (fun a ↦ (f a : EReal)) l) :
    ∃ᶠ a in l, c < f a :=
  (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) h).mono fun _ ha ↦
    EReal.coe_lt_coe_iff.mp ha

private lemma tendsto_nth_prime_succ_div :
    Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime (k + 1) : ℝ) / (Nat.nth Nat.Prime k : ℝ))
      atTop (𝓝 1) := by
  obtain ⟨C₁, _, hgap⟩ := PaperLib.Nat.exists_nth_prime_succ_sub_lt_div_log
  have hlog : Tendsto (fun k : ℕ ↦ C₁ / Real.log (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_nth_prime_real)
  have hupper : Tendsto (fun k : ℕ ↦ 1 + C₁ / Real.log (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun k ↦ ?_) (Filter.Eventually.of_forall fun k ↦ ?_)
  · have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hle : (Nat.nth Nat.Prime k : ℝ) ≤ (Nat.nth Nat.Prime (k + 1) : ℝ) :=
      Nat.cast_le.mpr (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)).le
    exact (one_le_div hp_pos).mpr hle
  · have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hg := hgap k
    rw [div_le_iff₀ hp_pos]
    have hmul : (1 + C₁ / Real.log (Nat.nth Nat.Prime k : ℝ)) * (Nat.nth Nat.Prime k : ℝ) =
        (Nat.nth Nat.Prime k : ℝ) +
          C₁ * (Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ) := by ring
    linarith

private lemma tendsto_sqrt_mul_log_nth_prime_succ_div :
    Tendsto (fun k : ℕ ↦
        (Real.sqrt (Nat.nth Nat.Prime (k + 1) : ℝ) * Real.log (Nat.nth Nat.Prime (k + 1) : ℝ)) /
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun k : ℕ ↦
      Real.sqrt ((Nat.nth Nat.Prime (k + 1) : ℝ) / (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto (x := (1 : ℝ))).comp tendsto_nth_prime_succ_div
  have hlog_ratio : Tendsto (fun k : ℕ ↦
      Real.log ((Nat.nth Nat.Prime (k + 1) : ℝ) / (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_nth_prime_succ_div
  have hlog_div : Tendsto (fun k : ℕ ↦
      Real.log (Nat.nth Nat.Prime (k + 1) : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ))
      atTop (𝓝 1) := by
    have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_nth_prime_real
    have h1 : Tendsto (fun k : ℕ ↦
        1 + Real.log ((Nat.nth Nat.Prime (k + 1) : ℝ) / (Nat.nth Nat.Prime k : ℝ)) /
          Real.log (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hlog_ratio.div_atTop hlog_atTop)
    refine h1.congr fun k ↦ ?_
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hp1_pos : (0 : ℝ) < (Nat.nth Nat.Prime (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime (k + 1)).pos
    have hlog_ne : Real.log (Nat.nth Nat.Prime k : ℝ) ≠ 0 :=
      (Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)).ne'
    rw [Real.log_div hp1_pos.ne' hp_pos.ne']
    field_simp [hlog_ne]
    ring
  have hprod : Tendsto (fun k : ℕ ↦
      Real.sqrt ((Nat.nth Nat.Prime (k + 1) : ℝ) / (Nat.nth Nat.Prime k : ℝ)) *
        (Real.log (Nat.nth Nat.Prime (k + 1) : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 1) := by
    simpa only [one_mul] using hsqrt.mul hlog_div
  refine hprod.congr fun k ↦ ?_
  rw [Real.sqrt_div (Nat.cast_nonneg (Nat.nth Nat.Prime (k + 1)))]
  ring

private lemma exists_nth_prime_mem_Ico {x : ℝ} (hx : 3 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧
      x ∈ Set.Ico (Nat.nth Nat.Prime k : ℝ) (Nat.nth Nat.Prime (k + 1) : ℝ) := by
  have hfl3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hpc : 2 ≤ Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    have hle : Nat.count Nat.Prime 4 ≤ Nat.count Nat.Prime (⌊x⌋₊ + 1) :=
      Nat.count_monotone Nat.Prime (by omega)
    have h4 : Nat.count Nat.Prime 4 = 2 := by decide
    omega
  set k : ℕ := Nat.count Nat.Prime (⌊x⌋₊ + 1) - 1
  have hk1 : 1 ≤ k := by omega
  have hsucc : k + 1 = Nat.count Nat.Prime (⌊x⌋₊ + 1) := by omega
  have hlt_count : k < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by omega
  have hpk_le : Nat.nth Nat.Prime k ≤ ⌊x⌋₊ := by
    have h : Nat.nth Nat.Prime k < ⌊x⌋₊ + 1 := Nat.nth_lt_of_lt_count hlt_count
    omega
  have hfl_lt : ⌊x⌋₊ < Nat.nth Nat.Prime (k + 1) := by
    have h : ⌊x⌋₊ + 1 ≤ Nat.nth Nat.Prime (k + 1) := by
      rw [hsucc]
      exact Nat.le_nth_count Nat.infinite_setOfPred_prime (⌊x⌋₊ + 1)
    omega
  refine ⟨k, hk1, (Nat.cast_le.mpr hpk_le).trans (Nat.floor_le (by linarith)), ?_⟩
  exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hfl_lt)

private lemma nth_prime_succ_le_two_mul (k : ℕ) :
    (Nat.nth Nat.Prime (k + 1) : ℝ) ≤ 2 * (Nat.nth Nat.Prime k : ℝ) := by
  obtain ⟨q, hq_pr, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) (Nat.prime_nth_prime k).ne_zero
  have hlt : k < Nat.count Nat.Prime q := by
    by_contra hle
    push Not at hle
    have h1 : q ≤ Nat.nth Nat.Prime k := by
      rw [← Nat.nth_count hq_pr]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
    omega
  have hnext : Nat.nth Nat.Prime (k + 1) ≤ q := by
    calc Nat.nth Nat.Prime (k + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
      _ = q := Nat.nth_count hq_pr
  exact_mod_cast hnext.trans hq_le

private lemma bounded_modifiedMertensRem_on_Icc {a b : ℝ} (ha : 3 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Set.Icc a b, |PaperLib.EulerProduct.modifiedMertensRem x| ≤ B := by
  let K : ℕ := ⌊max a b⌋₊ + 2
  set B : ℝ :=
    1 + ∑ k ∈ Finset.range K, |PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)|
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range K,
        |PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨B, hB_pos, fun x hx ↦ ?_⟩
  obtain ⟨k, _, hxk⟩ := exists_nth_prime_mem_Ico (ha.trans hx.1)
  have hk_lt : k < K := by
    have hpk_le : (Nat.nth Nat.Prime k : ℝ) ≤ max a b :=
      hxk.1.trans (hx.2.trans (le_max_right a b))
    have hk_le_pk : k ≤ Nat.nth Nat.Prime k :=
      (Nat.le_add_right k 2).trans (Nat.add_two_le_nth_prime k)
    have hk_le_fl : k ≤ ⌊max a b⌋₊ := Nat.le_floor ((Nat.cast_le.mpr hk_le_pk).trans hpk_le)
    omega
  rw [PaperLib.EulerProduct.modifiedMertensRem_eq_of_mem_Ico_nth_prime hxk]
  have hsingle := Finset.single_le_sum
    (f := fun j ↦ |PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime j)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk_lt)
  linarith

private lemma tendsto_inv_sqrt_mul_log_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ (Real.sqrt x * Real.log x)⁻¹ / x ^ (-(1 / 2 : ℝ) + ε))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (x ^ ε * Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hε).atTop_mul_atTop₀ Real.tendsto_log_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  rw [Real.sqrt_eq_rpow, Real.rpow_add hx0, Real.rpow_neg hx0.le]
  field_simp [hlog, (Real.rpow_pos_of_pos hx0 (1 / 2)).ne', (Real.rpow_pos_of_pos hx0 ε).ne']

private lemma rpow_nth_prime_le_two_mul_of_mem_Ico {k : ℕ} {x ε : ℝ} (hx : 3 ≤ x) (hε : 0 < ε)
    (hxk : x ∈ Set.Ico (Nat.nth Nat.Prime k : ℝ) (Nat.nth Nat.Prime (k + 1) : ℝ)) :
    (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤ 2 * x ^ (-(1 / 2 : ℝ) + ε) := by
  have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hx_pos : 0 < x := by linarith
  have hx_le_two : x ≤ 2 * (Nat.nth Nat.Prime k : ℝ) :=
    hxk.2.le.trans (nth_prime_succ_le_two_mul k)
  rcases le_or_gt 0 (-(1 / 2 : ℝ) + ε) with hexp | hexp
  · calc (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
        ≤ x ^ (-(1 / 2 : ℝ) + ε) := Real.rpow_le_rpow hpk_pos.le hxk.1 hexp
      _ ≤ 2 * x ^ (-(1 / 2 : ℝ) + ε) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) one_le_two
  · have h1 : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (-(1 / 2 : ℝ) + ε) ≤
        x ^ (-(1 / 2 : ℝ) + ε) := Real.rpow_le_rpow_of_nonpos hx_pos hx_le_two hexp.le
    rw [Real.mul_rpow zero_le_two hpk_pos.le] at h1
    have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2mul := mul_le_mul_of_nonneg_right h2pow
      (Real.rpow_nonneg hpk_pos.le (-(1 / 2 : ℝ) + ε))
    linarith

/-! ### Section 1 `(1.8)`–`(1.10)`: Condition Predicates and `EReal` Limit Superior -/

/-- Upper-bound condition `(1.8)` on the modified Mertens remainder $Q(x)$ on its real-valued
domain $x \ge 3$: for every $\varepsilon > 0$ there exists $C > 0$ such that
$Q(x) < C x^{-1/2 + \varepsilon}$ for all $x \ge 3$. -/
def ModifiedMertensUpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    PaperLib.EulerProduct.modifiedMertensRem x < C * x ^ (-(1 / 2 : ℝ) + ε)

/-- Definitional unfolding of `ModifiedMertensUpperBound`. -/
theorem modifiedMertensUpperBound_def :
    ModifiedMertensUpperBound =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
        PaperLib.EulerProduct.modifiedMertensRem x < C * x ^ (-(1 / 2 : ℝ) + ε) := by
  rfl

/-- Logical characterization of `ModifiedMertensUpperBound`. -/
@[simp, grind =]
theorem modifiedMertensUpperBound_iff :
    ModifiedMertensUpperBound ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
        PaperLib.EulerProduct.modifiedMertensRem x < C * x ^ (-(1 / 2 : ℝ) + ε) := by
  rfl

/-- Lower-bound condition `(1.9)` on the modified Mertens remainder $Q(x)$ on its real-valued
domain $x \ge 3$: for every $\varepsilon > 0$ there exists $C > 0$ such that
$Q(x) > -C x^{-1/2 + \varepsilon}$ for all $x \ge 3$. -/
def ModifiedMertensLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    -(C * x ^ (-(1 / 2 : ℝ) + ε)) < PaperLib.EulerProduct.modifiedMertensRem x

/-- Definitional unfolding of `ModifiedMertensLowerBound`. -/
theorem modifiedMertensLowerBound_def :
    ModifiedMertensLowerBound =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
        -(C * x ^ (-(1 / 2 : ℝ) + ε)) < PaperLib.EulerProduct.modifiedMertensRem x := by
  rfl

/-- Logical characterization of `ModifiedMertensLowerBound`. -/
@[simp, grind =]
theorem modifiedMertensLowerBound_iff :
    ModifiedMertensLowerBound ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
        -(C * x ^ (-(1 / 2 : ℝ) + ε)) < PaperLib.EulerProduct.modifiedMertensRem x := by
  rfl

/-- The normalized modified Mertens remainder $Q(x) \sqrt{x} \log x$ appearing in `(1.10)`. -/
noncomputable def modifiedMertensScaled (x : ℝ) : ℝ :=
  PaperLib.EulerProduct.modifiedMertensRem x * Real.sqrt x * Real.log x

/-- Definitional unfolding of `modifiedMertensScaled`. -/
theorem modifiedMertensScaled_def (x : ℝ) :
    modifiedMertensScaled x =
      PaperLib.EulerProduct.modifiedMertensRem x * Real.sqrt x * Real.log x := by
  rfl

/-- The extended-real limit superior $A_0 := \limsup_{x \to +\infty} Q(x) \sqrt{x} \log x$
from `(1.10)`, valued in `EReal` to avoid totalization when unbounded above. -/
noncomputable def modifiedMertensLimsup : EReal :=
  Filter.limsup (fun x : ℝ ↦ (modifiedMertensScaled x : EReal)) atTop

/-- Definitional unfolding of `modifiedMertensLimsup`. -/
theorem modifiedMertensLimsup_def :
    modifiedMertensLimsup =
      Filter.limsup (fun x : ℝ ↦ (modifiedMertensScaled x : EReal)) atTop := by
  rfl

/-- Condition `(1.10)`: $A_0 := \limsup_{x \to +\infty} Q(x) \sqrt{x} \log x < +\infty$. -/
def ModifiedMertensLimsupFinite : Prop :=
  modifiedMertensLimsup < (⊤ : EReal)

/-- Definitional unfolding of `ModifiedMertensLimsupFinite`. -/
theorem modifiedMertensLimsupFinite_def :
    ModifiedMertensLimsupFinite = (modifiedMertensLimsup < (⊤ : EReal)) := by
  rfl

/-- Logical characterization of `ModifiedMertensLimsupFinite`. -/
@[simp, grind =]
theorem modifiedMertensLimsupFinite_iff :
    ModifiedMertensLimsupFinite ↔ modifiedMertensLimsup < (⊤ : EReal) := by
  rfl

/-- Equivalent boundedness characterization of `ModifiedMertensLimsupFinite`: $A_0 < +\infty$
if and only if $Q(x) \sqrt{x} \log x$ is eventually bounded above as $x \to +\infty$. -/
theorem modifiedMertensLimsupFinite_iff_eventually_le :
    ModifiedMertensLimsupFinite ↔
      ∃ M : ℝ, ∀ᶠ x : ℝ in atTop, modifiedMertensScaled x ≤ M := by
  rw [modifiedMertensLimsupFinite_iff, modifiedMertensLimsup_def]
  exact ereal_limsup_lt_top_iff

/-- Upper-bound characterization of `modifiedMertensLimsup`: $A_0 \le c$ if and only if
$Q(x) \sqrt{x} \log x \le M$ eventually for every real $M > c$. -/
theorem modifiedMertensLimsup_le_iff (c : ℝ) :
    modifiedMertensLimsup ≤ (c : EReal) ↔
      ∀ M : ℝ, c < M → ∀ᶠ x : ℝ in atTop, modifiedMertensScaled x ≤ M := by
  rw [modifiedMertensLimsup_def]
  exact ereal_limsup_le_coe_iff

/-! ### Section 3: Sufficiency of `(1.8)`, `(1.9)`, and `(1.10)` (Standard Lean Axioms) -/

/-- Sufficiency of `(1.8)` (Section 3): the upper bound
$Q(x) < C_\varepsilon x^{-1/2 + \varepsilon}$ for all $\varepsilon > 0$ implies
`RiemannHypothesis`. -/
theorem riemannHypothesis_of_modifiedMertensUpperBound (h : ModifiedMertensUpperBound) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨b, hb0, hb_half, δ, hδ, hosc⟩ :=
    PaperLib.EulerProduct.exists_modifiedMertensRem_oscillation_of_not_rh hnot
  set ε : ℝ := (1 / 2 - b) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C, _, hbd⟩ := h ε hε
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ) + ε) / x ^ (-b)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ C * x ^ (-ε)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hε)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [mul_div_assoc, ← Real.rpow_sub hx]
    congr 2; dsimp only [ε]; ring
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  obtain ⟨y, z, hXz, hzy, hy, _⟩ := hosc (max X₁ 3)
  have hy_X₁ : X₁ ≤ y := (le_max_left X₁ 3).trans (hXz.trans hzy).le
  have hy3 : 3 ≤ y := (le_max_right X₁ 3).trans (hXz.trans hzy).le
  have hy_pos : 0 < y := by linarith
  have hrat := hX₁ y hy_X₁
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hy_pos (-b))] at hrat
  linarith [hbd y hy3]

/-- Sufficiency of `(1.9)` (Section 3): the lower bound
$Q(x) > -C_\varepsilon x^{-1/2 + \varepsilon}$ for all $\varepsilon > 0$ implies
`RiemannHypothesis`. -/
theorem riemannHypothesis_of_modifiedMertensLowerBound (h : ModifiedMertensLowerBound) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨b, hb0, hb_half, δ, hδ, hosc⟩ :=
    PaperLib.EulerProduct.exists_modifiedMertensRem_oscillation_of_not_rh hnot
  set ε : ℝ := (1 / 2 - b) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C, _, hbd⟩ := h ε hε
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ) + ε) / x ^ (-b)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ C * x ^ (-ε)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hε)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [mul_div_assoc, ← Real.rpow_sub hx]
    congr 2; dsimp only [ε]; ring
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  obtain ⟨_, z, hXz, _, _, hz⟩ := hosc (max X₁ 3)
  have hz_X₁ : X₁ ≤ z := (le_max_left X₁ 3).trans hXz.le
  have hz3 : 3 ≤ z := (le_max_right X₁ 3).trans hXz.le
  have hz_pos : 0 < z := by linarith
  have hrat := hX₁ z hz_X₁
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hz_pos (-b))] at hrat
  linarith [hbd z hz3]

/-- Elementary implication `(1.10) → (1.8)`: finiteness of
$A_0 = \limsup_{x \to \infty} Q(x) \sqrt{x} \log x$ implies
$Q(x) < C_\varepsilon x^{-1/2 + \varepsilon}$ for all $\varepsilon > 0$ and $x \ge 3$. -/
theorem modifiedMertensUpperBound_of_modifiedMertensLimsup_lt_top
    (h : ModifiedMertensLimsupFinite) : ModifiedMertensUpperBound := by
  obtain ⟨M, hM⟩ := modifiedMertensLimsupFinite_iff_eventually_le.mp h
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hM
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_inv_sqrt_mul_log_div_rpow hε).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / M')))
  set X : ℝ := max (max X₀ X₁) 3
  have hX3 : 3 ≤ X := le_max_right _ _
  obtain ⟨B, hB_pos, hB⟩ := bounded_modifiedMertensRem_on_Icc (a := 3) (b := X) le_rfl
  set C : ℝ := max 1 ((B + 1) * X ^ (1 / 2 : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx3 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rcases le_or_gt x X with hx_le | hx_gt
  · have hQ : PaperLib.EulerProduct.modifiedMertensRem x ≤ B :=
      (le_abs_self _).trans (hB x ⟨hx3, hx_le⟩)
    have hx_pow_ge : X ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ) + ε) := by
      have h1 : X ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hx0 hx_le (by norm_num)
      have h2 : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact h1.trans h2
    have hX_pos : 0 < X := by linarith
    have hmul : (B + 1) ≤ ((B + 1) * X ^ (1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hC_ge : (B + 1) * X ^ (1 / 2 : ℝ) ≤ C := le_max_right _ _
    calc PaperLib.EulerProduct.modifiedMertensRem x
        < B + 1 := by linarith
      _ ≤ ((B + 1) * X ^ (1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ)) := hmul
      _ ≤ C * X ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hX_pos.le _)
      _ ≤ C * x ^ (-(1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left hx_pow_ge hC_pos.le
  · have hx_X₀ : X₀ ≤ x := ((le_max_left X₀ X₁).trans (le_max_left _ 3)).trans hx_gt.le
    have hx_X₁ : X₁ ≤ x := ((le_max_right X₀ X₁).trans (le_max_left _ 3)).trans hx_gt.le
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden_pos : 0 < Real.sqrt x * Real.log x := mul_pos (Real.sqrt_pos.mpr hx0) hlog_pos
    have hQ_le : PaperLib.EulerProduct.modifiedMertensRem x ≤
        M' * (Real.sqrt x * Real.log x)⁻¹ := by
      have h1 : PaperLib.EulerProduct.modifiedMertensRem x * (Real.sqrt x * Real.log x) ≤ M' := by
        have h0 := hX₀ x hx_X₀
        rw [modifiedMertensScaled_def, mul_assoc] at h0
        exact h0.trans (le_max_left M 1)
      rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
      exact h1
    have hrat := hX₁ x hx_X₁
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)] at hrat
    have hM'_lt : M' * (Real.sqrt x * Real.log x)⁻¹ < x ^ (-(1 / 2 : ℝ) + ε) := by
      have hmul := mul_lt_mul_of_pos_left hrat hM'_pos
      rwa [← mul_assoc, mul_one_div_cancel hM'_pos.ne', one_mul] at hmul
    have h1_le_C : (1 : ℝ) ≤ C := le_max_left _ _
    calc PaperLib.EulerProduct.modifiedMertensRem x
        ≤ M' * (Real.sqrt x * Real.log x)⁻¹ := hQ_le
      _ < 1 * x ^ (-(1 / 2 : ℝ) + ε) := by simpa only [one_mul] using hM'_lt
      _ ≤ C * x ^ (-(1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_right h1_le_C (Real.rpow_nonneg hx0.le _)

/-- Sufficiency of `(1.10)` (Section 3): $A_0 < +\infty$ implies `RiemannHypothesis`. -/
theorem riemannHypothesis_of_modifiedMertensLimsup_lt_top (h : ModifiedMertensLimsupFinite) :
    RiemannHypothesis :=
  riemannHypothesis_of_modifiedMertensUpperBound
    (modifiedMertensUpperBound_of_modifiedMertensLimsup_lt_top h)

/-! ### Section 4, Remark 1 & Prime Discretization (Standard Lean Axioms) -/

/-- Discrete prime-sequence form of `(1.8)`: for every $\varepsilon > 0$ there exists $C > 0$
such that $Q(p_k) < C p_k^{-1/2 + \varepsilon}$ for all $k \ge 1$ ($p_k \ge 3$). -/
def DiscreteModifiedMertensUpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) <
      C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)

/-- Definitional unfolding of `DiscreteModifiedMertensUpperBound`. -/
theorem discreteModifiedMertensUpperBound_def :
    DiscreteModifiedMertensUpperBound =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) <
          C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  rfl

/-- Logical characterization of `DiscreteModifiedMertensUpperBound`. -/
@[simp, grind =]
theorem discreteModifiedMertensUpperBound_iff :
    DiscreteModifiedMertensUpperBound ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) <
          C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  rfl

/-- Discrete prime-sequence form of `(1.9)`: for every $\varepsilon > 0$ there exists $C > 0$
such that $Q(p_k) > -C p_k^{-1/2 + \varepsilon}$ for all $k \ge 1$ ($p_k \ge 3$). -/
def DiscreteModifiedMertensLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    -(C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) <
      PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)

/-- Definitional unfolding of `DiscreteModifiedMertensLowerBound`. -/
theorem discreteModifiedMertensLowerBound_def :
    DiscreteModifiedMertensLowerBound =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        -(C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) <
          PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) := by
  rfl

/-- Logical characterization of `DiscreteModifiedMertensLowerBound`. -/
@[simp, grind =]
theorem discreteModifiedMertensLowerBound_iff :
    DiscreteModifiedMertensLowerBound ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        -(C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) <
          PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) := by
  rfl

/-- Discrete prime-sequence `EReal` limit superior
$\limsup_{k \to \infty} Q(p_k) \sqrt{p_k} \log p_k$. -/
noncomputable def discreteModifiedMertensLimsup : EReal :=
  Filter.limsup (fun k : ℕ ↦ (modifiedMertensScaled (Nat.nth Nat.Prime k) : EReal)) atTop

/-- Definitional unfolding of `discreteModifiedMertensLimsup`. -/
theorem discreteModifiedMertensLimsup_def :
    discreteModifiedMertensLimsup =
      Filter.limsup (fun k : ℕ ↦ (modifiedMertensScaled (Nat.nth Nat.Prime k) : EReal)) atTop := by
  rfl

/-- Section 4, Remark 1: the continuous upper bound `(1.8)` is equivalent to its discrete
prime-sequence restriction. -/
theorem modifiedMertensUpperBound_iff_discrete :
    ModifiedMertensUpperBound ↔ DiscreteModifiedMertensUpperBound := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbd⟩ := h ε hε
    refine ⟨C, hC, fun k hk ↦ hbd (Nat.nth Nat.Prime k) ?_⟩
    have h3 : 3 ≤ Nat.nth Nat.Prime k := by
      have := Nat.add_two_le_nth_prime k
      omega
    exact_mod_cast h3
  · intro h ε hε
    obtain ⟨C, hC, hbd⟩ := h ε hε
    refine ⟨2 * C, by positivity, fun x hx3 ↦ ?_⟩
    obtain ⟨k, hk1, hxk⟩ := exists_nth_prime_mem_Ico hx3
    rw [PaperLib.EulerProduct.modifiedMertensRem_eq_of_mem_Ico_nth_prime hxk]
    have hpow := rpow_nth_prime_le_two_mul_of_mem_Ico hx3 hε hxk
    calc PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)
        < C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := hbd k hk1
      _ ≤ C * (2 * x ^ (-(1 / 2 : ℝ) + ε)) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = 2 * C * x ^ (-(1 / 2 : ℝ) + ε) := by ring

/-- Section 4, Remark 1: the continuous lower bound `(1.9)` is equivalent to its discrete
prime-sequence restriction. -/
theorem modifiedMertensLowerBound_iff_discrete :
    ModifiedMertensLowerBound ↔ DiscreteModifiedMertensLowerBound := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbd⟩ := h ε hε
    refine ⟨C, hC, fun k hk ↦ hbd (Nat.nth Nat.Prime k) ?_⟩
    have h3 : 3 ≤ Nat.nth Nat.Prime k := by
      have := Nat.add_two_le_nth_prime k
      omega
    exact_mod_cast h3
  · intro h ε hε
    obtain ⟨C, hC, hbd⟩ := h ε hε
    refine ⟨2 * C, by positivity, fun x hx3 ↦ ?_⟩
    obtain ⟨k, hk1, hxk⟩ := exists_nth_prime_mem_Ico hx3
    rw [PaperLib.EulerProduct.modifiedMertensRem_eq_of_mem_Ico_nth_prime hxk]
    have hpow := rpow_nth_prime_le_two_mul_of_mem_Ico hx3 hε hxk
    have hCmul : C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
        2 * C * x ^ (-(1 / 2 : ℝ) + ε) := by
      calc C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
          ≤ C * (2 * x ^ (-(1 / 2 : ℝ) + ε)) := mul_le_mul_of_nonneg_left hpow hC.le
        _ = 2 * C * x ^ (-(1 / 2 : ℝ) + ε) := by ring
    linarith [hbd k hk1]

/-- For every $c \ge 0$, the continuous limit superior $A_0$ is at most $c$ if and only if the
discrete prime-sequence limit superior is at most $c$. -/
theorem modifiedMertensLimsup_le_iff_discrete_le {c : ℝ} (hc : 0 ≤ c) :
    modifiedMertensLimsup ≤ (c : EReal) ↔ discreteModifiedMertensLimsup ≤ (c : EReal) := by
  rw [modifiedMertensLimsup_le_iff, discreteModifiedMertensLimsup_def, ereal_limsup_le_coe_iff]
  constructor
  · intro h M hM
    exact tendsto_nth_prime_real.eventually (h M hM)
  · intro h M hM
    have hM_pos : 0 < M := lt_of_le_of_lt hc hM
    set M₁ : ℝ := (c + M) / 2
    have hc_lt_M₁ : c < M₁ := by dsimp only [M₁]; linarith
    have hM₁_pos : 0 < M₁ := lt_of_le_of_lt hc hc_lt_M₁
    have hM₁_lt_M : M₁ < M := by dsimp only [M₁]; linarith
    have h1_lt : 1 < M / M₁ := (one_lt_div hM₁_pos).mpr hM₁_lt_M
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (h M₁ hc_lt_M₁)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      (tendsto_sqrt_mul_log_nth_prime_succ_div.eventually (gt_mem_nhds h1_lt))
    set K : ℕ := max (max K₁ K₂) 1
    refine eventually_atTop.mpr ⟨(Nat.nth Nat.Prime K : ℝ), fun x hx ↦ ?_⟩
    have hK3 : (3 : ℝ) ≤ (Nat.nth Nat.Prime K : ℝ) := by
      have h1K : 1 ≤ K := le_max_right _ _
      have : 3 ≤ Nat.nth Nat.Prime K := by
        have := Nat.add_two_le_nth_prime K
        omega
      exact_mod_cast this
    obtain ⟨k, _, hxk⟩ := exists_nth_prime_mem_Ico (hK3.trans hx)
    have hK_le_k : K ≤ k := by
      by_contra hlt
      push Not at hlt
      have hp_le : (Nat.nth Nat.Prime (k + 1) : ℝ) ≤ (Nat.nth Nat.Prime K : ℝ) :=
        Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt)
      linarith [hxk.2]
    have hk_K₁ : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_left _ 1)).trans hK_le_k
    have hk_K₂ : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_left _ 1)).trans hK_le_k
    rw [modifiedMertensScaled_def,
      PaperLib.EulerProduct.modifiedMertensRem_eq_of_mem_Ico_nth_prime hxk]
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hlogpk_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden_pk : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr hpk_pos) hlogpk_pos
    rcases le_or_gt (PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)) 0 with
      hQ_le | hQ_pos
    · have hprod_le : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) * Real.sqrt x *
          Real.log x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hQ_le (Real.sqrt_nonneg x))
          hlogx_pos.le
      exact hprod_le.trans hM_pos.le
    · have hmono : Real.sqrt x * Real.log x ≤
          Real.sqrt (Nat.nth Nat.Prime (k + 1) : ℝ) * Real.log (Nat.nth Nat.Prime (k + 1) : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hxk.2.le)
          (Real.log_le_log (by linarith) hxk.2.le) hlogx_pos.le (Real.sqrt_nonneg _)
      have hscale : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) ≤ M₁ := by
        simpa only [modifiedMertensScaled_def, mul_assoc] using hK₁ k hk_K₁
      have hrat := (hK₂ k hk_K₂).le
      rw [div_le_div_iff₀ hden_pk hM₁_pos] at hrat
      have hstep1 : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
            (Real.sqrt (Nat.nth Nat.Prime (k + 1) : ℝ) *
              Real.log (Nat.nth Nat.Prime (k + 1) : ℝ)) * M₁ ≤
          M * (PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
            (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))) := by
        have h := mul_le_mul_of_nonneg_left hrat hQ_pos.le
        linarith
      have hstep2 : M * (PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
            (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))) ≤
          M * M₁ := mul_le_mul_of_nonneg_left hscale hM_pos.le
      have hmul_le : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
          (Real.sqrt (Nat.nth Nat.Prime (k + 1) : ℝ) *
            Real.log (Nat.nth Nat.Prime (k + 1) : ℝ)) ≤ M :=
        le_of_mul_le_mul_right (hstep1.trans hstep2) hM₁_pos
      calc PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) * Real.sqrt x * Real.log x
          = PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
              (Real.sqrt x * Real.log x) :=
            mul_assoc _ _ _
        _ ≤ PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) *
              (Real.sqrt (Nat.nth Nat.Prime (k + 1) : ℝ) *
                Real.log (Nat.nth Nat.Prime (k + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmono hQ_pos.le
        _ ≤ M := hmul_le

/-- Section 4, Remark 1: finiteness of $A_0$ is equivalent to finiteness of the discrete
prime-sequence limit superior. -/
theorem modifiedMertensLimsup_lt_top_iff_discrete :
    ModifiedMertensLimsupFinite ↔ discreteModifiedMertensLimsup < (⊤ : EReal) := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := modifiedMertensLimsupFinite_iff_eventually_le.mp h
    rw [discreteModifiedMertensLimsup_def, ereal_limsup_lt_top_iff]
    exact ⟨M, tendsto_nth_prime_real.eventually hM⟩
  · intro h
    rw [discreteModifiedMertensLimsup_def, ereal_limsup_lt_top_iff] at h
    obtain ⟨M, hM⟩ := h
    set c : ℝ := max M 0
    have hc_nn : 0 ≤ c := le_max_right M 0
    have hle_disc : discreteModifiedMertensLimsup ≤ (c : EReal) := by
      rw [discreteModifiedMertensLimsup_def]
      exact Filter.limsup_le_of_le (by isBoundedDefault)
        (hM.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr (hk.trans (le_max_left M 0)))
    have hle_cont : modifiedMertensLimsup ≤ (c : EReal) :=
      (modifiedMertensLimsup_le_iff_discrete_le hc_nn).mpr hle_disc
    exact hle_cont.trans_lt (EReal.coe_lt_top c)

/-! ### Section 3: Necessity `(3.1)`–`(3.3)` (Standard Lean Axioms) -/

/-- Equation `(3.1)` of Section 3: if $A_0 > c \ge 0$, then the set of prime indices $k$ with
$Q(p_k) > c / (\sqrt{p_k} \log p_k)$ is infinite. -/
theorem infinite_modifiedMertensRem_nth_prime_gt_of_lt_limsup {c : ℝ} (hc : 0 ≤ c)
    (hlt : (c : EReal) < modifiedMertensLimsup) :
    {k : ℕ | c / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) <
      PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)}.Infinite := by
  have hdisc_gt : (c : EReal) < discreteModifiedMertensLimsup := by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hlt ((modifiedMertensLimsup_le_iff_discrete_le hc).mpr hle)
  have hfreq : ∃ᶠ k : ℕ in atTop, c < modifiedMertensScaled (Nat.nth Nat.Prime k) :=
    ereal_frequently_gt_of_coe_lt_limsup hdisc_gt
  rw [Set.infinite_iff_exists_gt]
  intro N
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨k, hk_ge, hk_gt⟩ := hfreq (N + 1)
  refine ⟨k, ?_, by omega⟩
  rw [Set.mem_ofPred_eq]
  have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
  have hden_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hpk_pos) hlog_pos
  rw [div_lt_iff₀ hden_pos]
  rw [modifiedMertensScaled_def, mul_assoc] at hk_gt
  exact hk_gt

/-- Equations `(3.1)`–`(3.2)` of Section 3: if $A_0 > 2\sqrt{2}$, then infinitely many extremal
integers $N_k^*$ satisfy $G(N_k^*) > e^\gamma$, refuting `PaperLib.Nat.RamanujanInequality`. -/
theorem not_ramanujanInequality_of_two_sqrt_two_lt_limsup
    (hlt : ((2 * Real.sqrt 2 : ℝ) : EReal) < modifiedMertensLimsup) :
    ¬ PaperLib.Nat.RamanujanInequality := by
  intro hRI
  obtain ⟨n₀, hn₀⟩ := PaperLib.Nat.ramanujanInequality_iff.mp hRI
  obtain ⟨B, hB1, hB2⟩ := ereal_exists_between_coe_real hlt
  have hB_gt : 2 * Real.sqrt 2 < B := EReal.coe_lt_coe_iff.mp hB1
  set ε₁ : ℝ := (B - 2 * Real.sqrt 2) / 2
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; linarith
  have hc_lt : ((2 * Real.sqrt 2 + ε₁ : ℝ) : EReal) < modifiedMertensLimsup :=
    (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε₁]; linarith)).trans hB2
  have hinf := infinite_modifiedMertensRem_nth_prime_gt_of_lt_limsup
    (by positivity : 0 ≤ 2 * Real.sqrt 2 + ε₁) hc_lt
  obtain ⟨δ, N, hδ_lim, hN⟩ := exists_extremal_robinQuotient_lower
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hδ_lim.eventually (gt_mem_nhds hε₁_pos))
  obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf) (max (max K₁ n₀) 1)
  have hk1 : 1 ≤ k := by omega
  have hk_K₁ : K₁ ≤ k := by omega
  obtain ⟨hgpf, hN3, hlogG⟩ := hN k hk1
  have hNk_gt : n₀ < N k := by
    have hpk_dvd : Nat.nth Nat.Prime k ∣ N k := by
      rw [← hgpf]
      exact Nat.greatestPrimeFactor_dvd (by omega)
    have hpk_le : Nat.nth Nat.Prime k ≤ N k := Nat.le_of_dvd (by omega) hpk_dvd
    have hk_le_pk : k ≤ Nat.nth Nat.Prime k :=
      (Nat.le_add_right k 2).trans (Nat.add_two_le_nth_prime k)
    omega
  have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
  have hden_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hpk_pos) hlog_pos
  have hQ_gt : (2 * Real.sqrt 2 + ε₁) /
      (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) <
      PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) := hk_mem
  have hδ_lt : δ k < ε₁ := hK₁ k hk_K₁
  have hdiff_pos : 0 < (ε₁ - δ k) /
      (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) :=
    div_pos (sub_pos.mpr hδ_lt) hden_pos
  have hlogG_gt : Real.eulerMascheroniConstant < Real.log (N k).robinQuotient := by
    have hQ_eq := PaperLib.EulerProduct.modifiedMertensRem_def (Nat.nth Nat.Prime k)
    have hadd : (2 * Real.sqrt 2 + ε₁) /
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) -
        (2 * Real.sqrt 2 + δ k) /
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) =
        (ε₁ - δ k) /
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
      rw [← sub_div]; ring_nf
    linarith
  have hG_gt : Real.exp Real.eulerMascheroniConstant < (N k).robinQuotient :=
    (Real.lt_log_iff_exp_lt (Nat.robinQuotient_pos hN3)).mp hlogG_gt
  exact not_lt_of_gt hG_gt (hn₀ (N k) hNk_gt)

/-- Contrapositive of `(3.2)`: `PaperLib.Nat.RamanujanInequality` implies $A_0 \le 2\sqrt{2}$
(proved under standard Lean axioms). -/
theorem modifiedMertensLimsup_le_two_sqrt_two_of_ramanujanInequality
    (hRI : PaperLib.Nat.RamanujanInequality) :
    modifiedMertensLimsup ≤ ((2 * Real.sqrt 2 : ℝ) : EReal) := by
  by_contra hnot
  push Not at hnot
  exact not_ramanujanInequality_of_two_sqrt_two_lt_limsup hnot hRI

/-- `PaperLib.Nat.RamanujanInequality` implies `RiemannHypothesis` (proved under standard Lean
axioms via $A_0 \le 2\sqrt{2} < +\infty \implies (1.8) \implies \mathrm{RH}$). -/
theorem ramanujanInequality_imp_riemannHypothesis (hRI : PaperLib.Nat.RamanujanInequality) :
    RiemannHypothesis :=
  riemannHypothesis_of_modifiedMertensLimsup_lt_top
    ((modifiedMertensLimsup_le_two_sqrt_two_of_ramanujanInequality hRI).trans_lt
      (EReal.coe_lt_top _))

/-- `PaperLib.Nat.RobinInequality` implies `RiemannHypothesis` (proved under standard Lean
axioms). -/
theorem robinInequality_imp_riemannHypothesis (hRRI : PaperLib.Nat.RobinInequality) :
    RiemannHypothesis :=
  ramanujanInequality_imp_riemannHypothesis hRRI.ramanujanInequality

/-- Under `RiemannHypothesis`, condition `(1.8)` holds (standard Lean axioms). -/
theorem modifiedMertensUpperBound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ModifiedMertensUpperBound := fun ε hε ↦ by
  obtain ⟨C, hC, hbd⟩ := PaperLib.EulerProduct.exists_abs_modifiedMertensRem_lt_rpow_of_rh hRH hε
  exact ⟨C, hC, fun x hx ↦ (le_abs_self _).trans_lt (hbd x hx)⟩

/-- Under `RiemannHypothesis`, condition `(1.9)` holds (standard Lean axioms). -/
theorem modifiedMertensLowerBound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ModifiedMertensLowerBound := fun ε hε ↦ by
  obtain ⟨C, hC, hbd⟩ := PaperLib.EulerProduct.exists_abs_modifiedMertensRem_lt_rpow_of_rh hRH hε
  exact ⟨C, hC, fun x hx ↦ (abs_lt.mp (hbd x hx)).1⟩

/-- Equivalence of `RiemannHypothesis` with `(1.8)` (proved under standard Lean axioms). -/
theorem riemannHypothesis_iff_modifiedMertensUpperBound :
    RiemannHypothesis ↔ ModifiedMertensUpperBound :=
  ⟨modifiedMertensUpperBound_of_riemannHypothesis, riemannHypothesis_of_modifiedMertensUpperBound⟩

/-- Equivalence of `RiemannHypothesis` with `(1.9)` (proved under standard Lean axioms). -/
theorem riemannHypothesis_iff_modifiedMertensLowerBound :
    RiemannHypothesis ↔ ModifiedMertensLowerBound :=
  ⟨modifiedMertensLowerBound_of_riemannHypothesis, riemannHypothesis_of_modifiedMertensLowerBound⟩

/-! ### Section 1 & Section 3: Main Theorem and Spectral Gap -/

/-- Equivalence of Robin's inequality (`PaperLib.Nat.RobinInequality`) and `RiemannHypothesis`
(forward direction under standard Lean axioms; reverse direction via Robin's 1984 criterion
`PaperLib.Nat.robinInequality_of_rh`). -/
theorem robinInequality_iff_riemannHypothesis :
    PaperLib.Nat.RobinInequality ↔ RiemannHypothesis :=
  ⟨robinInequality_imp_riemannHypothesis, PaperLib.Nat.robinInequality_of_rh⟩

/-- Equivalence of Ramanujan's asymptotic inequality (`PaperLib.Nat.RamanujanInequality`) and
`RiemannHypothesis`. -/
theorem ramanujanInequality_iff_riemannHypothesis :
    PaperLib.Nat.RamanujanInequality ↔ RiemannHypothesis :=
  ⟨ramanujanInequality_imp_riemannHypothesis,
    fun hRH ↦ (PaperLib.Nat.robinInequality_of_rh hRH).ramanujanInequality⟩

/-- Equivalence of Robin's explicit inequality ($n > 5040$) and Ramanujan's asymptotic
inequality ($\exists n_0, \forall n > n_0$). -/
theorem robinInequality_iff_ramanujanInequality :
    PaperLib.Nat.RobinInequality ↔ PaperLib.Nat.RamanujanInequality :=
  robinInequality_iff_riemannHypothesis.trans ramanujanInequality_iff_riemannHypothesis.symm

/-- Main Theorem, equivalence with `(1.8)`:
`PaperLib.Nat.RobinInequality ↔ ModifiedMertensUpperBound`. -/
theorem robinInequality_iff_modifiedMertensUpperBound :
    PaperLib.Nat.RobinInequality ↔ ModifiedMertensUpperBound :=
  robinInequality_iff_riemannHypothesis.trans riemannHypothesis_iff_modifiedMertensUpperBound

/-- Main Theorem, equivalence with `(1.9)`:
`PaperLib.Nat.RobinInequality ↔ ModifiedMertensLowerBound`. -/
theorem robinInequality_iff_modifiedMertensLowerBound :
    PaperLib.Nat.RobinInequality ↔ ModifiedMertensLowerBound :=
  robinInequality_iff_riemannHypothesis.trans riemannHypothesis_iff_modifiedMertensLowerBound

/-- Main Theorem, equivalence with `(1.10)`: `PaperLib.Nat.RobinInequality ↔ A₀ < +∞`. -/
theorem robinInequality_iff_modifiedMertensLimsup_lt_top :
    PaperLib.Nat.RobinInequality ↔ ModifiedMertensLimsupFinite :=
  ⟨fun hRRI ↦ (modifiedMertensLimsup_le_two_sqrt_two_of_ramanujanInequality
      hRRI.ramanujanInequality).trans_lt (EReal.coe_lt_top _),
    fun hfin ↦ PaperLib.Nat.robinInequality_of_rh
      (riemannHypothesis_of_modifiedMertensLimsup_lt_top hfin)⟩

/-- Main Theorem, logical gap: finiteness $A_0 < +\infty$ necessarily implies
$A_0 \le 2\sqrt{2}$. -/
theorem modifiedMertensLimsup_le_two_sqrt_two_of_lt_top (h : ModifiedMertensLimsupFinite) :
    modifiedMertensLimsup ≤ ((2 * Real.sqrt 2 : ℝ) : EReal) :=
  modifiedMertensLimsup_le_two_sqrt_two_of_ramanujanInequality
    (robinInequality_iff_modifiedMertensLimsup_lt_top.mpr h).ramanujanInequality

/-- Main Theorem, excluded interval: the situation $2\sqrt{2} < A_0 < +\infty$ is logically
impossible. -/
theorem not_two_sqrt_two_lt_modifiedMertensLimsup_lt_top :
    ¬ (((2 * Real.sqrt 2 : ℝ) : EReal) < modifiedMertensLimsup ∧
      modifiedMertensLimsup < (⊤ : EReal)) := by
  rintro ⟨hgt, hlt⟩
  exact not_le_of_gt hgt (modifiedMertensLimsup_le_two_sqrt_two_of_lt_top hlt)

/-- **Main Theorem** of `arXiv:2201.02663v1` (Section 1, `(1.8)`–`(1.10)`): Robin's inequality
is equivalent to each of `(1.8)`, `(1.9)`, and `(1.10)`, and `(1.10)` necessarily implies
$A_0 \le 2\sqrt{2}$ (making $2\sqrt{2} < A_0 < +\infty$ logically impossible). -/
theorem main_theorem :
    (PaperLib.Nat.RobinInequality ↔ ModifiedMertensUpperBound) ∧
    (PaperLib.Nat.RobinInequality ↔ ModifiedMertensLowerBound) ∧
    (PaperLib.Nat.RobinInequality ↔ ModifiedMertensLimsupFinite) ∧
    (ModifiedMertensLimsupFinite → modifiedMertensLimsup ≤ ((2 * Real.sqrt 2 : ℝ) : EReal)) :=
  ⟨robinInequality_iff_modifiedMertensUpperBound,
    robinInequality_iff_modifiedMertensLowerBound,
    robinInequality_iff_modifiedMertensLimsup_lt_top,
    modifiedMertensLimsup_le_two_sqrt_two_of_lt_top⟩

/-- Section 4, Remark 1: discrete prime-sequence formulation of the Main Theorem. -/
theorem robinInequality_iff_discrete_conditions :
    (PaperLib.Nat.RobinInequality ↔ DiscreteModifiedMertensUpperBound) ∧
    (PaperLib.Nat.RobinInequality ↔ DiscreteModifiedMertensLowerBound) ∧
    (PaperLib.Nat.RobinInequality ↔ discreteModifiedMertensLimsup < (⊤ : EReal)) :=
  ⟨robinInequality_iff_modifiedMertensUpperBound.trans modifiedMertensUpperBound_iff_discrete,
    robinInequality_iff_modifiedMertensLowerBound.trans modifiedMertensLowerBound_iff_discrete,
    robinInequality_iff_modifiedMertensLimsup_lt_top.trans
      modifiedMertensLimsup_lt_top_iff_discrete⟩

/-- Section 4, Remark 1: discrete spectral gap — finiteness of the prime-sequence limit superior
implies it is at most $2\sqrt{2}$. -/
theorem discreteModifiedMertensLimsup_le_two_sqrt_two_of_lt_top
    (h : discreteModifiedMertensLimsup < (⊤ : EReal)) :
    discreteModifiedMertensLimsup ≤ ((2 * Real.sqrt 2 : ℝ) : EReal) :=
  (modifiedMertensLimsup_le_iff_discrete_le (by positivity)).mp
    (modifiedMertensLimsup_le_two_sqrt_two_of_lt_top
      (modifiedMertensLimsup_lt_top_iff_discrete.mpr h))

end Papers.arxiv_2201_02663
