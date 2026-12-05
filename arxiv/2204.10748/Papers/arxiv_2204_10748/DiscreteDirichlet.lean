/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2204_10748.DiscreteJacobi
public import «Papers».arxiv_2204_10748.Models

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Potential Bounds, Discrete Dirichlet Form, and Modified Sobolev Inequality

This module formalizes Section 5.2 (lines 1613–1686) of Chazottes–Collet–Méléard
(arXiv:2204.10748), building on the self-adjoint discrete Jacobi operator `BirthDeathRates.calLK`
from `Papers.«arxiv-2204.10748».DiscreteJacobi`:

* Uniform ratio bound $\mu_{n+1}^{(K)} \le C_d \mu_n^{(K)}$, large-density linear potential growth
  $V_n(K) \ge \mu_n^{(K)} / 2 \ge \frac{d'(0)}{2} n$, and uniform lower bound
  $V_n(K) \ge -\xi$;
* Exact discrete Dirichlet form on `c00Submodule` (`neg_re_inner_calLKCore_eq_dirichlet`) and
  repaired discrete Dirichlet form identity (`neg_inner_calLK_eq_dirichlet`) for exponentially
  decaying sequences in `Dom(calLK)`, together with a compiling counterexample to the literal extra
  boundary term $-\frac{1}{2}\sqrt{\lambda_1^{(K)} \mu_2^{(K)}} \phi(1)^2$ instantiated on
  `logisticRates`;
* Sharp modified Sobolev inequality (`sobmodif_bound`) and its paper-stated corollary
  (`sobmodif_bound_paper`), plus the domain-wide shifted potential energy bound on `Dom(calLK)`
  (`summable_and_tsum_potentialV_add_mul_norm_sq_le`).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.exists_muRate_succ_le_mul`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.exists_potentialV_ge_half_mu`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.derivWithin_d_zero_mul_le_muRate`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.exists_potentialV_ge_linear`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.exists_potentialV_ge_neg`: ratio and potential lower
  bounds.
* `Papers.«arxiv-2204.10748».BirthDeathRates.neg_re_inner_calLKCore_eq_dirichlet`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.summable_dirichlet_terms_of_exp_decay`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.neg_inner_calLK_eq_dirichlet`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.neg_inner_calLK_eq_dirichlet_of_real`: exact
  discrete Dirichlet form identities.
* `Papers.«arxiv-2204.10748».BirthDeathRates.diri_literal_counterexample`,
  `Papers.«arxiv-2204.10748».logisticRates_diri_literal_counterexample`: counterexample to the
  extra boundary term in the literal statement of the discrete Dirichlet form proposition.
* `Papers.«arxiv-2204.10748».BirthDeathRates.sobmodif_bound`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.sobmodif_bound_paper`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.summable_and_tsum_potentialV_add_mul_norm_sq_le`:
  modified Sobolev bounds and domain-wide potential energy bound.

## Source correspondence

* `\label{diri}` (lines 1617–1647): `BirthDeathRates.neg_inner_calLK_eq_dirichlet` (repaired),
  `BirthDeathRates.neg_inner_calLK_eq_dirichlet_of_real`,
  `BirthDeathRates.diri_literal_counterexample`, `logisticRates_diri_literal_counterexample`.
* `\label{borneVn}` (lines 1649–1674): `BirthDeathRates.exists_muRate_succ_le_mul`,
  `BirthDeathRates.exists_potentialV_ge_half_mu`, `BirthDeathRates.exists_potentialV_ge_linear`,
  `BirthDeathRates.exists_potentialV_ge_neg`.
* `\label{sobmodif}` (lines 1676–1686): `BirthDeathRates.sobmodif_bound`,
  `BirthDeathRates.sobmodif_bound_paper`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2204_10748

section LocalHelpers

private def pnatOfNatD (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def natEquivPNatD : ℕ ≃ ℕ+ where
  toFun := pnatOfNatD
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [pnatOfNatD]
  right_inv n := PNat.eq (by
    change ((n : ℕ) - 1) + 1 = (n : ℕ)
    exact Nat.sub_add_cancel n.pos)

private lemma pnatOfNatD_zero : pnatOfNatD 0 = 1 := rfl

private lemma pnatOfNatD_succ (k : ℕ) : pnatOfNatD (k + 1) = pnatOfNatD k + 1 := PNat.eq rfl

private lemma one_lt_pnatOfNatD_succ (k : ℕ) : (1 : ℕ+) < pnatOfNatD (k + 1) := by
  change 1 < k + 2; omega

private lemma pnat_sub_one_valD {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
  simp [PNat.sub_coe, hn]

private lemma pnatOfNatD_succ_sub_one (k : ℕ) : pnatOfNatD (k + 1) - 1 = pnatOfNatD k := by
  apply PNat.eq
  rw [pnat_sub_one_valD (one_lt_pnatOfNatD_succ k)]
  change (k + 2) - 1 = k + 1
  omega

private lemma tsum_pnat_eq_tsum_natD {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ+ → E) : ∑' n : ℕ+, f n = ∑' k : ℕ, f (pnatOfNatD k) :=
  (natEquivPNatD.tsum_eq f).symm

private lemma summable_pnat_iff_natD {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} : Summable f ↔ Summable (fun k : ℕ ↦ f (pnatOfNatD k)) :=
  (natEquivPNatD.summable_iff (f := f)).symm

private lemma tsum_pnat_eq_sum_rangeD {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} {N : ℕ} (hN : ∀ n : ℕ+, N < (n : ℕ) → f n = 0) :
    ∑' n : ℕ+, f n = ∑ k ∈ Finset.range N, f (pnatOfNatD k) := by
  rw [tsum_pnat_eq_tsum_natD, tsum_eq_sum (s := Finset.range N)]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact hN (pnatOfNatD k) (by change N < k + 1; omega)

private lemma memℓp_two_iff_summable_norm_sqD {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma complex_inner_eqD (z w : ℂ) : ⟪z, w⟫_ℂ = starRingEnd ℂ z * w := by
  rw [RCLike.inner_apply, mul_comm]

private lemma norm_sq_eq_re_conj_mulD (z : ℂ) : ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma norm_sub_sq_complexD (z w : ℂ) :
    ‖w - z‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 - 2 * (starRingEnd ℂ z * w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

private lemma tendsto_finset_sum_real {ι : Type*} (S : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ S, f i m) atTop (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

section PotentialBounds

/-- Uniform ratio bound $\mu_{n+1}^{(K)} \le C_d \mu_n^{(K)}$ derived from
$\sup_{x > 0} (d'(x)/d(x) - 1/x) < +\infty$. -/
theorem exists_muRate_succ_le_mul :
    ∃ C_d > 0, ∀ (K n : ℕ+), (K : ℕ) ≤ n → R.muRate K (n + 1) ≤ C_d * R.muRate K n := by
  obtain ⟨M₀, hM₀⟩ := R.bddAbove_dLogDeriv_sub_inv
  let M : ℝ := max M₀ 0
  refine ⟨2 * Real.exp M, by positivity, fun K n _ ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  let x₁ : ℝ := (n : ℝ) / K
  let x₂ : ℝ := ((n + 1 : ℕ+) : ℝ) / K
  have hx₁ : 0 < x₁ := div_pos (Nat.cast_pos.mpr n.pos) hKpos
  have hx_lt : x₁ < x₂ := by
    refine div_lt_div_of_pos_right ?_ hKpos
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith
  let g : ℝ → ℝ := fun x ↦ Real.log (R.d x) - Real.log x
  have hg_deriv : ∀ t ∈ Set.Icc x₁ x₂,
      HasDerivAt g (deriv R.d t / R.d t - t⁻¹) t := fun t ht ↦ by
    have ht_pos : 0 < t := hx₁.trans_le ht.1
    exact ((R.differentiableAt_d ht_pos).hasDerivAt.log (R.d_pos ht_pos).ne').sub
      (Real.hasDerivAt_log ht_pos.ne')
  have hg_cont : ContinuousOn g (Set.Icc x₁ x₂) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo x₁ x₂) :=
    fun t ht ↦ (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hx_lt hg_cont hg_diff
  have hc_pos : 0 < c := hx₁.trans hc.1
  have hderiv_c : deriv g c = deriv R.d c / R.d c - c⁻¹ :=
    (hg_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
  have hderiv_le : deriv g c ≤ M := by
    rw [hderiv_c]
    exact (hM₀ ⟨c, hc_pos, rfl⟩).trans (le_max_left M₀ 0)
  have hstep : x₂ - x₁ = (K : ℝ)⁻¹ := by
    dsimp only [x₁, x₂]
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hKpos.ne']
    ring
  have hg_le : g x₂ - g x₁ ≤ M := by
    have hdiff_pos : 0 < x₂ - x₁ := sub_pos.mpr hx_lt
    have h1 : g x₂ - g x₁ ≤ M * (x₂ - x₁) := (div_le_iff₀ hdiff_pos).mp (hslope ▸ hderiv_le)
    have hKinv : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast K.pos)
    calc g x₂ - g x₁ ≤ M * (K : ℝ)⁻¹ := hstep ▸ h1
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hKinv (le_max_right M₀ 0)
      _ = M := mul_one M
  have hexp : R.d x₂ / R.d x₁ * (x₁ / x₂) ≤ Real.exp M := by
    have hx₂ : 0 < x₂ := hx₁.trans hx_lt
    have hpos : 0 < R.d x₂ / R.d x₁ * (x₁ / x₂) :=
      mul_pos (div_pos (R.d_pos hx₂) (R.d_pos hx₁)) (div_pos hx₁ hx₂)
    rw [← Real.exp_log hpos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (div_pos (R.d_pos hx₂) (R.d_pos hx₁)).ne' (div_pos hx₁ hx₂).ne',
      Real.log_div (R.d_pos hx₂).ne' (R.d_pos hx₁).ne',
      Real.log_div hx₁.ne' hx₂.ne']
    dsimp only [g] at hg_le
    linarith
  have hratio : x₂ / x₁ ≤ 2 := by
    dsimp only [x₁, x₂]
    rw [div_div_div_cancel_right₀ hKpos.ne', div_le_iff₀ (Nat.cast_pos.mpr n.pos)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    linarith
  have hd_le : R.d x₂ ≤ 2 * Real.exp M * R.d x₁ := by
    have hx₂ : 0 < x₂ := hx₁.trans hx_lt
    have h1 : R.d x₂ / R.d x₁ ≤ (x₂ / x₁) * Real.exp M := by
      have hmul := mul_le_mul_of_nonneg_left hexp (div_pos hx₂ hx₁).le
      have hcancel : x₂ / x₁ * (R.d x₂ / R.d x₁ * (x₁ / x₂)) = R.d x₂ / R.d x₁ := by
        field_simp [hx₁.ne', hx₂.ne', (R.d_pos hx₁).ne']
      rwa [hcancel] at hmul
    have h2 : R.d x₂ / R.d x₁ ≤ 2 * Real.exp M :=
      h1.trans (mul_le_mul_of_nonneg_right hratio (Real.exp_pos M).le)
    exact (div_le_iff₀ (R.d_pos hx₁)).mp h2
  rw [R.muRate_def, R.muRate_def]
  calc (K : ℝ) * R.d x₂ ≤ (K : ℝ) * (2 * Real.exp M * R.d x₁) :=
        mul_le_mul_of_nonneg_left hd_le hKpos.le
    _ = 2 * Real.exp M * ((K : ℝ) * R.d x₁) := by ring

/-- For large rescaled densities $n \ge \tilde{x} K$, the effective potential satisfies
$V_n(K) \ge \mu_n^{(K)} / 2$ (Section 5.2, lines 1659–1664). -/
theorem exists_potentialV_ge_half_mu :
    ∃ xTilde ≥ (1 : ℝ), ∀ (K n : ℕ+),
      xTilde * K ≤ n → R.muRate K n / 2 ≤ R.potentialV K n := by
  obtain ⟨C_d, hCd, hmu_ratio⟩ := R.exists_muRate_succ_le_mul
  let ε₀ : ℝ := min (1 / (16 * C_d)) (1 / 16)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp R.tendsto_b_div_d) ε₀ hε₀
  let xTilde : ℝ := max M 1
  refine ⟨xTilde, le_max_right M 1, fun K n hn ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hmu_pos : 0 < R.muRate K n := R.muRate_pos K n
  have hx_ge : xTilde ≤ (n : ℝ) / K := (le_div_iff₀ hKpos).mpr hn
  have hx_ge_one : 1 ≤ (n : ℝ) / K := (le_max_right M 1).trans hx_ge
  have hKn : (K : ℕ) ≤ n := by
    have h1 : (K : ℝ) ≤ (n : ℝ) := by linarith [(le_div_iff₀ hKpos).mp hx_ge_one]
    exact_mod_cast h1
  have hx_pos : 0 < (n : ℝ) / K := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hrat : R.lambdaRate K n / R.muRate K n ≤ ε₀ := by
    have hm := hM ((n : ℝ) / K) ((le_max_left M 1).trans hx_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_pos (R.b_pos hx_pos) (R.d_pos hx_pos)).le]
      at hm
    rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
    exact hm.le
  have hlam_le : R.lambdaRate K n ≤ ε₀ * R.muRate K n := (div_le_iff₀ hmu_pos).mp hrat
  have hsqrt1 : Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) ≤ R.muRate K n / 4 := by
    have hsq : R.lambdaRate K n * R.muRate K (n + 1) ≤ (R.muRate K n / 4) ^ 2 := by
      have hεC : ε₀ * C_d ≤ 1 / 16 := by
        calc ε₀ * C_d ≤ (1 / (16 * C_d)) * C_d :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hCd.le
          _ = 1 / 16 := by field_simp [hCd.ne']
      calc R.lambdaRate K n * R.muRate K (n + 1)
          ≤ (ε₀ * R.muRate K n) * (C_d * R.muRate K n) :=
            mul_le_mul hlam_le (hmu_ratio K n hKn) (R.muRate_pos _ _).le (by positivity)
        _ = (ε₀ * C_d) * R.muRate K n ^ 2 := by ring
        _ ≤ (1 / 16) * R.muRate K n ^ 2 := mul_le_mul_of_nonneg_right hεC (sq_nonneg _)
        _ = (R.muRate K n / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt2 : (if 1 < n then Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) else 0) ≤
      R.muRate K n / 4 := by
    split_ifs with h1n
    · have hlam_pred : R.lambdaRate K (n - 1) ≤ R.lambdaRate K n :=
        R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_valD h1n]; omega)
      have hsq : R.lambdaRate K (n - 1) * R.muRate K n ≤ (R.muRate K n / 4) ^ 2 := by
        calc R.lambdaRate K (n - 1) * R.muRate K n
            ≤ (ε₀ * R.muRate K n) * R.muRate K n :=
              mul_le_mul_of_nonneg_right (hlam_pred.trans hlam_le) hmu_pos.le
          _ = ε₀ * R.muRate K n ^ 2 := by ring
          _ ≤ (1 / 16) * R.muRate K n ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
          _ = (R.muRate K n / 4) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    · positivity
  rw [R.potentialV_def]
  linarith [R.lambdaRate_pos K n]

/-- Linear lower bound on the death rate: $d'(0) n \le \mu_n^{(K)}$ for all
$K, n \in \mathbb{Z}_{>0}$. -/
lemma derivWithin_d_zero_mul_le_muRate (K n : ℕ+) :
    derivWithin R.d (Set.Ici 0) 0 * (n : ℝ) ≤ R.muRate K n := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hx : (0 : ℝ) < (n : ℝ) / K := div_pos (Nat.cast_pos.mpr n.pos) hKpos
  have hmono := R.slope_d_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx.le
  rw [slope0_zero, slope0_of_ne_zero _ hx.ne'] at hmono
  have h1 := (le_div_iff₀ hx).mp hmono
  rw [R.muRate_def]
  calc derivWithin R.d (Set.Ici 0) 0 * (n : ℝ)
      = (K : ℝ) * (derivWithin R.d (Set.Ici 0) 0 * ((n : ℝ) / K)) := by field_simp [hKpos.ne']
    _ ≤ (K : ℝ) * R.d ((n : ℝ) / K) := mul_le_mul_of_nonneg_left h1 hKpos.le

/-- Linear growth and nonnegativity of the effective potential for $n \ge \tilde{x} K$. -/
theorem exists_potentialV_ge_linear :
    ∃ xTilde ≥ (1 : ℝ), ∀ (K n : ℕ+), xTilde * K ≤ n →
      0 ≤ R.potentialV K n ∧ (derivWithin R.d (Set.Ici 0) 0 / 2) * (n : ℝ) ≤ R.potentialV K n := by
  obtain ⟨xTilde, hxTilde, hge⟩ := R.exists_potentialV_ge_half_mu
  refine ⟨xTilde, hxTilde, fun K n hn ↦ ?_⟩
  have h1 := hge K n hn
  have h2 := R.derivWithin_d_zero_mul_le_muRate K n
  exact ⟨(div_pos (R.muRate_pos K n) two_pos).le.trans h1, by linarith⟩

/-- **Uniform lower bound on the effective potential (Section 5.2, lines 1649–1674).** The
effective potential $V_n(K)$ is uniformly bounded below over all $K, n \in \mathbb{Z}_{>0}$. -/
theorem exists_potentialV_ge_neg :
    ∃ ξ > 0, ∀ (K n : ℕ+), -ξ ≤ R.potentialV K n := by
  obtain ⟨xTilde, _, hlarge⟩ := R.exists_potentialV_ge_half_mu
  have hcont : ContinuousOn (derivWithin R.d (Set.Ici 0)) (Set.Icc 0 (xTilde + 1)) :=
    R.differentiableOn_derivWithin_d.continuousOn.mono Set.Icc_subset_Ici_self
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.bddAbove_image hcont
  let D : ℝ := max D₀ 0
  let ratio0 : ℝ := derivWithin R.b (Set.Ici 0) 0 / derivWithin R.d (Set.Ici 0) 0
  have hratio0_pos : 0 < ratio0 := div_pos R.derivWithin_b_zero_pos R.derivWithin_d_zero_pos
  let ξ : ℝ := max ((1 / 2 : ℝ) * Real.sqrt ratio0 * D) 1
  have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ξ, hξ_pos, fun K n ↦ ?_⟩
  by_cases hbig : xTilde * (K : ℝ) ≤ (n : ℝ)
  · have hge := hlarge K n hbig
    linarith [R.muRate_pos K n, hξ_pos]
  · push Not at hbig
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hV_step : (R.lambdaRate K n + R.muRate K n) / 2 -
        Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) ≤ R.potentialV K n := by
      rw [R.potentialV_def]
      have hsub : (if 1 < n then Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) else 0) ≤
          (R.lambdaRate K n + R.muRate K n) / 2 := by
        split_ifs with h1n
        · have hlam : R.lambdaRate K (n - 1) ≤ R.lambdaRate K n :=
            R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_valD h1n]; omega)
          have h1 : Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) ≤
              Real.sqrt (R.lambdaRate K n * R.muRate K n) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlam (R.muRate_pos _ _).le)
          have hamgm : Real.sqrt (R.lambdaRate K n * R.muRate K n) ≤
              (R.lambdaRate K n + R.muRate K n) / 2 := by
            have hsq : 0 ≤ (Real.sqrt (R.lambdaRate K n) - Real.sqrt (R.muRate K n)) ^ 2 :=
              sq_nonneg _
            rw [Real.sqrt_mul (R.lambdaRate_pos _ _).le]
            nlinarith [Real.sq_sqrt (R.lambdaRate_pos K n).le, Real.sq_sqrt (R.muRate_pos K n).le]
          exact h1.trans hamgm
        · linarith [R.lambdaRate_pos K n, R.muRate_pos K n]
      linarith
    have hrat_le : R.lambdaRate K n / R.muRate K n ≤ ratio0 := by
      have hx : 0 < (n : ℝ) / K := div_pos (Nat.cast_pos.mpr n.pos) hKpos
      have hmono := R.log_d_div_b_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx.le
      have hpos0 : 0 < slope0 R.d 0 / slope0 R.b 0 :=
        div_pos (R.slope_d_pos 0 le_rfl) (R.slope_b_pos 0 le_rfl)
      have hposx : 0 < slope0 R.d ((n : ℝ) / K) / slope0 R.b ((n : ℝ) / K) :=
        div_pos (R.slope_d_pos _ hx.le) (R.slope_b_pos _ hx.le)
      have hle := (Real.log_le_log_iff hpos0 hposx).mp hmono
      rw [slope0_zero, slope0_zero] at hpos0
      rw [slope0_zero, slope0_zero, slope0_of_ne_zero _ hx.ne', slope0_of_ne_zero _ hx.ne',
        div_div_div_cancel_right₀ hx.ne'] at hle
      have hinv := inv_anti₀ hpos0 hle
      rw [inv_div, inv_div] at hinv
      rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
      exact hinv
    have hmu_diff : R.muRate K (n + 1) - R.muRate K n ≤ D := by
      let x₁ : ℝ := (n : ℝ) / K
      let x₂ : ℝ := ((n + 1 : ℕ+) : ℝ) / K
      have hx₁ : 0 < x₁ := div_pos (Nat.cast_pos.mpr n.pos) hKpos
      have hx_lt : x₁ < x₂ := by
        refine div_lt_div_of_pos_right ?_ hKpos
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith
      have hx₂_le : x₂ ≤ xTilde + 1 := by
        dsimp only [x₂]
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
        rw [add_div]
        have h1 : (n : ℝ) / K < xTilde := (div_lt_iff₀ hKpos).mpr hbig
        have h2 : (1 : ℝ) / K ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast K.pos) hKpos.le
        linarith
      have hsub_Ici : Set.Icc x₁ x₂ ⊆ Set.Ici 0 := fun _ ht ↦ hx₁.le.trans ht.1
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope R.d hx_lt
        (R.continuousOn_d.mono hsub_Ici)
        (fun t ht ↦ (R.differentiableAt_d (hx₁.trans ht.1)).differentiableWithinAt)
      have hc_pos : 0 < c := hx₁.trans hc.1
      have hc_mem : c ∈ Set.Icc 0 (xTilde + 1) := ⟨hc_pos.le, hc.2.le.trans hx₂_le⟩
      have hdw : deriv R.d c = derivWithin R.d (Set.Ici 0) c :=
        ((R.differentiableAt_d hc_pos).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 c hc_pos.le)).symm
      have hderiv_le : deriv R.d c ≤ D := by
        rw [hdw]
        exact (hD₀ ⟨c, hc_mem, rfl⟩).trans (le_max_left D₀ 0)
      have hdiff_eq : x₂ - x₁ = (K : ℝ)⁻¹ := by
        dsimp only [x₁, x₂]
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
        field_simp [hKpos.ne']
        ring
      have hd_diff : R.d x₂ - R.d x₁ ≤ D * (K : ℝ)⁻¹ := by
        rw [← hdiff_eq]
        exact (div_le_iff₀ (sub_pos.mpr hx_lt)).mp (hslope ▸ hderiv_le)
      rw [R.muRate_def, R.muRate_def, ← mul_sub]
      calc (K : ℝ) * (R.d x₂ - R.d x₁) ≤ (K : ℝ) * (D * (K : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hd_diff hKpos.le
        _ = D := by field_simp [hKpos.ne']
    have hsqrt_diff : Real.sqrt (R.lambdaRate K n) *
        (Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n)) ≤
        (1 / 2 : ℝ) * Real.sqrt ratio0 * D := by
      have hmu_mono : R.muRate K n ≤ R.muRate K (n + 1) :=
        R.muRate_mono K (by change (n : ℕ) ≤ (n : ℕ) + 1; omega)
      have hden_pos : 0 < Real.sqrt (R.muRate K (n + 1)) + Real.sqrt (R.muRate K n) :=
        add_pos (Real.sqrt_pos.mpr (R.muRate_pos K (n + 1)))
          (Real.sqrt_pos.mpr (R.muRate_pos K n))
      have hdiff_eq : Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n) =
          (R.muRate K (n + 1) - R.muRate K n) /
            (Real.sqrt (R.muRate K (n + 1)) + Real.sqrt (R.muRate K n)) := by
        rw [eq_div_iff hden_pos.ne']
        nlinarith [Real.sq_sqrt (R.muRate_pos K (n + 1)).le,
          Real.sq_sqrt (R.muRate_pos K n).le]
      have hfrac_le : Real.sqrt (R.lambdaRate K n) /
          (Real.sqrt (R.muRate K (n + 1)) + Real.sqrt (R.muRate K n)) ≤
          (1 / 2 : ℝ) * Real.sqrt ratio0 := by
        have hden_ge : 2 * Real.sqrt (R.muRate K n) ≤
            Real.sqrt (R.muRate K (n + 1)) + Real.sqrt (R.muRate K n) := by
          linarith [Real.sqrt_le_sqrt hmu_mono]
        calc Real.sqrt (R.lambdaRate K n) /
              (Real.sqrt (R.muRate K (n + 1)) + Real.sqrt (R.muRate K n))
            ≤ Real.sqrt (R.lambdaRate K n) / (2 * Real.sqrt (R.muRate K n)) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
                (mul_pos two_pos (Real.sqrt_pos.mpr (R.muRate_pos K n))) hden_ge
          _ = (1 / 2 : ℝ) * Real.sqrt (R.lambdaRate K n / R.muRate K n) := by
              rw [Real.sqrt_div (R.lambdaRate_pos K n).le]; ring
          _ ≤ (1 / 2 : ℝ) * Real.sqrt ratio0 :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat_le) (by norm_num)
      calc Real.sqrt (R.lambdaRate K n) *
            (Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n))
          = (Real.sqrt (R.lambdaRate K n) /
              (Real.sqrt (R.muRate K (n + 1)) + Real.sqrt (R.muRate K n))) *
              (R.muRate K (n + 1) - R.muRate K n) := by rw [hdiff_eq]; ring
        _ ≤ ((1 / 2 : ℝ) * Real.sqrt ratio0) * D :=
            mul_le_mul hfrac_le hmu_diff (sub_nonneg.mpr hmu_mono) (by positivity)
    have halg : (R.lambdaRate K n + R.muRate K n) / 2 -
        Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) =
        (Real.sqrt (R.lambdaRate K n) - Real.sqrt (R.muRate K n)) ^ 2 / 2 -
          Real.sqrt (R.lambdaRate K n) *
            (Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n)) := by
      rw [Real.sqrt_mul (R.lambdaRate_pos K n).le]
      nlinarith [Real.sq_sqrt (R.lambdaRate_pos K n).le, Real.sq_sqrt (R.muRate_pos K n).le]
    have hξ_ge : (1 / 2 : ℝ) * Real.sqrt ratio0 * D ≤ ξ := le_max_left _ _
    linarith [hV_step, halg, sq_nonneg (Real.sqrt (R.lambdaRate K n) - Real.sqrt (R.muRate K n)),
      hsqrt_diff, hξ_ge]

end PotentialBounds

section DirichletFormAndSobolev

private lemma dirichlet_range_identity (K : ℕ+) (φ : ℕ+ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        -(starRingEnd ℂ (φ (pnatOfNatD k)) * R.formalLK K φ (pnatOfNatD k)).re =
      (∑ k ∈ Finset.range m,
        Real.sqrt (R.lambdaRate K (pnatOfNatD k) * R.muRate K (pnatOfNatD k + 1)) *
          ‖φ (pnatOfNatD k + 1) - φ (pnatOfNatD k)‖ ^ 2) +
      (∑ k ∈ Finset.range (m + 1),
        R.potentialV K (pnatOfNatD k) * ‖φ (pnatOfNatD k)‖ ^ 2) +
      Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) *
        (‖φ (pnatOfNatD m)‖ ^ 2 -
          (starRingEnd ℂ (φ (pnatOfNatD m)) * φ (pnatOfNatD m + 1)).re) := by
  have hre_symm : ∀ z w : ℂ, (starRingEnd ℂ z * w).re = (starRingEnd ℂ w * z).re := fun z w ↦ by
    simp [Complex.mul_re]; ring
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, pnatOfNatD_zero]
    have h12 : (1 + 1 : ℕ+) = 2 := rfl
    rw [h12, R.formalLK_one, R.potentialV_one, mul_sub, Complex.sub_re]
    have h1 : (starRingEnd ℂ (φ 1) *
        ((Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) : ℂ) * φ 2)).re =
        Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) * (starRingEnd ℂ (φ 1) * φ 2).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have h2 : (starRingEnd ℂ (φ 1) *
        (((R.lambdaRate K 1 + R.muRate K 1 : ℝ) : ℂ) * φ 1)).re =
        (R.lambdaRate K 1 + R.muRate K 1) * ‖φ 1‖ ^ 2 := by
      rw [mul_left_comm, Complex.re_ofReal_mul, ← norm_sq_eq_re_conj_mulD]
    rw [h1, h2]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : 1 < pnatOfNatD (m + 1) := one_lt_pnatOfNatD_succ m
    rw [R.formalLK_of_one_lt K _ hlt, R.potentialV_of_one_lt K hlt,
      pnatOfNatD_succ_sub_one, pnatOfNatD_succ]
    have hterm : -(starRingEnd ℂ (φ (pnatOfNatD m + 1)) *
        ((Real.sqrt (R.lambdaRate K (pnatOfNatD m + 1) * R.muRate K (pnatOfNatD m + 1 + 1)) : ℂ) *
            φ (pnatOfNatD m + 1 + 1) +
          (Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) : ℂ) *
            φ (pnatOfNatD m) -
          ((R.lambdaRate K (pnatOfNatD m + 1) + R.muRate K (pnatOfNatD m + 1) : ℝ) : ℂ) *
            φ (pnatOfNatD m + 1))).re =
        (R.lambdaRate K (pnatOfNatD m + 1) + R.muRate K (pnatOfNatD m + 1)) *
            ‖φ (pnatOfNatD m + 1)‖ ^ 2 -
          Real.sqrt (R.lambdaRate K (pnatOfNatD m + 1) * R.muRate K (pnatOfNatD m + 1 + 1)) *
            (starRingEnd ℂ (φ (pnatOfNatD m + 1)) * φ (pnatOfNatD m + 1 + 1)).re -
          Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) *
            (starRingEnd ℂ (φ (pnatOfNatD m)) * φ (pnatOfNatD m + 1)).re := by
      rw [mul_sub, mul_add, Complex.sub_re, Complex.add_re]
      have h1 : (starRingEnd ℂ (φ (pnatOfNatD m + 1)) *
          ((Real.sqrt (R.lambdaRate K (pnatOfNatD m + 1) *
              R.muRate K (pnatOfNatD m + 1 + 1)) : ℂ) *
            φ (pnatOfNatD m + 1 + 1))).re =
          Real.sqrt (R.lambdaRate K (pnatOfNatD m + 1) * R.muRate K (pnatOfNatD m + 1 + 1)) *
            (starRingEnd ℂ (φ (pnatOfNatD m + 1)) * φ (pnatOfNatD m + 1 + 1)).re := by
        rw [mul_left_comm, Complex.re_ofReal_mul]
      have h2 : (starRingEnd ℂ (φ (pnatOfNatD m + 1)) *
          ((Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) : ℂ) *
            φ (pnatOfNatD m))).re =
          Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) *
            (starRingEnd ℂ (φ (pnatOfNatD m)) * φ (pnatOfNatD m + 1)).re := by
        rw [mul_left_comm, Complex.re_ofReal_mul, hre_symm]
      have h3 : (starRingEnd ℂ (φ (pnatOfNatD m + 1)) *
          (((R.lambdaRate K (pnatOfNatD m + 1) + R.muRate K (pnatOfNatD m + 1) : ℝ) : ℂ) *
            φ (pnatOfNatD m + 1))).re =
          (R.lambdaRate K (pnatOfNatD m + 1) + R.muRate K (pnatOfNatD m + 1)) *
            ‖φ (pnatOfNatD m + 1)‖ ^ 2 := by
        rw [mul_left_comm, Complex.re_ofReal_mul, ← norm_sq_eq_re_conj_mulD]
      rw [h1, h2, h3]; ring
    rw [hterm, norm_sub_sq_complexD (φ (pnatOfNatD m)) (φ (pnatOfNatD m + 1))]
    ring

/-- Exact discrete Dirichlet form identity for `R.calLKCore K` on `c00Submodule`. -/
theorem neg_re_inner_calLKCore_eq_dirichlet (K : ℕ+) (v : (R.calLKCore K).domain) :
    (-⟪(v : l2Seq), R.calLKCore K v⟫_ℂ).re =
      (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
          ‖(v : l2Seq) (n + 1) - (v : l2Seq) n‖ ^ 2) +
        ∑' n : ℕ+, R.potentialV K n * ‖(v : l2Seq) n‖ ^ 2 := by
  obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule
    (by simpa [R.calLKCore_domain] using v.2)
  have hLHS : (-⟪(v : l2Seq), R.calLKCore K v⟫_ℂ).re =
      ∑ k ∈ Finset.range (N + 1),
        -(starRingEnd ℂ ((v : l2Seq) (pnatOfNatD k)) *
          R.formalLK K (fun m ↦ (v : l2Seq) m) (pnatOfNatD k)).re := by
    rw [Complex.neg_re, lp.inner_eq_tsum, tsum_pnat_eq_sum_rangeD (N := N + 1),
      Complex.re_sum, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [R.calLKCore_apply, complex_inner_eqD]
    · intro n hn
      rw [hN n (by omega), inner_zero_left]
  have h1 : ∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
        ‖(v : l2Seq) (n + 1) - (v : l2Seq) n‖ ^ 2 =
      ∑ k ∈ Finset.range N,
        Real.sqrt (R.lambdaRate K (pnatOfNatD k) * R.muRate K (pnatOfNatD k + 1)) *
          ‖(v : l2Seq) (pnatOfNatD k + 1) - (v : l2Seq) (pnatOfNatD k)‖ ^ 2 := by
    refine tsum_pnat_eq_sum_rangeD (N := N) fun n hn ↦ ?_
    rw [hN n hn, hN (n + 1) (by change N < (n : ℕ) + 1; omega)]
    simp
  have h2 : ∑' n : ℕ+, R.potentialV K n * ‖(v : l2Seq) n‖ ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
        R.potentialV K (pnatOfNatD k) * ‖(v : l2Seq) (pnatOfNatD k)‖ ^ 2 := by
    refine tsum_pnat_eq_sum_rangeD (N := N + 1) fun n hn ↦ ?_
    rw [hN n (by omega)]
    simp
  have hid := R.dirichlet_range_identity K (fun m ↦ (v : l2Seq) m) N
  have hvN : (v : l2Seq) (pnatOfNatD N) = 0 := hN (pnatOfNatD N) (by change N < N + 1; omega)
  rw [hvN] at hid
  simp only [norm_zero, zero_pow two_ne_zero, map_zero, zero_mul, Complex.zero_re, sub_self,
    mul_zero, add_zero] at hid
  rw [hLHS, hid, h1, h2]

/-- Summability of both Dirichlet form series for exponentially decaying sequences. -/
theorem summable_dirichlet_terms_of_exp_decay (K : ℕ+) {φ : ℕ+ → ℂ}
    (hφ : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖φ n‖ ≤ C * r ^ (n : ℕ)) :
    Summable (fun n : ℕ+ ↦
      Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2) ∧
    Summable (fun n : ℕ+ ↦ R.potentialV K n * ‖φ n‖ ^ 2) := by
  obtain ⟨C, hC, r, hr, hφ_bd⟩ := hφ
  have hr0 : 0 < r := hr.1
  obtain ⟨M, _, q, hq, hbd_diag, hbd_off⟩ := R.exists_rate_mul_pow_le_of_lt_one K hr
  have hq0 : 0 < q := hq.1
  have hqr_lt : q * r < 1 := by nlinarith [hq.1, hq.2, hr.1, hr.2]
  have hq2 : Summable (fun k : ℕ ↦ (q * r) ^ k) :=
    summable_geometric_of_lt_one (mul_nonneg hq0.le hr0.le) hqr_lt
  constructor
  · rw [summable_pnat_iff_natD]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (fun k ↦ ?_) (hq2.mul_left (4 * M * C ^ 2 * (q * r)))
    let n : ℕ+ := pnatOfNatD k
    have hdiff : ‖φ (n + 1) - φ n‖ ≤ 2 * C * r ^ (n : ℕ) := by
      have hn1 : ‖φ (n + 1)‖ ≤ C * r ^ (n : ℕ) := by
        calc ‖φ (n + 1)‖ ≤ C * r ^ ((n + 1 : ℕ+) : ℕ) := hφ_bd (n + 1)
          _ = C * (r ^ (n : ℕ) * r) := by change C * r ^ ((n : ℕ) + 1) = _; rw [pow_succ]
          _ ≤ C * (r ^ (n : ℕ) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hr.2.le (pow_nonneg hr0.le _)) hC.le
          _ = C * r ^ (n : ℕ) := by ring
      calc ‖φ (n + 1) - φ n‖ ≤ ‖φ (n + 1)‖ + ‖φ n‖ := norm_sub_le _ _
        _ ≤ C * r ^ (n : ℕ) + C * r ^ (n : ℕ) := add_le_add hn1 (hφ_bd n)
        _ = 2 * C * r ^ (n : ℕ) := by ring
    calc Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2
        ≤ Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * (2 * C * r ^ (n : ℕ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (Real.sqrt_nonneg _)
      _ = 4 * C ^ 2 * r ^ (n : ℕ) *
            (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ)) := by ring
      _ ≤ 4 * C ^ 2 * r ^ (n : ℕ) * (M * q ^ (n : ℕ)) :=
          mul_le_mul_of_nonneg_left (hbd_off n) (by positivity)
      _ = 4 * M * C ^ 2 * (q * r) * (q * r) ^ k := by
          change 4 * C ^ 2 * r ^ (k + 1) * (M * q ^ (k + 1)) = _
          rw [pow_succ', pow_succ', mul_pow]; ring
  · rw [summable_pnat_iff_natD]
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ 3 * M * C ^ 2 * (q * r) * (q * r) ^ k)
      (hq2.mul_left _) fun k ↦ ?_
    let n : ℕ+ := pnatOfNatD k
    have hV_abs : |R.potentialV K n| ≤
        (R.lambdaRate K n + R.muRate K n) +
          2 * Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) := by
      have hpred : (if 1 < n then Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) else 0) ≤
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) := by
        split_ifs with h1n
        · exact Real.sqrt_le_sqrt (mul_le_mul
            (R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_valD h1n]; omega))
            (R.muRate_mono K (by change (n : ℕ) ≤ (n : ℕ) + 1; omega))
            (R.muRate_pos _ _).le (R.lambdaRate_pos _ _).le)
        · exact Real.sqrt_nonneg _
      have hpred_nonneg :
          0 ≤ if 1 < n then Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) else 0 := by
        split_ifs <;> positivity
      rw [R.potentialV_def, abs_le]
      constructor <;> linarith [R.lambdaRate_pos K n, R.muRate_pos K n,
        Real.sqrt_nonneg (R.lambdaRate K n * R.muRate K (n + 1))]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ n‖)]
    calc |R.potentialV K n| * ‖φ n‖ ^ 2
        ≤ ((R.lambdaRate K n + R.muRate K n) +
            2 * Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1))) *
            (C * r ^ (n : ℕ)) ^ 2 :=
          mul_le_mul hV_abs (pow_le_pow_left₀ (norm_nonneg _) (hφ_bd n) 2) (sq_nonneg _)
            (add_nonneg (add_pos (R.lambdaRate_pos K n) (R.muRate_pos K n)).le (by positivity))
      _ = C ^ 2 * r ^ (n : ℕ) * ((R.lambdaRate K n + R.muRate K n) * r ^ (n : ℕ) +
            2 * (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ))) := by ring
      _ ≤ C ^ 2 * r ^ (n : ℕ) * (M * q ^ (n : ℕ) + 2 * (M * q ^ (n : ℕ))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hbd_diag n) (mul_le_mul_of_nonneg_left (hbd_off n) (by norm_num)))
            (by positivity)
      _ = 3 * M * C ^ 2 * (q * r) * (q * r) ^ k := by
          change C ^ 2 * r ^ (k + 1) * (M * q ^ (k + 1) + 2 * (M * q ^ (k + 1))) = _
          rw [pow_succ', pow_succ', mul_pow]; ring

/-- **Repaired discrete Dirichlet form identity (Section 5.2, lines 1617–1625).** For any sequence
$\phi \in \mathrm{Dom}(\mathcal{L}_K)$ decaying exponentially fast,
$-\mathrm{Re}\langle \phi, \mathcal{L}_K \phi \rangle =
\sum_{n \ge 1} \sqrt{\lambda_n^{(K)} \mu_{n+1}^{(K)}} \|\phi(n+1) - \phi(n)\|^2 +
\sum_{n \ge 1} V_n(K) \|\phi(n)\|^2$, without the extra boundary term
$-\frac{1}{2}\sqrt{\lambda_1^{(K)} \mu_2^{(K)}} \phi(1)^2$. -/
theorem neg_inner_calLK_eq_dirichlet (K : ℕ+) (φ : (R.calLK K).domain)
    (hφ : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ)) :
    (-⟪(φ : l2Seq), R.calLK K φ⟫_ℂ).re =
      (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
          ‖(φ : l2Seq) (n + 1) - (φ : l2Seq) n‖ ^ 2) +
        ∑' n : ℕ+, R.potentialV K n * ‖(φ : l2Seq) n‖ ^ 2 := by
  obtain ⟨hsum1, hsum2⟩ := R.summable_dirichlet_terms_of_exp_decay K hφ
  obtain ⟨C, hC, r, hr, hφ_bd⟩ := hφ
  have hr0 : 0 < r := hr.1
  obtain ⟨M, _, q, hq, _, hbd_off⟩ := R.exists_rate_mul_pow_le_of_lt_one K hr
  have hq0 : 0 < q := hq.1
  have hLHS_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      -(starRingEnd ℂ ((φ : l2Seq) (pnatOfNatD k)) *
        R.formalLK K (fun j ↦ (φ : l2Seq) j) (pnatOfNatD k)).re)
      atTop (𝓝 (-⟪(φ : l2Seq), R.calLK K φ⟫_ℂ).re) := by
    have hhs := ((lp.hasSum_inner (φ : l2Seq) (R.calLK K φ)).map
      Complex.reCLM Complex.reCLM.continuous).neg
    have hhs_nat : HasSum (fun k : ℕ ↦ -(starRingEnd ℂ ((φ : l2Seq) (pnatOfNatD k)) *
        R.formalLK K (fun j ↦ (φ : l2Seq) j) (pnatOfNatD k)).re)
        (-⟪(φ : l2Seq), R.calLK K φ⟫_ℂ).re := by
      rw [Complex.neg_re]
      have h1 := (natEquivPNatD.hasSum_iff).mpr hhs
      refine h1.congr_fun fun k ↦ ?_
      change _ = -(⟪(φ : l2Seq) (pnatOfNatD k), (R.calLK K φ : l2Seq) (pnatOfNatD k)⟫_ℂ).re
      rw [R.calLK_apply, complex_inner_eqD]
    exact hhs_nat.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h1_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
      Real.sqrt (R.lambdaRate K (pnatOfNatD k) * R.muRate K (pnatOfNatD k + 1)) *
        ‖(φ : l2Seq) (pnatOfNatD k + 1) - (φ : l2Seq) (pnatOfNatD k)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
        ‖(φ : l2Seq) (n + 1) - (φ : l2Seq) n‖ ^ 2)) := by
    rw [tsum_pnat_eq_tsum_natD]
    exact (summable_pnat_iff_natD.mp hsum1).hasSum.tendsto_sum_nat
  have h2_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      R.potentialV K (pnatOfNatD k) * ‖(φ : l2Seq) (pnatOfNatD k)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ+, R.potentialV K n * ‖(φ : l2Seq) n‖ ^ 2)) := by
    rw [tsum_pnat_eq_tsum_natD]
    exact (summable_pnat_iff_natD.mp hsum2).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hbd_lim : Tendsto (fun m : ℕ ↦
      Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) *
        (‖(φ : l2Seq) (pnatOfNatD m)‖ ^ 2 -
          (starRingEnd ℂ ((φ : l2Seq) (pnatOfNatD m)) * (φ : l2Seq) (pnatOfNatD m + 1)).re))
      atTop (𝓝 0) := by
    have hqr_lt : q * r < 1 := by nlinarith [hq.1, hq.2, hr.1, hr.2]
    have hzero : Tendsto (fun m : ℕ ↦ 2 * M * C ^ 2 * (q * r) * (q * r) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hq0.le hr0.le) hqr_lt).const_mul
          (2 * M * C ^ 2 * (q * r))
    refine squeeze_zero_norm (fun m ↦ ?_) hzero
    let n : ℕ+ := pnatOfNatD m
    have hre_le : |(starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)).re| ≤
        ‖(φ : l2Seq) n‖ * ‖(φ : l2Seq) (n + 1)‖ := by
      calc |(starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)).re|
          ≤ ‖starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)‖ := Complex.abs_re_le_norm _
        _ = ‖(φ : l2Seq) n‖ * ‖(φ : l2Seq) (n + 1)‖ := by rw [norm_mul, Complex.norm_conj]
    have hn1 : ‖(φ : l2Seq) (n + 1)‖ ≤ C * r ^ (n : ℕ) := by
      calc ‖(φ : l2Seq) (n + 1)‖ ≤ C * r ^ ((n + 1 : ℕ+) : ℕ) := hφ_bd (n + 1)
        _ = C * (r ^ (n : ℕ) * r) := by change C * r ^ ((n : ℕ) + 1) = _; rw [pow_succ]
        _ ≤ C * (r ^ (n : ℕ) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr.2.le (pow_nonneg hr0.le _)) hC.le
        _ = C * r ^ (n : ℕ) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbracket : |‖(φ : l2Seq) n‖ ^ 2 -
        (starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)).re| ≤
        2 * C ^ 2 * (r ^ (n : ℕ)) ^ 2 := by
      calc |‖(φ : l2Seq) n‖ ^ 2 - (starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)).re|
          ≤ |‖(φ : l2Seq) n‖ ^ 2| + |(starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)).re| :=
            abs_sub _ _
        _ ≤ ‖(φ : l2Seq) n‖ ^ 2 + ‖(φ : l2Seq) n‖ * ‖(φ : l2Seq) (n + 1)‖ := by
            rw [abs_of_nonneg (sq_nonneg _)]; exact add_le_add le_rfl hre_le
        _ ≤ (C * r ^ (n : ℕ)) ^ 2 + (C * r ^ (n : ℕ)) * (C * r ^ (n : ℕ)) :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hφ_bd n) 2)
              (mul_le_mul (hφ_bd n) hn1 (norm_nonneg _) (by positivity))
        _ = 2 * C ^ 2 * (r ^ (n : ℕ)) ^ 2 := by ring
    calc Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
          |‖(φ : l2Seq) n‖ ^ 2 - (starRingEnd ℂ ((φ : l2Seq) n) * (φ : l2Seq) (n + 1)).re|
        ≤ Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * (2 * C ^ 2 * (r ^ (n : ℕ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hbracket (Real.sqrt_nonneg _)
      _ = 2 * C ^ 2 * r ^ (n : ℕ) *
            (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ)) := by ring
      _ ≤ 2 * C ^ 2 * r ^ (n : ℕ) * (M * q ^ (n : ℕ)) :=
          mul_le_mul_of_nonneg_left (hbd_off n) (by positivity)
      _ = 2 * M * C ^ 2 * (q * r) * (q * r) ^ m := by
          change 2 * C ^ 2 * r ^ (m + 1) * (M * q ^ (m + 1)) = _
          rw [pow_succ', pow_succ', mul_pow]; ring
  have hRHS_lim := (h1_lim.add h2_lim).add hbd_lim
  rw [add_zero] at hRHS_lim
  have heq_fun : (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      -(starRingEnd ℂ ((φ : l2Seq) (pnatOfNatD k)) *
        R.formalLK K (fun j ↦ (φ : l2Seq) j) (pnatOfNatD k)).re) =
      fun m : ℕ ↦
        ((∑ k ∈ Finset.range m,
          Real.sqrt (R.lambdaRate K (pnatOfNatD k) * R.muRate K (pnatOfNatD k + 1)) *
            ‖(φ : l2Seq) (pnatOfNatD k + 1) - (φ : l2Seq) (pnatOfNatD k)‖ ^ 2) +
        (∑ k ∈ Finset.range (m + 1),
          R.potentialV K (pnatOfNatD k) * ‖(φ : l2Seq) (pnatOfNatD k)‖ ^ 2)) +
        Real.sqrt (R.lambdaRate K (pnatOfNatD m) * R.muRate K (pnatOfNatD m + 1)) *
          (‖(φ : l2Seq) (pnatOfNatD m)‖ ^ 2 -
            (starRingEnd ℂ ((φ : l2Seq) (pnatOfNatD m)) * (φ : l2Seq) (pnatOfNatD m + 1)).re) :=
    funext fun m ↦ R.dirichlet_range_identity K (fun j ↦ (φ : l2Seq) j) m
  exact tendsto_nhds_unique hLHS_lim (heq_fun ▸ hRHS_lim)

/-- Real-valued specialization of the repaired discrete Dirichlet form identity. -/
theorem neg_inner_calLK_eq_dirichlet_of_real (K : ℕ+) (φ : (R.calLK K).domain)
    (hreal : ∀ n : ℕ+, ((φ : l2Seq) n).im = 0)
    (hφ : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ)) :
    (-⟪(φ : l2Seq), R.calLK K φ⟫_ℂ).re =
      (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
          (((φ : l2Seq) (n + 1)).re - ((φ : l2Seq) n).re) ^ 2) +
        ∑' n : ℕ+, R.potentialV K n * ((φ : l2Seq) n).re ^ 2 := by
  rw [R.neg_inner_calLK_eq_dirichlet K φ hφ]
  have hsq : ∀ z : ℂ, z.im = 0 → ‖z‖ ^ 2 = z.re ^ 2 := fun z hz ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]; ring
  congr 1
  · refine tsum_congr fun n ↦ ?_
    have him : ((φ : l2Seq) (n + 1) - (φ : l2Seq) n).im = 0 := by
      simp [hreal (n + 1), hreal n]
    rw [hsq _ him, Complex.sub_re]
  · refine tsum_congr fun n ↦ ?_
    rw [hsq _ (hreal n)]

/-- **Counterexample to the extra boundary term in Section 5.2 (lines 1617–1625).** For every
model `R : BirthDeathRates` and every $K \in \mathbb{Z}_{>0}$, the unit basis vector
$\phi = e_1 \in \mathrm{Dom}(\mathcal{L}_K)$ is real-valued, normalized, and decays exponentially
fast, yet fails the literal stated formula with the extra boundary term because
$\frac{1}{2}\sqrt{\lambda_1^{(K)} \mu_2^{(K)}} > 0$. -/
theorem diri_literal_counterexample (K : ℕ+) :
    ∃ φ : (R.calLK K).domain,
      ‖(φ : l2Seq)‖ = 1 ∧
      (∀ n : ℕ+, ((φ : l2Seq) n).im = 0) ∧
      (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ)) ∧
      (-⟪(φ : l2Seq), R.calLK K φ⟫_ℂ).re ≠
        (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
            ‖(φ : l2Seq) (n + 1) - (φ : l2Seq) n‖ ^ 2) +
          (∑' n : ℕ+, R.potentialV K n * ‖(φ : l2Seq) n‖ ^ 2) -
          (1 / 2 : ℝ) * Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) * ‖(φ : l2Seq) 1‖ ^ 2 := by
  let e1 : l2Seq := lp.single 2 (1 : ℕ+) (1 : ℂ)
  have he1_dom : e1 ∈ (R.calLK K).domain :=
    (R.calLKCore_le_calLK K).1 (R.calLKCore_domain K ▸ lp_single_mem_c00Submodule 1 1)
  have he1_self : e1 1 = 1 := lp.single_apply_self (E := fun _ : ℕ+ ↦ ℂ) 2 (1 : ℕ+) (1 : ℂ)
  have he1_ne : ∀ {n : ℕ+}, n ≠ 1 → e1 n = 0 := fun hn ↦
    lp.single_apply_ne (E := fun _ : ℕ+ ↦ ℂ) 2 (1 : ℕ+) (1 : ℂ) hn
  have hdecay : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖e1 n‖ ≤ C * r ^ (n : ℕ) := by
    refine ⟨2, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    by_cases hn : n = 1
    · subst hn; rw [he1_self]; norm_num
    · rw [he1_ne hn, norm_zero]; positivity
  refine ⟨⟨e1, he1_dom⟩, ?_, ?_, hdecay, ?_⟩
  · simp [e1]
  · intro n
    by_cases hn : n = 1
    · subst hn; rw [he1_self]; simp
    · rw [he1_ne hn]; simp
  · rw [R.neg_inner_calLK_eq_dirichlet K ⟨e1, he1_dom⟩ hdecay]
    have h1 : ‖e1 1‖ ^ 2 = 1 := by rw [he1_self]; norm_num
    have hpos : 0 < (1 / 2 : ℝ) * Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) * ‖e1 1‖ ^ 2 := by
      rw [h1, mul_one]
      exact mul_pos (by norm_num)
        (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K 1) (R.muRate_pos K 2)))
    linarith

/-- **Modified Sobolev inequality (sharp form, Section 5.2, lines 1676–1686).** For any uniform
potential lower bound $-\xi \le V_n(K)$ ($\xi > 0$) and any normalized exponentially decaying
$\phi \in \mathrm{Dom}(\mathcal{L}_K)$ satisfying $\|\mathcal{L}_K \phi + \rho \phi\| \le \delta$,
the Dirichlet plus truncated potential energy is bounded by $1 + \rho + \xi + \delta$. -/
theorem sobmodif_bound (K : ℕ+) {ξ ρ δ : ℝ} (hξ : 0 < ξ)
    (hV : ∀ n : ℕ+, -ξ ≤ R.potentialV K n)
    (φ : (R.calLK K).domain) (hnorm : ‖(φ : l2Seq)‖ = 1)
    (hφ : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ))
    (hres : ‖R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)‖ ≤ δ) :
    (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
        ‖(φ : l2Seq) (n + 1) - (φ : l2Seq) n‖ ^ 2) +
      ∑' n : ℕ+, max 1 (R.potentialV K n) * ‖(φ : l2Seq) n‖ ^ 2 ≤ 1 + ρ + ξ + δ := by
  obtain ⟨_, hsumV⟩ := R.summable_dirichlet_terms_of_exp_decay K hφ
  have hsum_norm : Summable (fun n : ℕ+ ↦ ‖(φ : l2Seq) n‖ ^ 2) :=
    memℓp_two_iff_summable_norm_sqD.mp (lp.memℓp (φ : l2Seq))
  have htsum_norm : ∑' n : ℕ+, ‖(φ : l2Seq) n‖ ^ 2 = 1 := by
    have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (φ : l2Seq)).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm, one_pow] at h
    exact h
  have hpt : ∀ n : ℕ+, max 1 (R.potentialV K n) * ‖(φ : l2Seq) n‖ ^ 2 ≤
      R.potentialV K n * ‖(φ : l2Seq) n‖ ^ 2 + (1 + ξ) * ‖(φ : l2Seq) n‖ ^ 2 := fun n ↦ by
    have hmax : max 1 (R.potentialV K n) ≤ R.potentialV K n + (1 + ξ) :=
      max_le (by linarith [hV n]) (by linarith [hξ])
    calc max 1 (R.potentialV K n) * ‖(φ : l2Seq) n‖ ^ 2
        ≤ (R.potentialV K n + (1 + ξ)) * ‖(φ : l2Seq) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
      _ = R.potentialV K n * ‖(φ : l2Seq) n‖ ^ 2 + (1 + ξ) * ‖(φ : l2Seq) n‖ ^ 2 := by ring
  have hsum_max : Summable (fun n : ℕ+ ↦ max 1 (R.potentialV K n) * ‖(φ : l2Seq) n‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (sq_nonneg _))
      hpt (hsumV.add (hsum_norm.mul_left (1 + ξ)))
  have hmax_le : ∑' n : ℕ+, max 1 (R.potentialV K n) * ‖(φ : l2Seq) n‖ ^ 2 ≤
      (∑' n : ℕ+, R.potentialV K n * ‖(φ : l2Seq) n‖ ^ 2) + (1 + ξ) := by
    have h := hsum_max.tsum_le_tsum hpt (hsumV.add (hsum_norm.mul_left (1 + ξ)))
    rw [hsumV.tsum_add (hsum_norm.mul_left (1 + ξ)), tsum_mul_left, htsum_norm, mul_one] at h
    exact h
  have hinner_le : (-⟪(φ : l2Seq), R.calLK K φ⟫_ℂ).re ≤ ρ + δ := by
    have hsplit : -⟪(φ : l2Seq), R.calLK K φ⟫_ℂ =
        ⟪(φ : l2Seq), (ρ : ℂ) • (φ : l2Seq)⟫_ℂ -
          ⟪(φ : l2Seq), R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)⟫_ℂ := by
      rw [← inner_sub_right]
      have : (ρ : ℂ) • (φ : l2Seq) - (R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)) = -(R.calLK K φ) := by
        abel
      rw [this, inner_neg_right]
    have hre_self : (⟪(φ : l2Seq), (φ : l2Seq)⟫_ℂ).re = ‖(φ : l2Seq)‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (φ : l2Seq)).symm
    rw [hsplit, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul, hre_self,
      hnorm, one_pow, mul_one]
    have hcs : -(⟪(φ : l2Seq), R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)⟫_ℂ).re ≤ δ := by
      calc -(⟪(φ : l2Seq), R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)⟫_ℂ).re
          ≤ |(⟪(φ : l2Seq), R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)⟫_ℂ).re| := neg_le_abs _
        _ ≤ ‖⟪(φ : l2Seq), R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(φ : l2Seq)‖ * ‖R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)‖ := norm_inner_le_norm _ _
        _ = ‖R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)‖ := by rw [hnorm, one_mul]
        _ ≤ δ := hres
    linarith
  have hdiri := R.neg_inner_calLK_eq_dirichlet K φ hφ
  linarith

/-- **Modified Sobolev inequality (paper's stated upper bound, Section 5.2, lines 1676–1686).**
Direct corollary of `sobmodif_bound` including the extra positive boundary term
$+\frac{1}{2}\sqrt{\lambda_1^{(K)} \mu_2^{(K)}}$ from the source statement. -/
theorem sobmodif_bound_paper (K : ℕ+) {ξ ρ δ : ℝ} (hξ : 0 < ξ)
    (hV : ∀ n : ℕ+, -ξ ≤ R.potentialV K n)
    (φ : (R.calLK K).domain) (hnorm : ‖(φ : l2Seq)‖ = 1)
    (hφ : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ))
    (hres : ‖R.calLK K φ + (ρ : ℂ) • (φ : l2Seq)‖ ≤ δ) :
    (∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
        ‖(φ : l2Seq) (n + 1) - (φ : l2Seq) n‖ ^ 2) +
      ∑' n : ℕ+, max 1 (R.potentialV K n) * ‖(φ : l2Seq) n‖ ^ 2 ≤
      1 + ρ + ξ + δ + (1 / 2 : ℝ) * Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) := by
  have h := R.sobmodif_bound K hξ hV φ hnorm hφ hres
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) := by positivity
  linarith

/-- **Domain-wide potential energy bound on `Dom(calLK)`.** For every
$v \in \mathrm{Dom}(\mathcal{L}_K)$ (without requiring exponential decay) and any uniform
potential lower bound $-\xi \le V_n(K)$, the shifted potential energy is summable and bounded by
$-\mathrm{Re}\langle v, \mathcal{L}_K v \rangle + \xi \|v\|^2$. -/
theorem summable_and_tsum_potentialV_add_mul_norm_sq_le (K : ℕ+) {ξ : ℝ}
    (hV : ∀ n : ℕ+, -ξ ≤ R.potentialV K n) (v : (R.calLK K).domain) :
    Summable (fun n : ℕ+ ↦ (R.potentialV K n + ξ) * ‖(v : l2Seq) n‖ ^ 2) ∧
      ∑' n : ℕ+, (R.potentialV K n + ξ) * ‖(v : l2Seq) n‖ ^ 2 ≤
        (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re + ξ * ‖(v : l2Seq)‖ ^ 2 := by
  have hcl : (R.calLKCore K).IsClosable := (R.calLKCore_isEssentiallySelfAdjoint K).isClosable
  have hv_mem : ((v : l2Seq), R.calLK K v) ∈
      _root_.closure ((R.calLKCore K).graph : Set (l2Seq × l2Seq)) := by
    rw [← Submodule.topologicalClosure_coe, hcl.graph_closure_eq_closure_graph, ← R.calLK_def K]
    exact (R.calLK K).mem_graph v
  obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp hv_mem
  have hdom_seq : ∀ m : ℕ, ∃ u : (R.calLKCore K).domain,
      (u : l2Seq) = (p m).1 ∧ R.calLKCore K u = (p m).2 := fun m ↦ by
    obtain ⟨u, hu1, hu2⟩ := (R.calLKCore K).mem_graph_iff.mp (hp_mem m)
    exact ⟨u, hu1, hu2⟩
  choose u hu1 hu2 using hdom_seq
  have hu_tend : Tendsto (fun m : ℕ ↦ (u m : l2Seq)) atTop (𝓝 (v : l2Seq)) :=
    (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu1 m).symm
  have hLu_tend : Tendsto (fun m : ℕ ↦ R.calLKCore K (u m)) atTop (𝓝 (R.calLK K v)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu2 m).symm
  have hfin : ∀ S : Finset ℕ+,
      ∑ n ∈ S, (R.potentialV K n + ξ) * ‖(v : l2Seq) n‖ ^ 2 ≤
        (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re + ξ * ‖(v : l2Seq)‖ ^ 2 := by
    intro S
    have hseq_le : ∀ m : ℕ,
        ∑ n ∈ S, (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2 ≤
          (-⟪(u m : l2Seq), R.calLKCore K (u m)⟫_ℂ).re + ξ * ‖(u m : l2Seq)‖ ^ 2 := fun m ↦ by
      have hdiri := R.neg_re_inner_calLKCore_eq_dirichlet K (u m)
      have hsum_norm : Summable (fun n : ℕ+ ↦ ‖(u m : l2Seq) n‖ ^ 2) :=
        memℓp_two_iff_summable_norm_sqD.mp (lp.memℓp (u m : l2Seq))
      have htsum_norm : ∑' n : ℕ+, ‖(u m : l2Seq) n‖ ^ 2 = ‖(u m : l2Seq)‖ ^ 2 := by
        have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (u m : l2Seq)).tsum_eq
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
      obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule
        (by simpa [R.calLKCore_domain] using (u m).2)
      have hsumV : Summable (fun n : ℕ+ ↦ R.potentialV K n * ‖(u m : l2Seq) n‖ ^ 2) := by
        refine summable_of_ne_finset_zero (s := (Finset.range N).image pnatOfNatD) fun n hn ↦ ?_
        have hgt : N < (n : ℕ) := by
          by_contra hle
          push Not at hle
          refine hn (Finset.mem_image.mpr ⟨(n : ℕ) - 1, ?_, ?_⟩)
          · rw [Finset.mem_range]; have := n.pos; omega
          · exact PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
        simp [hN n hgt]
      have hsum_add : Summable (fun n : ℕ+ ↦ (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2) := by
        have hfun : (fun n : ℕ+ ↦ (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2) =
            fun n ↦ R.potentialV K n * ‖(u m : l2Seq) n‖ ^ 2 + ξ * ‖(u m : l2Seq) n‖ ^ 2 := by
          funext n; ring
        rw [hfun]
        exact hsumV.add (hsum_norm.mul_left ξ)
      have hS_le : ∑ n ∈ S, (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2 ≤
          ∑' n : ℕ+, (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2 :=
        hsum_add.sum_le_tsum S fun n _ ↦ mul_nonneg (by linarith [hV n]) (sq_nonneg _)
      have htsum_eq : ∑' n : ℕ+, (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2 =
          (∑' n : ℕ+, R.potentialV K n * ‖(u m : l2Seq) n‖ ^ 2) + ξ * ‖(u m : l2Seq)‖ ^ 2 := by
        have hfun : (fun n : ℕ+ ↦ (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2) =
            fun n ↦ R.potentialV K n * ‖(u m : l2Seq) n‖ ^ 2 + ξ * ‖(u m : l2Seq) n‖ ^ 2 := by
          funext n; ring
        rw [hfun, hsumV.tsum_add (hsum_norm.mul_left ξ), tsum_mul_left, htsum_norm]
      have hgrad_nn : 0 ≤ ∑' n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
          ‖(u m : l2Seq) (n + 1) - (u m : l2Seq) n‖ ^ 2 :=
        tsum_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      linarith
    have hL_lim : Tendsto (fun m : ℕ ↦ ∑ n ∈ S, (R.potentialV K n + ξ) * ‖(u m : l2Seq) n‖ ^ 2)
        atTop (𝓝 (∑ n ∈ S, (R.potentialV K n + ξ) * ‖(v : l2Seq) n‖ ^ 2)) := by
      refine tendsto_finset_sum_real S fun n _ ↦ ?_
      have hcoord : Tendsto (fun m : ℕ ↦ (u m : l2Seq) n) atTop (𝓝 ((v : l2Seq) n)) := by
        rw [Metric.tendsto_atTop] at hu_tend ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hu_tend ε hε
        refine ⟨N, fun m hm ↦ lt_of_le_of_lt ?_ (hN m hm)⟩
        rw [dist_eq_norm, dist_eq_norm]
        exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ((u m : l2Seq) - (v : l2Seq)) n
      exact ((hcoord.norm).pow 2).const_mul _
    have hR_lim : Tendsto
        (fun m : ℕ ↦ (-⟪(u m : l2Seq), R.calLKCore K (u m)⟫_ℂ).re + ξ * ‖(u m : l2Seq)‖ ^ 2)
        atTop (𝓝 ((-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re + ξ * ‖(v : l2Seq)‖ ^ 2)) :=
      (Complex.continuous_re.continuousAt.tendsto.comp
        ((hu_tend.inner hLu_tend).neg)).add (((hu_tend.norm).pow 2).const_mul ξ)
    exact le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall hseq_le)
  have hsum : Summable (fun n : ℕ+ ↦ (R.potentialV K n + ξ) * ‖(v : l2Seq) n‖ ^ 2) :=
    summable_of_sum_le (fun n ↦ mul_nonneg (by linarith [hV n]) (sq_nonneg _)) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end DirichletFormAndSobolev

end BirthDeathRates

/-- Concrete instantiation of `BirthDeathRates.diri_literal_counterexample` on the logistic model
$b(x) = \lambda x$, $d(x) = x(\mu + x)$ ($\lambda > \mu > 0$). -/
theorem logisticRates_diri_literal_counterexample {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam)
    (K : ℕ+) :
    ∃ φ : ((logisticRates hμ hlam).calLK K).domain,
      ‖(φ : l2Seq)‖ = 1 ∧
      (∀ n : ℕ+, ((φ : l2Seq) n).im = 0) ∧
      (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖(φ : l2Seq) n‖ ≤ C * r ^ (n : ℕ)) ∧
      (-⟪(φ : l2Seq), (logisticRates hμ hlam).calLK K φ⟫_ℂ).re ≠
        (∑' n : ℕ+, Real.sqrt ((logisticRates hμ hlam).lambdaRate K n *
              (logisticRates hμ hlam).muRate K (n + 1)) *
            ‖(φ : l2Seq) (n + 1) - (φ : l2Seq) n‖ ^ 2) +
          (∑' n : ℕ+, (logisticRates hμ hlam).potentialV K n * ‖(φ : l2Seq) n‖ ^ 2) -
          (1 / 2 : ℝ) * Real.sqrt ((logisticRates hμ hlam).lambdaRate K 1 *
            (logisticRates hμ hlam).muRate K 2) * ‖(φ : l2Seq) 1‖ ^ 2 :=
  (logisticRates hμ hlam).diri_literal_counterexample K

end Papers.arxiv_2204_10748

end
