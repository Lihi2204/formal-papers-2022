module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Wu, "A sharp leading order
   asymptotic of the diameter of a long range percolation graph", arXiv:2211.16500,
   https://arxiv.org/abs/2211.16500. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary Exponential, Concentration, Harmonic, and Asymptotic Bounds

This module establishes the elementary analytic inequalities, two-sided relative-error Chernoff
concentration bounds for independent `[0, 1]`-valued random sums, discrete harmonic sum estimates,
and iterated-logarithm / stretched-exponential asymptotic bounds used in the sharp diameter
analysis of critical long-range percolation (`s = d`) on `{0, ..., N}^d`.

## Main declarations

- `Papers.arxiv_2211_16500.elementary_exp_bounds`: for all `ρ ≥ 0`,
  `ρ * (1 - ρ) ≤ 1 - exp (-ρ) ≤ ρ`.
- `Papers.arxiv_2211_16500.mul_one_sub_le_one_sub_exp_neg`: thresholded lower bound
  `ρ * (1 - ω) ≤ 1 - exp (-ρ)` whenever `0 ≤ ρ ≤ ω`.
- `Papers.arxiv_2211_16500.two_sided_chernoff_bernoulli_sum`,
  `Papers.arxiv_2211_16500.two_sided_chernoff_bernoulli_sum_div`: two-sided multiplicative
  Chernoff lower bounds `1 - 2 * exp (-(δ ^ 2 / 3) * m)` on `{ω | (1 - δ) * m ≤ S ω ≤ (1 + δ) * m}`
  and `{ω | 1 - δ ≤ S ω / m ≤ 1 + δ}` for mutually independent `[0, 1]`-valued sums with
  `δ ∈ (0, 1)`.
- `Papers.arxiv_2211_16500.sum_inv_Icc_le_one_add_log`,
  `Papers.arxiv_2211_16500.log_div_le_sum_inv_succ_Icc`: upper and lower logarithmic bounds on
  partial harmonic sums over `Finset.Icc`.
- `Papers.arxiv_2211_16500.tendsto_log_log_div_log_zero`,
  `Papers.arxiv_2211_16500.tendsto_sq_log_log_div_log_zero`,
  `Papers.arxiv_2211_16500.tendsto_log_div_log_log_atTop`,
  `Papers.arxiv_2211_16500.eventually_pow_le_exp_rpow`,
  `Papers.arxiv_2211_16500.eventually_exp_neg_mul_rpow_le_rpow`: `atTop` limits and eventual
  dominance relations for `log N`, `log (log N)`, polynomial powers, and stretched exponentials.

## Source correspondence

- `LRP_arxiv_preprint.tex`:
  - Lemma : `Papers.arxiv_2211_16500.elementary_exp_bounds`,
    `Papers.arxiv_2211_16500.mul_one_sub_le_one_sub_exp_neg`.
  - Lemma  (unconditional independent `[0, 1]` sum core):
    `Papers.arxiv_2211_16500.two_sided_chernoff_bernoulli_sum`,
    `Papers.arxiv_2211_16500.two_sided_chernoff_bernoulli_sum_div`.
  - Harmonic shell summation estimates for Lemma :
    `Papers.arxiv_2211_16500.sum_inv_Icc_le_one_add_log`,
    `Papers.arxiv_2211_16500.log_div_le_sum_inv_succ_Icc`.
  - Asymptotic estimates in Sections 2–4:
    `Papers.arxiv_2211_16500.tendsto_log_log_div_log_zero`,
    `Papers.arxiv_2211_16500.tendsto_sq_log_log_div_log_zero`,
    `Papers.arxiv_2211_16500.tendsto_log_div_log_log_atTop`,
    `Papers.arxiv_2211_16500.eventually_pow_le_exp_rpow`,
    `Papers.arxiv_2211_16500.eventually_exp_neg_mul_rpow_le_rpow`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2211_16500

/-! ### Elementary exponential bounds -/

/-- For every nonnegative real number `ρ`, `1 - exp (-ρ)` lies between `ρ * (1 - ρ)` and `ρ`. -/
theorem elementary_exp_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ * (1 - ρ) ≤ 1 - Real.exp (-ρ) ∧ 1 - Real.exp (-ρ) ≤ ρ := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 1 + ρ := by linarith
    have hexp_ge : 1 + ρ ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
    have hmul : Real.exp (-ρ) * (1 + ρ) ≤ 1 := by
      calc
        Real.exp (-ρ) * (1 + ρ) ≤ Real.exp (-ρ) * Real.exp ρ := by
          gcongr
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hcube : 0 ≤ ρ ^ 3 := pow_nonneg hρ 3
    have hprod : Real.exp (-ρ) * (1 + ρ) ≤ (1 - ρ + ρ ^ 2) * (1 + ρ) := by
      calc
        Real.exp (-ρ) * (1 + ρ) ≤ 1 := hmul
        _ ≤ 1 + ρ ^ 3 := by linarith
        _ = (1 - ρ + ρ ^ 2) * (1 + ρ) := by ring
    have hle : Real.exp (-ρ) ≤ 1 - ρ + ρ ^ 2 := le_of_mul_le_mul_right hprod hpos
    linarith
  · linarith [Real.add_one_le_exp (-ρ)]

/-- If `0 ≤ ρ ≤ ω`, then `ρ * (1 - ω) ≤ 1 - exp (-ρ)`. -/
theorem mul_one_sub_le_one_sub_exp_neg {ρ ω : ℝ} (hρ : 0 ≤ ρ) (hρω : ρ ≤ ω) :
    ρ * (1 - ω) ≤ 1 - Real.exp (-ρ) := by
  have hsub : 1 - ω ≤ 1 - ρ := sub_le_sub_left hρω 1
  exact (mul_le_mul_of_nonneg_left hsub hρ).trans (elementary_exp_bounds hρ).1

/-! ### Two-sided multiplicative Chernoff bounds for independent `[0, 1]` sums -/

/-- **Two-sided multiplicative Chernoff bound for independent `[0, 1]` sums**: if `(X i)` is a
mutually independent family on a probability space `(Ω, μ)` with `X i` a.e. measurable and valued
in `[0, 1]` a.e. for each `i ∈ s`, then for every `δ ∈ (0, 1)`, the sum `∑ i ∈ s, X i ω` lies in
`[(1 - δ) * m, (1 + δ) * m]` (where `m = ∑ i ∈ s, μ[X i]`) with probability at least
`1 - 2 * exp (-(δ ^ 2 / 3) * m)`. -/
theorem two_sided_chernoff_bernoulli_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - 2 * Real.exp (-(δ ^ 2 / 3) * (∑ i ∈ s, μ[X i])) ≤
      μ.real {ω | (1 - δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω ∧
        ∑ i ∈ s, X i ω ≤ (1 + δ) * (∑ i ∈ s, μ[X i])} := by
  set m : ℝ := ∑ i ∈ s, μ[X i]
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  set E : Set Ω := {ω | (1 - δ) * m ≤ S ω ∧ S ω ≤ (1 + δ) * m}
  set A : Set Ω := {ω | S ω ≤ (1 - δ) * m}
  set B : Set Ω := {ω | (1 + δ) * m ≤ S ω}
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hS_aem : AEMeasurable S μ := Finset.aemeasurable_fun_sum s hX
  have hE_null : NullMeasurableSet E μ :=
    hS_aem.nullMeasurable (measurableSet_Icc (a := (1 - δ) * m) (b := (1 + δ) * m))
  have hcompl_eq : μ.real E + μ.real Eᶜ = 1 := by
    have hadd : μ E + μ Eᶜ = 1 := by
      rw [measure_add_measure_compl₀ hE_null, measure_univ]
    have htoReal := congrArg ENNReal.toReal hadd
    rwa [ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ), ENNReal.toReal_one]
      at htoReal
  have hsub : Eᶜ ⊆ A ∪ B := by
    intro ω hω
    simp only [E, A, B, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_le]
      at hω ⊢
    exact hω.imp le_of_lt le_of_lt
  have hEc_le : μ.real Eᶜ ≤ μ.real A + μ.real B :=
    (measureReal_mono hsub).trans (measureReal_union_le A B)
  have hA_le : μ.real A ≤ Real.exp (-(δ ^ 2 / 3) * m) := by
    refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ0.le).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ m * δ ^ 2 := by positivity
    linarith
  have hB_le : μ.real B ≤ Real.exp (-(δ ^ 2 / 3) * m) := by
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hδ0.le hδ1.le).trans ?_
    exact le_of_eq (by congr 1; ring)
  linarith

/-- **Relative-error ratio form of the two-sided multiplicative Chernoff bound**: under the same
hypotheses as `two_sided_chernoff_bernoulli_sum`, for every `δ ∈ (0, 1)`,
`(∑ i ∈ s, X i ω) / (∑ i ∈ s, μ[X i]) ∈ [1 - δ, 1 + δ]` holds with probability at least
`1 - 2 * exp (-(δ ^ 2 / 3) * (∑ i ∈ s, μ[X i]))`. -/
theorem two_sided_chernoff_bernoulli_sum_div {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - 2 * Real.exp (-(δ ^ 2 / 3) * (∑ i ∈ s, μ[X i])) ≤
      μ.real {ω | 1 - δ ≤ (∑ i ∈ s, X i ω) / (∑ i ∈ s, μ[X i]) ∧
        (∑ i ∈ s, X i ω) / (∑ i ∈ s, μ[X i]) ≤ 1 + δ} := by
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · have hnonneg : 0 ≤ μ.real {ω | 1 - δ ≤ (∑ i ∈ s, X i ω) / m ∧
        (∑ i ∈ s, X i ω) / m ≤ 1 + δ} := measureReal_nonneg
    have hexp : Real.exp (-(δ ^ 2 / 3) * m) = 1 := by rw [← hm0, mul_zero, Real.exp_zero]
    linarith
  · have hset :
        {ω | 1 - δ ≤ (∑ i ∈ s, X i ω) / m ∧ (∑ i ∈ s, X i ω) / m ≤ 1 + δ} =
        {ω | (1 - δ) * m ≤ ∑ i ∈ s, X i ω ∧ ∑ i ∈ s, X i ω ≤ (1 + δ) * m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, le_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
    rw [hset]
    exact two_sided_chernoff_bernoulli_sum h_indep hX h01 hδ0 hδ1

/-! ### Discrete harmonic sum bounds -/

/-- Upper logarithmic bound on the harmonic sum: for every integer `R ≥ 1`,
`∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ≤ 1 + log R`. -/
theorem sum_inv_Icc_le_one_add_log {R : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ≤ 1 + Real.log R := by
  induction R, hR using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / (k + 1 : ℕ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
      push_cast
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- Lower logarithmic bound on shifted harmonic tails: for integers `1 ≤ R ≤ N`,
`log ((N + 1) / (R + 1)) ≤ ∑ r ∈ Finset.Icc R (N - 1), 1 / (r + 1)`. -/
theorem log_div_le_sum_inv_succ_Icc {R N : ℕ} (hR : 1 ≤ R) (hRN : R ≤ N) :
    Real.log ((N + 1 : ℝ) / (R + 1 : ℝ)) ≤
      ∑ r ∈ Finset.Icc R (N - 1), (1 : ℝ) / (r + 1) := by
  induction N, hRN using Nat.le_induction with
  | base =>
    have hR1_pos : (0 : ℝ) < (R + 1 : ℝ) := by positivity
    have hemp : Finset.Icc R (R - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, div_self hR1_pos.ne', Real.log_one]
  | succ k hk ih =>
    have hk_ge1 : 1 ≤ k := le_trans hR hk
    have htop : Finset.Icc R (k + 1 - 1) = Finset.Icc R ((k - 1) + 1) := by
      congr 1
      omega
    rw [htop, Finset.sum_Icc_succ_top (by omega : R ≤ (k - 1) + 1)]
    have hcast_k : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk_ge1
    rw [hcast_k]
    have hR1_pos : (0 : ℝ) < (R + 1 : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℝ) := by positivity
    have hmul_div :
        (((k + 1 : ℕ) + 1 : ℝ) / (R + 1 : ℝ)) =
          ((k + 1 : ℝ) / (R + 1 : ℝ)) * ((((k + 1 : ℕ) + 1 : ℝ)) / (k + 1 : ℝ)) := by
      field_simp [hR1_pos.ne', hk1_pos.ne']
    have hlog_add :
        Real.log (((k + 1 : ℕ) + 1 : ℝ) / (R + 1 : ℝ)) =
          Real.log ((k + 1 : ℝ) / (R + 1 : ℝ)) +
            Real.log ((((k + 1 : ℕ) + 1 : ℝ)) / (k + 1 : ℝ)) := by
      rw [hmul_div, Real.log_mul (div_pos hk1_pos hR1_pos).ne' (div_pos hk2_pos hk1_pos).ne']
    have hstep :
        Real.log ((((k + 1 : ℕ) + 1 : ℝ)) / (k + 1 : ℝ)) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      refine (Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)).trans ?_
      refine le_of_eq ?_
      push_cast
      field_simp [hk1_pos.ne']
      ring
    linarith

/-! ### Iterated-logarithm and stretched-exponential asymptotics -/

private lemma tendsto_pow_log_log_div_log_zero (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ n / Real.log N) atTop (nhds 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ Real.log x ^ n / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  exact hbase.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- As `N → ∞` in `ℕ`, `log (log N) / log N → 0`. -/
theorem tendsto_log_log_div_log_zero :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log N) / Real.log N) atTop (nhds 0) := by
  simpa using tendsto_pow_log_log_div_log_zero 1

/-- As `N → ∞` in `ℕ`, `(log (log N)) ^ 2 / log N → 0`. -/
theorem tendsto_sq_log_log_div_log_zero :
    Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ 2 / Real.log N) atTop (nhds 0) :=
  tendsto_pow_log_log_div_log_zero 2

/-- As `N → ∞` in `ℕ`, `log N / log (log N) → +∞`. -/
theorem tendsto_log_div_log_log_atTop :
    Tendsto (fun N : ℕ ↦ Real.log N / Real.log (Real.log N)) atTop atTop := by
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hpos : ∀ᶠ N : ℕ in atTop,
      0 < Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
    filter_upwards [hlog_atTop.eventually_gt_atTop 0, hloglog_atTop.eventually_gt_atTop 0]
      with N h1 h2
    exact div_pos h2 h1
  have hnhdsGT :
      Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_log_div_log_zero, hpos⟩
  exact (tendsto_inv_nhdsGT_zero.comp hnhdsGT).congr fun N ↦
    inv_div (Real.log (Real.log (N : ℝ))) (Real.log (N : ℝ))

/-- Every stretched exponential `exp (a * N ^ c)` with `a > 0` and `c > 0` eventually dominates
every real power `N ^ b` as `N → ∞` in `ℕ`. -/
theorem eventually_pow_le_exp_rpow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ b ≤ Real.exp (a * (N : ℝ) ^ c) := by
  have hu : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  have hlim :
      Tendsto (fun N : ℕ ↦ Real.exp (a * (N : ℝ) ^ c) / ((N : ℝ) ^ c) ^ (b / c)) atTop atTop :=
    (tendsto_exp_mul_div_rpow_atTop (b / c) a ha).comp hu
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_ge_atTop 1] with N hN hge
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrpow_eq : ((N : ℝ) ^ c) ^ (b / c) = (N : ℝ) ^ b := by
    rw [← Real.rpow_mul hN_pos.le, mul_div_cancel₀ b hc.ne']
  rw [hrpow_eq] at hge
  exact (one_le_div (Real.rpow_pos_of_pos hN_pos b)).mp hge

/-- Every stretched-exponential decay `exp (-a * N ^ c)` with `a > 0` and `c > 0` is eventually
bounded above by `(N : ℝ) ^ (-b)` as `N → ∞` in `ℕ`. -/
theorem eventually_exp_neg_mul_rpow_le_rpow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b : ℝ) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-a * (N : ℝ) ^ c) ≤ (N : ℝ) ^ (-b) := by
  filter_upwards [eventually_gt_atTop 0, eventually_pow_le_exp_rpow ha hc b] with N hN hle
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show -a * (N : ℝ) ^ c = -(a * (N : ℝ) ^ c) by ring, Real.exp_neg, Real.rpow_neg hN_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos b) hle

end Papers.arxiv_2211_16500
