module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10911.Defs
public import Papers.arxiv_2203_10911.TestFunctionBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2203_10911.CapacityBounds
import Papers.arxiv_2203_10911.StationaryAndRadial
import Papers.arxiv_2203_10911.TailVanishing
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nonexistence Theorems and Critical Initial-Data Decay

This module proves the main nonexistence theorems and critical initial-data decay results for
higher-order nonlocal evolution inequalities from R. Filippucci and M. Ghergu,
*Higher order evolution inequalities with nonlinear convolution terms* (`arXiv:2203.10911`,
`Hyperbolic_inequalities.tex`), together with a self-contained
counterexample and the repaired theorem for the critical initial-data decay proposition.

## Main declarations

- `Papers.«arxiv-2203.10911».exists_dyadic_seq_of_limsup_pos`: extracts from
  `0 < Filter.limsup (fun R ↦ ((f R : ℝ) : EReal)) atTop` a dyadic sequence `R : ℕ → ℝ` with
  `R₀ ≤ R 0`, `∀ j, 2 * R j ≤ R (j + 1)`, and `∀ j, δ ≤ f (R j)` (`δ > 0`) that either diverges to
  `atTop` or is uniformly bounded above.
- `Papers.«arxiv-2203.10911».thmain1_nonexistence`: nonexistence of nontrivial weak solutions to
  `∂_t^k u + (-Δ)^m u ≥ (K * |u|^p) |u|^q` when `2 < p + q`, Condition `(A)` holds for `K`,
  the critical `limsup` condition holds, and either `u_{k-1} ≥ 0` a.e. or `u_{k-1} ∈ L^1(ℝ^N)`
  with `∫ u_{k-1} > 0`.
- `Papers.«arxiv-2203.10911».thmain1`: combined existence (even `k`, `1 ≤ q`) and nonexistence
  (`2 < p + q`) dichotomy for `IsWeakEvolutionSol`.
- `Papers.«arxiv-2203.10911».exists_thmain1_nonexistence_joint_witness`: concrete joint non-vacuity
  witness verifying simultaneous satisfiability of all hypotheses of `thmain1_nonexistence`.
- `Papers.«arxiv-2203.10911».erratum_prop_lo_counterexample`: explicit smooth strictly positive
  counterexample (`N = 1`, `m = 1`, `k = 2`, `p = q = 1 / 2`, `K(r) = (1 + r) ^ (-2)`,
  `u(x, t) = cosh (2 * t)`) refuting the critical initial-data decay proposition when `2 < p + q`
  is omitted.
- `Papers.«arxiv-2203.10911».repaired_prop_lo`: repaired critical initial-data decay nonexistence
  theorem adding `2 < p + q` and `(max (2 * m) k : ℝ) * ((p + q) / (p + q - 2)) ≤ κ` with radial
  cutoff argument `ϱ (‖x‖ / R)`.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

- Dyadic sequence extraction in `\eqref{K_limsup}` (lines 222, 590–593, 635):
  `Papers.«arxiv-2203.10911».exists_dyadic_seq_of_limsup_pos`.
- `\label{thmain1}` part `(ii)`, `\eqref{K_limsup}`, `\eqref{int_u1}`, `\eqref{sign_u1_rho}`,
  `\eqref{hyp_ge0}`, `\eqref{weak}`, `\eqref{estimat3}`, `\eqref{weak_weak}`, `\eqref{ineq2}`,
  `\eqref{eqeq}` (lines 213–230, 461–620):
  `Papers.«arxiv-2203.10911».thmain1_nonexistence`, `Papers.«arxiv-2203.10911».thmain1`,
  `Papers.«arxiv-2203.10911».exists_thmain1_nonexistence_joint_witness`.
- `\label{lo}`, `\eqref{intuu}`, `\eqref{conb}`, `\eqref{wea}` (lines 625–670):
  `Papers.«arxiv-2203.10911».erratum_prop_lo_counterexample`,
  `Papers.«arxiv-2203.10911».repaired_prop_lo`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10911

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Distributions ENNReal Topology

/-! ### 1. Limsup Subsequence Extraction -/

section LimsupExtraction

private lemma isCoboundedUnder_le_ereal (u : ℝ → EReal) :
    IsCoboundedUnder (· ≤ ·) (atTop : Filter ℝ) u :=
  ⟨⊥, by simp⟩

/-- From `0 < Filter.limsup (fun R ↦ ((f R : ℝ) : EReal)) atTop`, extract a dyadically growing
sequence `R : ℕ → ℝ` starting at or above `R₀` along which `f (R j)` is uniformly bounded below
by a positive constant `δ > 0` and either diverges to `+∞` or is bounded above. -/
theorem exists_dyadic_seq_of_limsup_pos {f : ℝ → ℝ} (R₀ : ℝ)
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦ ((f R : ℝ) : EReal)) atTop) :
    ∃ (R : ℕ → ℝ) (δ : ℝ),
      0 < δ ∧ R₀ ≤ R 0 ∧ (∀ j, 2 * R j ≤ R (j + 1)) ∧ (∀ j, δ ≤ f (R j)) ∧
      (Tendsto (fun j ↦ f (R j)) atTop atTop ∨ ∃ M : ℝ, ∀ j, f (R j) ≤ M) := by
  have hex : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ R in atTop, δ ≤ f R := by
    rcases lt_or_ge ((1 : ℝ) : EReal) (Filter.limsup (fun R : ℝ ↦ ((f R : ℝ) : EReal)) atTop) with
      h1 | h1
    · refine ⟨1, zero_lt_one, ?_⟩
      exact (Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_le_ereal _) h1).mono fun R hR ↦
        (EReal.coe_lt_coe_iff.mp hR).le
    · set L := Filter.limsup (fun R : ℝ ↦ ((f R : ℝ) : EReal)) atTop
      have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ by rw [hbot] at hlim; exact not_lt_bot hlim
      have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
        rw [htop] at h1
        exact (EReal.coe_lt_top (1 : ℝ)).not_ge h1
      have hL_real_pos : 0 < L.toReal := EReal.toReal_pos hlim hL_ne_top
      have hL_eq : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal hL_ne_top hL_ne_bot
      have hhalf_lt : ((L.toReal / 2 : ℝ) : EReal) < L := by
        rw [← hL_eq]
        exact EReal.coe_lt_coe_iff.mpr (half_lt_self hL_real_pos)
      refine ⟨L.toReal / 2, half_pos hL_real_pos, ?_⟩
      exact (Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_le_ereal _) hhalf_lt).mono
        fun R hR ↦ (EReal.coe_lt_coe_iff.mp hR).le
  obtain ⟨δ, hδ, hfreq⟩ := hex
  rw [Filter.frequently_atTop] at hfreq
  by_cases hub : ∀ B : ℝ, ∃ᶠ R in atTop, B ≤ f R
  · have hub' : ∀ B a : ℝ, ∃ R ≥ a, B ≤ f R := fun B a ↦ (Filter.frequently_atTop.mp (hub B)) a
    choose nextR hnext_ge hnext_val using fun (n : ℕ) (a : ℝ) ↦ hub' (max δ (n : ℝ)) a
    let R : ℕ → ℝ := Nat.rec (nextR 0 (max R₀ 1)) (fun j rj ↦ nextR (j + 1) (2 * rj))
    refine ⟨R, δ, hδ, (le_max_left R₀ 1).trans (hnext_ge 0 (max R₀ 1)),
      fun j ↦ hnext_ge (j + 1) (2 * R j), ?_, Or.inl ?_⟩
    · intro j
      cases j with
      | zero => exact (le_max_left δ _).trans (hnext_val 0 (max R₀ 1))
      | succ j => exact (le_max_left δ _).trans (hnext_val (j + 1) (2 * R j))
    · rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge b
      refine ⟨max N₀ 1, fun j hj ↦ ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        have hj' : N₀ ≤ j + 1 := (le_max_left N₀ 1).trans hj
        have h1 : (b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := hN₀.trans (Nat.cast_le.mpr hj')
        exact h1.trans ((le_max_right δ _).trans (hnext_val (j + 1) (2 * R j)))
  · push Not at hub
    obtain ⟨B, hB⟩ := hub
    rw [Filter.eventually_atTop] at hB
    obtain ⟨A₀, hA₀⟩ := hB
    choose nextR hnext_ge hnext_δ using fun a : ℝ ↦ hfreq a
    let start : ℝ := max (max R₀ 1) A₀
    let R : ℕ → ℝ := Nat.rec (nextR start) (fun _ rj ↦ nextR (2 * rj))
    have hR_pos : ∀ j, 1 ≤ R j := by
      intro j
      induction j with
      | zero =>
        exact ((le_max_right R₀ 1).trans (le_max_left _ A₀)).trans (hnext_ge start)
      | succ j ih =>
        have hstep : 2 * R j ≤ R (j + 1) := hnext_ge (2 * R j)
        linarith
    have hR_ge_A₀ : ∀ j, A₀ ≤ R j := by
      intro j
      induction j with
      | zero => exact (le_max_right _ A₀).trans (hnext_ge start)
      | succ j ih =>
        have hstep : 2 * R j ≤ R (j + 1) := hnext_ge (2 * R j)
        have h1 := hR_pos j
        linarith
    refine ⟨R, δ, hδ,
      ((le_max_left R₀ 1).trans (le_max_left _ A₀)).trans (hnext_ge start),
      fun j ↦ hnext_ge (2 * R j), ?_, Or.inr ⟨B, fun j ↦ (hA₀ (R j) (hR_ge_A₀ j)).le⟩⟩
    intro j
    cases j with
    | zero => exact hnext_δ start
    | succ j => exact hnext_δ (2 * R j)

/-- Rescaled variant of `exists_dyadic_seq_of_limsup_pos` for `R ↦ K (4 * R) * R ^ σ`
extracted from `0 < limsup_{S → ∞} K(S) S^σ`. -/
private lemma exists_dyadic_seq_potential_rpow {K : ℝ → ℝ} (σ R₀ : ℝ)
    (hlim : 0 < Filter.limsup (fun S : ℝ ↦ ((K S * S ^ σ : ℝ) : EReal)) atTop) :
    ∃ (R : ℕ → ℝ) (δ : ℝ),
      0 < δ ∧ max R₀ 1 ≤ R 0 ∧ (∀ j, 2 * R j ≤ R (j + 1)) ∧
      (∀ j, δ ≤ K (4 * R j) * (R j) ^ σ) ∧
      (Tendsto (fun j ↦ K (4 * R j) * (R j) ^ σ) atTop atTop ∨
        ∃ M : ℝ, ∀ j, K (4 * R j) * (R j) ^ σ ≤ M) := by
  obtain ⟨S, δ₀, hδ₀, hS0, hS_step, hS_δ, hS_cases⟩ :=
    exists_dyadic_seq_of_limsup_pos (4 * max R₀ 1) hlim
  let R : ℕ → ℝ := fun j ↦ S j / 4
  have hR0 : max R₀ 1 ≤ R 0 := by dsimp [R]; linarith
  have hR_step : ∀ j, 2 * R j ≤ R (j + 1) := fun j ↦ by dsimp [R]; linarith [hS_step j]
  have hS_pos : ∀ j, 0 < S j := by
    intro j
    induction j with
    | zero => linarith [le_max_right R₀ 1]
    | succ j ih => linarith [hS_step j]
  have hident : ∀ j, K (4 * R j) * (R j) ^ σ = (4 : ℝ) ^ (-σ) * (K (S j) * (S j) ^ σ) := by
    intro j
    have h4R : 4 * R j = S j := by dsimp [R]; ring
    have hR_eq : R j = (4 : ℝ)⁻¹ * S j := by dsimp [R]; ring
    rw [h4R, hR_eq, Real.mul_rpow (by norm_num) (hS_pos j).le,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring
  have hc_pos : 0 < (4 : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) (-σ)
  refine ⟨R, (4 : ℝ) ^ (-σ) * δ₀, mul_pos hc_pos hδ₀, hR0, hR_step, ?_, ?_⟩
  · intro j
    rw [hident j]
    exact mul_le_mul_of_nonneg_left (hS_δ j) hc_pos.le
  · simp_rw [hident]
    rcases hS_cases with htend | ⟨M, hM⟩
    · exact Or.inl (htend.const_mul_atTop hc_pos)
    · exact Or.inr ⟨(4 : ℝ) ^ (-σ) * M, fun j ↦ mul_le_mul_of_nonneg_left (hM j) hc_pos.le⟩

private lemma tendsto_atTop_of_dyadic {R : ℕ → ℝ} (hR0 : 0 < R 0)
    (hR_step : ∀ j, 2 * R j ≤ R (j + 1)) : Tendsto R atTop atTop := by
  have hbound : ∀ j : ℕ, (2 : ℝ) ^ j * R 0 ≤ R j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp : (2 : ℝ) ^ (j + 1) * R 0 = 2 * ((2 : ℝ) ^ j * R 0) := by ring
      linarith [ih, hR_step j, hp]
  exact tendsto_atTop_mono hbound
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR0)

private lemma pos_and_ge_of_dyadic {R : ℕ → ℝ} {R₀ : ℝ} (hR0 : max R₀ 1 ≤ R 0)
    (hR_step : ∀ j, 2 * R j ≤ R (j + 1)) (j : ℕ) :
    0 < R j ∧ R₀ ≤ R j := by
  have h1 : max R₀ 1 ≤ R j := by
    induction j with
    | zero => exact hR0
    | succ j ih =>
      have hpos : 1 ≤ R j := (le_max_right R₀ 1).trans ih
      have hstep := hR_step j
      linarith
  exact ⟨lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans h1),
    (le_max_left R₀ 1).trans h1⟩

private lemma tendsto_rpow_zero_of_tendsto_zero {u : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun j ↦ (u j) ^ p) atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hcomp : Tendsto (fun j ↦ (u j) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
    hcont.tendsto.comp hu
  rwa [Real.zero_rpow hp.ne'] at hcomp

end LimsupExtraction

/-! ### 2. Capacity Estimates for Weak Solutions -/

section WeakSolCapacity

private lemma continuous_radial_cutoff_pow {N : ℕ} {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ) (R : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (ϱ (‖x‖ / R)) ^ κ) :=
  ((((isStandardRadialCutoff_iff ϱ).mp hϱ).1.continuous.comp
    (continuous_norm.div_const R)).pow κ)

private lemma scaledSpaceTimeTest_at_zero_eq {N κ : ℕ} (hκ : 1 ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin N)) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, 0) = (ϱ (‖x‖ / R)) ^ κ := by
  have h0 : (0 : ℝ) / R ^ γ ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  rw [scaledSpaceTimeTest_apply, ((isStandardRadialCutoff_iff ϱ).mp hϱ).2.2.2.1 _ h0,
    one_pow, mul_one]

/-- Dominated convergence limit for radial cutoff averages: for `f ∈ L^1(ℝ^N)`,
`∫ x, f x * ϱ(‖x‖ / R)^κ → ∫ x, f x` as `R → ∞`. -/
private lemma tendsto_integral_mul_radial_cutoff_pow {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Integrable f volume) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) :
    Tendsto (fun R : ℝ ↦ ∫ x, f x * (ϱ (‖x‖ / R)) ^ κ) atTop (𝓝 (∫ x, f x)) := by
  have hϱ_prop := (isStandardRadialCutoff_iff ϱ).mp hϱ
  have h_meas : ∀ᶠ R : ℝ in atTop,
      AEStronglyMeasurable (fun x ↦ f x * (ϱ (‖x‖ / R)) ^ κ) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    exact hf.aestronglyMeasurable.mul (continuous_radial_cutoff_pow hϱ κ R).aestronglyMeasurable
  have h_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂volume, ‖f x * (ϱ (‖x‖ / R)) ^ κ‖ ≤ ‖f x‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    refine Eventually.of_forall fun x ↦ ?_
    have h01 := hϱ_prop.2.2.1 (‖x‖ / R)
    have hpow_nn : 0 ≤ (ϱ (‖x‖ / R)) ^ κ := pow_nonneg h01.1 κ
    have hpow_le : (ϱ (‖x‖ / R)) ^ κ ≤ 1 := pow_le_one₀ h01.1 h01.2
    rw [norm_mul, Real.norm_of_nonneg hpow_nn]
    exact mul_le_of_le_one_right (norm_nonneg _) hpow_le
  have h_lim : ∀ᵐ x ∂volume,
      Tendsto (fun R : ℝ ↦ f x * (ϱ (‖x‖ / R)) ^ κ) atTop (𝓝 (f x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hev : ∀ᶠ R : ℝ in atTop, f x * (ϱ (‖x‖ / R)) ^ κ = f x := by
      filter_upwards [eventually_gt_atTop (max ‖x‖ 1)] with R hR
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR.le)
      have hxR : ‖x‖ < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hmem : ‖x‖ / R ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_nonneg (norm_nonneg x) hR_pos.le], (div_lt_one hR_pos).mpr hxR⟩
      rw [hϱ_prop.2.2.2.1 _ hmem, one_pow, mul_one]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    h_meas h_bound hf.norm h_lim

/-- Eventual nonnegativity of the initial-data integral under nonnegative or positive-mean `L^1`
initial datum. -/
private lemma eventually_init_integral_nonneg {N k : ℕ} (hk : 1 ≤ k)
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ)
    (hinit : (0 ≤ᵐ[volume] uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ∨
      (Integrable (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) volume ∧
        0 < ∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)) :
    ∃ R₁ ≥ (1 : ℝ), ∀ R ≥ R₁,
      0 ≤ ∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * (ϱ (‖x‖ / R)) ^ κ := by
  set f := uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hϱ_prop := (isStandardRadialCutoff_iff ϱ).mp hϱ
  rcases hinit with hae | ⟨hf_int, hf_pos⟩
  · refine ⟨1, le_rfl, fun R _ ↦ integral_nonneg_of_ae ?_⟩
    filter_upwards [hae] with x hx
    exact mul_nonneg hx (pow_nonneg (hϱ_prop.2.2.1 _).1 κ)
  · have htend := tendsto_integral_mul_radial_cutoff_pow hf_int hϱ κ
    have hev : ∀ᶠ R : ℝ in atTop, 0 < ∫ x, f x * (ϱ (‖x‖ / R)) ^ κ :=
      htend.eventually (Ioi_mem_nhds hf_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨A, hA⟩ := hev
    exact ⟨max A 1, le_max_right A 1, fun R hR ↦ (hA R ((le_max_left A 1).trans hR)).le⟩

/-- Smoothness in `(x, t)` of the spatial `d`-fold iterated Laplacian of a `C^∞` function on
`ℝ^N × ℝ`. -/
private lemma contDiff_iteratedLaplacian_fst_local {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (d : ℕ) :
    ContDiff ℝ ∞ (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedLaplacian d (fun y ↦ f (y, pt.2)) pt.1) := by
  induction d with
  | zero => simpa [iteratedLaplacian_zero] using hf
  | succ d ih =>
    let H : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
      fun q ↦ iteratedLaplacian d (fun z ↦ f (z, q.2)) q.1
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
    have hsum_eq : (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        iteratedLaplacian (d + 1) (fun y ↦ f (y, pt.2)) pt.1) =
        fun pt ↦ ∑ i, fderiv ℝ (fun p ↦ fderiv ℝ H p (b i, 0)) pt (b i, 0) := by
      ext ⟨x, t⟩
      rw [iteratedLaplacian_succ]
      change Δ (fun y ↦ H (y, t)) x = _
      have hHt : ContDiff ℝ ∞ (fun y ↦ H (y, t)) := ih.comp (contDiff_id.prodMk contDiff_const)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hHt.fderiv_right (by simp)).differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∀ y, fderiv ℝ (fun z ↦ H (z, t)) y (b i) = fderiv ℝ H (y, t) (b i, 0) :=
        fun y ↦ by
          have hmk_y : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ (z, t))
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) y :=
            (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) t y)
          have hc := ((ih.differentiable (by simp) (y, t)).hasFDerivAt).comp y hmk_y
          simpa [Function.comp_def] using congrFun (congrArg DFunLike.coe hc.fderiv) (b i)
      simp_rw [h1]
      let h₁ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun p ↦ fderiv ℝ H p (b i, 0)
      have hh₁ : ContDiff ℝ ∞ h₁ := (ih.fderiv_right (by simp)).clm_apply contDiff_const
      have hmk_x : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ (z, t))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
      have hh₁c := ((hh₁.differentiable (by simp) (x, t)).hasFDerivAt).comp x hmk_x
      simpa [h₁, Function.comp_def] using congrFun (congrArg DFunLike.coe hh₁c.fderiv) (b i)
    rw [hsum_eq]
    exact ContDiff.sum fun i _ ↦
      (((ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const

/-- Pointwise triangle bound on the weak formulation against `scaledSpaceTimeTest`: bounds
`(∫ u_{k-1} ϱ(‖x‖/R)^κ) + ∫ (K * |u|^p) |u|^q φ_R` by `∫ |u| (|∂_t^k φ_R| + |Δ^m φ_R|)`. -/
private lemma weakSol_nonlin_lhs_le_abs_rhs {N m k κ : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m k p q K uInit u)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) (hκ : 1 ≤ κ) {R γ : ℝ} (hR : 0 < R)
    (hrhs_int : IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
      (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, s)) pt.2| +
       |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, pt.2)) pt.1|))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume)) :
    (∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x * (ϱ (‖x‖ / R)) ^ κ) +
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        radialConv K p u pt.1 pt.2 * |u pt| ^ q * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt ≤
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, s)) pt.2| +
         |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, pt.2)) pt.1|) := by
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hsol.locallyIntegrableOn.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  have hweak0 := hsol.integral_ineq_of_iteratedDeriv_zero φ
    (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR)
    (fun x j hj1 _ ↦ iteratedDeriv_scaledSpaceTimeTest_zero hj1 ϱ hϱ κ hκ R γ hR x)
  have hinit_eq : (∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x * φ (x, 0)) =
      ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x * (ϱ (‖x‖ / R)) ^ κ := by
    dsimp only [φ]
    simp_rw [scaledSpaceTimeTest_at_zero_eq hκ hϱ hR]
  rw [hinit_eq] at hweak0
  let g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦
    u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
      (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)
  let G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦
    |u pt| * (|iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2| +
      |iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1|)
  have habs_sum : ∀ pt : EuclideanSpace ℝ (Fin N) × ℝ,
      |(-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
        (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1| ≤
      |iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2| +
        |iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1| := fun pt ↦ by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul]
  have hpt_le : ∀ pt, g pt ≤ G pt := fun pt ↦
    (le_abs_self (g pt)).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (habs_sum pt) (abs_nonneg _)))
  have hpt_norm : ∀ pt, ‖g pt‖ ≤ G pt := fun pt ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (habs_sum pt) (abs_nonneg _)
  have hdt_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (ϱ s) ^ κ) :=
    ((isStandardRadialCutoff_iff ϱ).mp hϱ).1.pow κ
  have hdt_cont : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2) := by
    have h1 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (‖pt.1‖ / R)) ^ κ) :=
      (continuous_radial_cutoff_pow hϱ κ R).comp continuous_fst
    have h2 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (R ^ (-γ)) ^ k * iteratedDeriv k (fun s : ℝ ↦ (ϱ s) ^ κ) (R ^ (-γ) * pt.2)) :=
      continuous_const.mul
        ((hdt_cd.continuous_iteratedDeriv k (by simp)).comp (continuous_const.mul continuous_snd))
    refine (h1.mul h2).congr fun pt ↦ ?_
    rw [show (fun s ↦ φ (pt.1, s)) =
      fun s ↦ (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (R ^ (-γ) * s)) ^ κ from funext fun s ↦ by
        change scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, s) = _
        rw [scaledSpaceTimeTest_apply, Real.rpow_neg hR.le, inv_mul_eq_div],
      iteratedDeriv_const_mul_field, Pi.mul_apply]
    exact congrArg _ (congrFun (iteratedDeriv_comp_const_mul (n := k) (hdt_cd.of_le (by simp))
      (R ^ (-γ))) pt.2).symm
  have hg_aesm : AEStronglyMeasurable g
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    hu_meas.mul (((continuous_const.mul hdt_cont).add
      (continuous_const.mul
        (contDiff_iteratedLaplacian_fst_local φ.contDiff m).continuous)).aestronglyMeasurable)
  have hg_int : IntegrableOn g (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) :=
    hrhs_int.mono' hg_aesm (Eventually.of_forall hpt_norm)
  have hint_le : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), g pt ≤
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), G pt := by
    rw [Measure.volume_eq_prod]
    exact integral_mono hg_int hrhs_int hpt_le
  linarith [hweak0, hint_le]

/-- Pointwise triangle bound combining the weak formulation with the quadratic convolution lower
bound. -/
private lemma weakSol_localizedMass_lhs_le_abs_rhs {N m k κ : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m k p q K uInit u) (hK : IsRadialDecreasingPotential N K)
    {R₀ : ℝ} (hR₀1 : 1 < R₀) (hR₀ : ∀ R > R₀, sInf (K '' Set.Ioo 0 R) = K R)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) (hκ : 1 ≤ κ) {R γ : ℝ} (hRR₀ : R₀ ≤ R)
    (hrhs_int : IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
      (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (pt.1, s)) pt.2| +
       |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (y, pt.2))
          pt.1|)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume)) :
    (∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x * (ϱ (‖x‖ / R)) ^ κ) +
      K (4 * R) * ∫ t in Set.Ioo 0 (2 * R ^ γ),
        (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith)) (p + q) t) ^ 2 ≤
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (pt.1, s))
            pt.2| +
         |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (y, pt.2))
            pt.1|) := by
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hsol.locallyIntegrableOn.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  obtain ⟨_, _, hlk⟩ := lemma_lk_general hsol.one_le_dim hsol.pos_p hsol.pos_q hK hR₀1 hR₀
    (γ := γ) hRR₀ hκ hϱ hu_meas hsol.locallyIntegrableOn_nonlin hsol.ae_integrable_radialConv
  have hnonlin := weakSol_nonlin_lhs_le_abs_rhs hsol hϱ hκ (by linarith) hrhs_int
  linarith

/-- Global-in-`R` localized mass and slice integrability for any `IsWeakEvolutionSol` when `R > 0`.
-/
private lemma weakSol_localizedMass_integrable_all_pos {N m k κ : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m k p q K uInit u) (hK : IsRadialDecreasingPotential N K)
    {R₀ : ℝ} (hR₀1 : 1 < R₀) (hR₀ : ∀ R > R₀, sInf (K '' Set.Ioo 0 R) = K R)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) (hκ : 1 ≤ κ) {γ : ℝ} (hγ : 0 < γ) (R : ℝ)
    (hR : 0 < R) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ ((p + q) / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)) volume) ∧
    IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) (p + q) t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume := by
  let R' : ℝ := max R₀ (2 * R + (2 * R ^ γ) ^ (γ⁻¹) + 1)
  have hR'R₀ : R₀ ≤ R' := le_max_left _ _
  have hR'_gt_2R : 2 * R < R' := by
    have h1 : 0 ≤ (2 * R ^ γ) ^ (γ⁻¹) := Real.rpow_nonneg (by positivity) _
    linarith [le_max_right R₀ (2 * R + (2 * R ^ γ) ^ (γ⁻¹) + 1)]
  have hR'_pos : 0 < R' := by linarith
  have hR'γ_gt : 2 * R ^ γ < R' ^ γ := by
    have hbase : (2 * R ^ γ) ^ (γ⁻¹) < R' := by
      linarith [le_max_right R₀ (2 * R + (2 * R ^ γ) ^ (γ⁻¹) + 1)]
    calc 2 * R ^ γ
        = ((2 * R ^ γ) ^ (γ⁻¹)) ^ γ := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one]
      _ < R' ^ γ := Real.rpow_lt_rpow (by positivity) hbase hγ
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hsol.locallyIntegrableOn.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  obtain ⟨hslice_R', hmass_R', _⟩ :=
    lemma_lk_general hsol.one_le_dim hsol.pos_p hsol.pos_q hK hR₀1 hR₀ (γ := γ) hR'R₀ hκ hϱ
      hu_meas hsol.locallyIntegrableOn_nonlin hsol.ae_integrable_radialConv
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
  let φ' := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R' γ hR'_pos
  have hφ_le_φ' : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t ∈ Set.Ioo (0 : ℝ) (2 * R ^ γ),
      φ (x, t) ≤ φ' (x, t) := by
    intro x t ht
    by_cases hx : 2 * R < ‖x‖
    · dsimp only [φ]
      rw [scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hx t]
      exact scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R' γ hR'_pos (x, t)
    · push Not at hx
      have hx' : ‖x‖ < R' := lt_of_le_of_lt hx hR'_gt_2R
      have ht' : |t| < R' ^ γ := by rw [abs_of_pos ht.1]; exact lt_trans ht.2 hR'γ_gt
      dsimp only [φ']
      rw [scaledSpaceTimeTest_eq_one_of_mem ϱ hϱ κ hκ R' γ hR'_pos hx' ht']
      exact scaledSpaceTimeTest_le_one ϱ hϱ κ hκ R γ hR (x, t)
  have hslice_R : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) volume := by
    have hlk := lemma_lk hsol hK hR₀1 hR₀
    filter_upwards [hlk] with t ⟨ht_loc, _⟩
    have hcb : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)) :=
      measurableSet_closedBall
    have hφ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ φ (x, t)) :=
      φ.continuous.comp (continuous_id.prodMk continuous_const)
    rw [show (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) =
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
          (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) from funext fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
        · rw [indicator_of_mem hx]
        · rw [mem_closedBall_zero_iff, not_le] at hx
          rw [indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hx.not_ge)]
          dsimp only [φ]
          rw [scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hx t, mul_zero],
      integrable_indicator_iff hcb]
    exact ((ht_loc.integrableOn_isCompact (isCompact_closedBall _ _)).bdd_mul
      hφ_cont.aestronglyMeasurable.restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t))]
        exact scaledSpaceTimeTest_le_one ϱ hϱ κ hκ R γ hR (x, t))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  refine ⟨hslice_R, ?_⟩
  have hIoo_sub : Set.Ioo 0 (2 * R ^ γ) ⊆ Set.Ioo 0 (2 * R' ^ γ) := fun t ht ↦
    ⟨ht.1, lt_trans ht.2 (by linarith [Real.rpow_pos_of_pos hR γ])⟩
  have hmass_aesm : AEStronglyMeasurable (fun t ↦ (localizedMass u φ (p + q) t) ^ 2)
      (volume.restrict (Set.Ioo 0 (2 * R ^ γ))) := by
    have hmeas_eq : ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume).restrict
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
        volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hprod : AEStronglyMeasurable
        (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| ^ ((p + q) / 2) * φ pt)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [← hmeas_eq]
      exact ((hu_meas.norm.aemeasurable.pow_const _).aestronglyMeasurable).mul
        φ.continuous.aestronglyMeasurable
    exact (hprod.prod_swap.integral_prod_right'.mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).pow 2
  refine (hmass_R'.mono_set hIoo_sub).mono' hmass_aesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hslice_R,
    ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hslice_R'] with t ht ht_R ht_R'
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀
    (localizedMass_nonneg u (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR) (p + q) t) ?_ 2
  rw [localizedMass_def, localizedMass_def]
  exact integral_mono ht_R ht_R'.1 fun x ↦
    mul_le_mul_of_nonneg_left (hφ_le_φ' x t ht) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Single-scale RHS capacity decomposition: bounds `∫ |u| (|∂_t^k φ_R| + |Δ^m φ_R|)` by
`C_dt * R ^ (-σ) * T₁ + C_lap * R ^ (-σ) * T₂` together with integrability of the combined RHS
integrand. -/
private lemma weakSol_rhs_split_le_tails {N m k κ : ℕ} (hκ1 : 1 ≤ κ) {a R γ σ C_dt C_lap : ℝ}
    (hR : 0 < R) (hneg_σ : (N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a =
      -σ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hdt : IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
        |iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2|)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        |iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2| ≤
        C_dt * R ^ ((N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) *
          (∫ t in Set.Ioo (R ^ γ) (2 * R ^ γ),
            (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) a t) ^ 2) ^ (1 / a))
    (hlap : IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
        |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1|)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1| ≤
        C_lap * R ^ ((N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) *
          (∫ t in Set.Ioo 0 (2 * R ^ γ),
            (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R,
              |u (x, t)| ^ (a / 2) *
                scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) ^ 2) ^ (1 / a)) :
    IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
      (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2| +
       |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1|))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
    ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
      (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2| +
       |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1|) ≤
      C_dt * R ^ (-σ) *
        (∫ t in Set.Ioo (R ^ γ) (2 * R ^ γ),
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) a t) ^ 2) ^ (1 / a) +
      C_lap * R ^ (-σ) *
        (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R,
            |u (x, t)| ^ (a / 2) *
              scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) ^ 2) ^ (1 / a) := by
  obtain ⟨hdt_int, hdt_le⟩ := hdt
  obtain ⟨hlap_int, hlap_le⟩ := hlap
  refine ⟨(hdt_int.add hlap_int).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    (MeasurableSet.univ.prod measurableSet_Ioi), ?_⟩
  have hsplit : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
      (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2| +
       |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1|) =
      (∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        |iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2|) +
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        |iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1| := by
    rw [Measure.volume_eq_prod, ← integral_add hdt_int hlap_int]
    exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun _ _ ↦ by ring
  rw [hneg_σ] at hdt_le hlap_le
  rw [hsplit]
  exact add_le_add hdt_le hlap_le

end WeakSolCapacity

/-! ### 3. Nonexistence of Nontrivial Weak Solutions -/

section Theorem1Nonexistence

/-- Nonexistence of nontrivial weak solutions for `2 < p + q`: if `K` satisfies Condition `(A)`,
`0 < limsup_{R → ∞} K(R) R^{(2N + 2m/k)/(p+q) - N + 2m(1 - 1/k)}`, and either `u_{k-1} ≥ 0` a.e.
or `u_{k-1} ∈ L^1(ℝ^N)` with `∫ u_{k-1} > 0`, then any weak solution `u` of
`∂_t^k u + (-Δ)^m u ≥ (K * |u|^p) |u|^q` vanishes almost everywhere on `ℝ^N × (0, ∞)`. -/
theorem thmain1_nonexistence {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m k p q K uInit u)
    (hK : IsRadialDecreasingPotential N K)
    (hpq : 2 < p + q)
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦
      ((K R * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop)
    (hinit : (0 ≤ᵐ[volume] uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
      (Integrable (uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
        0 < ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hN := hsol.one_le_dim; have hm := hsol.one_le_spaceOrder; have hk := hsol.one_le_timeOrder
  set a : ℝ := p + q
  have ha2 : 2 < a := hpq
  have ha1_pos : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hexp_a : 0 < a / (a - 1) := div_pos ha0 ha1_pos
  set γ : ℝ := (2 * m : ℝ) / k
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  set σ : ℝ := (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / a - (N : ℝ) +
    2 * (m : ℝ) * (1 - 1 / (k : ℝ))
  have hneg_σ : (N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a = -σ := by
    dsimp [σ]; ring
  obtain ⟨R₀, hR₀1, hR₀⟩ := hK.exists_sInf_eq
  obtain ⟨ϱ, hϱ⟩ := exists_isStandardRadialCutoff
  obtain ⟨κ, hκ_bound⟩ := exists_nat_ge ((max (2 * m) k : ℝ) * (a / (a - 2)))
  have hκ1 : 1 ≤ κ := Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
    ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha2)).mpr
    (sub_le_self a zero_le_two))).trans hκ_bound)
  obtain ⟨R₁, _, hinit_nn⟩ := eventually_init_integral_nonneg hk hϱ κ hinit
  have hreg := fun (R : ℝ) (hR : 0 < R) ↦
    weakSol_localizedMass_integrable_all_pos hsol hK hR₀1 hR₀ hϱ hκ1 hγ_pos R hR
  obtain ⟨C_dt, hC_dt, h_dt⟩ := exists_integral_abs_mul_iteratedDeriv_le hN hm hk ha2 rfl
    hκ_bound hϱ hsol.locallyIntegrableOn (fun R hR ↦ (hreg R hR).2) (fun R hR ↦ (hreg R hR).1)
  obtain ⟨C_lap, hC_lap, h_lap⟩ := exists_integral_abs_mul_iteratedLaplacian_le hN hm hk ha2 rfl
    hκ_bound hϱ hsol.locallyIntegrableOn (fun R hR ↦ (hreg R hR).2) (fun R hR ↦ (hreg R hR).1)
  obtain ⟨C_rhs, hC_rhs, h_rhs⟩ := exists_integral_rhs_le_localizedMass hN hm hk ha2 rfl
    hκ_bound hϱ hsol.locallyIntegrableOn (fun R hR ↦ (hreg R hR).2) (fun R hR ↦ (hreg R hR).1)
  obtain ⟨R, δ, hδ, hR0, hR_step, hR_δ, hR_cases⟩ :=
    exists_dyadic_seq_potential_rpow σ (max R₀ R₁) hlim
  have hR_pos : ∀ j, 0 < R j := fun j ↦ (pos_and_ge_of_dyadic hR0 hR_step j).1
  have hR_ge_R₀ : ∀ j, R₀ ≤ R j :=
    fun j ↦ (le_max_left R₀ R₁).trans (pos_and_ge_of_dyadic hR0 hR_step j).2
  have hR_ge_R₁ : ∀ j, R₁ ≤ R j :=
    fun j ↦ (le_max_right R₀ R₁).trans (pos_and_ge_of_dyadic hR0 hR_step j).2
  have hR_tend : Tendsto R atTop atTop := tendsto_atTop_of_dyadic (hR_pos 0) hR_step
  let Jsq : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
    (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j)) a t) ^ 2
  have hJsq_nn : ∀ j, 0 ≤ Jsq j :=
    fun j ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hineq2 : ∀ j, Jsq j ≤ (C_rhs / (K (4 * R j) * (R j) ^ σ)) ^ (a / (a - 1)) := by
    intro j
    have hK4R_pos : 0 < K (4 * R j) := hK.pos (4 * R j) (by linarith [hR_pos j])
    have hprod_pos : 0 < K (4 * R j) * (R j) ^ σ :=
      mul_pos hK4R_pos (Real.rpow_pos_of_pos (hR_pos j) σ)
    rcases eq_or_lt_of_le (hJsq_nn j) with hJ0 | hJ_pos
    · rw [← hJ0]; exact Real.rpow_nonneg (div_nonneg hC_rhs.le hprod_pos.le) _
    · have hlhs := weakSol_localizedMass_lhs_le_abs_rhs hsol hK hR₀1 hR₀ hϱ hκ1 (hR_ge_R₀ j)
        (h_rhs (R j) (hR_pos j)).1
      have hrhs_j := (h_rhs (R j) (hR_pos j)).2; rw [hneg_σ] at hrhs_j
      have hweak_weak : K (4 * R j) * Jsq j ≤ C_rhs * (R j) ^ (-σ) * (Jsq j) ^ (1 / a) := by
        dsimp only [Jsq, γ, a] at hlhs hrhs_j ⊢; linarith [hinit_nn (R j) (hR_ge_R₁ j)]
      have hdiv_J : (Jsq j) ^ ((a - 1) / a) ≤ C_rhs / (K (4 * R j) * (R j) ^ σ) := by
        have hJ_split : Jsq j = (Jsq j) ^ ((a - 1) / a) * (Jsq j) ^ (1 / a) := by
          rw [← Real.rpow_add hJ_pos, show (a - 1) / a + 1 / a = 1 by field_simp; ring,
            Real.rpow_one]
        have hmul_le : (K (4 * R j) * (Jsq j) ^ ((a - 1) / a)) * (Jsq j) ^ (1 / a) ≤
            (C_rhs * ((R j) ^ σ)⁻¹) * (Jsq j) ^ (1 / a) := by
          calc (K (4 * R j) * (Jsq j) ^ ((a - 1) / a)) * (Jsq j) ^ (1 / a)
              = K (4 * R j) * Jsq j := by rw [mul_assoc, ← hJ_split]
            _ ≤ C_rhs * (R j) ^ (-σ) * (Jsq j) ^ (1 / a) := hweak_weak
            _ = (C_rhs * ((R j) ^ σ)⁻¹) * (Jsq j) ^ (1 / a) := by
                rw [Real.rpow_neg (hR_pos j).le σ]
        have h1 := le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hJ_pos (1 / a))
        rw [le_div_iff₀ hprod_pos]
        calc (Jsq j) ^ ((a - 1) / a) * (K (4 * R j) * (R j) ^ σ)
            = (K (4 * R j) * (Jsq j) ^ ((a - 1) / a)) * (R j) ^ σ := by ring
          _ ≤ (C_rhs * ((R j) ^ σ)⁻¹) * (R j) ^ σ :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos (hR_pos j) σ).le
          _ = C_rhs := by
              rw [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (hR_pos j) σ).ne', mul_one]
      calc Jsq j
          = ((Jsq j) ^ ((a - 1) / a)) ^ (a / (a - 1)) := by
            rw [← Real.rpow_mul hJ_pos.le,
              show ((a - 1) / a) * (a / (a - 1)) = 1 by have := ha1_pos.ne'; field_simp,
              Real.rpow_one]
        _ ≤ (C_rhs / (K (4 * R j) * (R j) ^ σ)) ^ (a / (a - 1)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hJ_pos.le _) hdiv_J hexp_a.le
  have hJsq_tend : Tendsto Jsq atTop (𝓝 0) := by
    rcases hR_cases with htend_inf | ⟨_, _⟩
    · have hdiv_zero : Tendsto (fun j ↦ C_rhs / (K (4 * R j) * (R j) ^ σ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := C_rhs)).mul (tendsto_inv_atTop_zero.comp htend_inf)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_rpow_zero_of_tendsto_zero hexp_a hdiv_zero) hJsq_nn hineq2
    · have hJsq_bdd : ∃ B : ℝ, ∀ j, Jsq j ≤ B := ⟨(C_rhs / δ) ^ (a / (a - 1)), fun j ↦
        (hineq2 j).trans (Real.rpow_le_rpow (div_nonneg hC_rhs.le (hδ.le.trans (hR_δ j)))
          (div_le_div_of_nonneg_left hC_rhs.le hδ (hR_δ j)) hexp_a.le)⟩
      have hu_meas : AEStronglyMeasurable u
          ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
        (hsol.locallyIntegrableOn.mono_set
          (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
      obtain ⟨htail_t, htail_x⟩ := tendsto_localizedMass_tail_zero_of_bdd hκ1 hγ_pos hϱ hR_pos
        hR_step hu_meas (fun j ↦ (hreg (R j) (hR_pos j)).2) (fun j ↦ (hreg (R j) (hR_pos j)).1)
        hJsq_bdd
      have hestimat3 : ∀ j, Jsq j ≤ ((C_dt + C_lap) / δ) *
          ((∫ t in Set.Ioo ((R j) ^ γ) (2 * (R j) ^ γ),
              (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j)) a t) ^ 2) ^
              (1 / a) +
           (∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
              (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
                |u (x, t)| ^ (a / 2) *
                  scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j) (x, t)) ^ 2) ^ (1 / a)) := by
        intro j
        obtain ⟨hcomb_int, hrhs_split⟩ := weakSol_rhs_split_le_tails hκ1 (hR_pos j) hneg_σ hϱ
          (h_dt (R j) (hR_pos j)) (h_lap (R j) (hR_pos j))
        have hlhs := weakSol_localizedMass_lhs_le_abs_rhs hsol hK hR₀1 hR₀ hϱ hκ1 (hR_ge_R₀ j)
          hcomb_int
        set φj := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 (R j) γ (hR_pos j)
        set T₁ : ℝ := (∫ t in Set.Ioo ((R j) ^ γ) (2 * (R j) ^ γ),
          (localizedMass u φj a t) ^ 2) ^ (1 / a)
        set T₂ : ℝ := (∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
          (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
            |u (x, t)| ^ (a / 2) * φj (x, t)) ^ 2) ^ (1 / a)
        have hT₁_nn : 0 ≤ T₁ := Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _
        have hT₂_nn : 0 ≤ T₂ := Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _
        have hKJ : K (4 * R j) * Jsq j ≤ (C_dt + C_lap) * (R j) ^ (-σ) * (T₁ + T₂) := by
          have h1 : K (4 * R j) * Jsq j ≤
              C_dt * (R j) ^ (-σ) * T₁ + C_lap * (R j) ^ (-σ) * T₂ := by
            dsimp only [Jsq, φj, T₁, T₂, γ, a] at hlhs hrhs_split ⊢
            linarith [hinit_nn (R j) (hR_ge_R₁ j)]
          have hRσ_nn : 0 ≤ (R j) ^ (-σ) := Real.rpow_nonneg (hR_pos j).le _
          have hdiff : (C_dt + C_lap) * (R j) ^ (-σ) * (T₁ + T₂) -
              (C_dt * (R j) ^ (-σ) * T₁ + C_lap * (R j) ^ (-σ) * T₂) =
              (R j) ^ (-σ) * (C_dt * T₂ + C_lap * T₁) := by ring
          linarith [mul_nonneg hRσ_nn (add_nonneg (mul_nonneg hC_dt.le hT₂_nn)
            (mul_nonneg hC_lap.le hT₁_nn))]
        have hmul_Rσ : K (4 * R j) * (R j) ^ σ * Jsq j ≤ (C_dt + C_lap) * (T₁ + T₂) := by
          calc K (4 * R j) * (R j) ^ σ * Jsq j
              = (K (4 * R j) * Jsq j) * (R j) ^ σ := by ring
            _ ≤ ((C_dt + C_lap) * (R j) ^ (-σ) * (T₁ + T₂)) * (R j) ^ σ :=
                mul_le_mul_of_nonneg_right hKJ (Real.rpow_nonneg (hR_pos j).le _)
            _ = (C_dt + C_lap) * ((R j) ^ (-σ) * (R j) ^ σ) * (T₁ + T₂) := by ring
            _ = (C_dt + C_lap) * (T₁ + T₂) := by
                rw [← Real.rpow_add (hR_pos j), neg_add_cancel, Real.rpow_zero, mul_one]
        rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
        exact (mul_le_mul_of_nonneg_right (hR_δ j) (hJsq_nn j)).trans hmul_Rσ
      have ht1_rpow := tendsto_rpow_zero_of_tendsto_zero (by positivity : 0 < 1 / a) htail_t
      have ht2_rpow := tendsto_rpow_zero_of_tendsto_zero (by positivity : 0 < 1 / a) htail_x
      have hrhs_zero : Tendsto (fun j ↦ ((C_dt + C_lap) / δ) *
          ((∫ t in Set.Ioo ((R j) ^ γ) (2 * (R j) ^ γ),
              (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j)) a t) ^ 2) ^
              (1 / a) +
           (∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
              (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
                |u (x, t)| ^ (a / 2) *
                  scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j) (x, t)) ^ 2) ^ (1 / a)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (C_dt + C_lap) / δ)).mul (ht1_rpow.add ht2_rpow)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero hJsq_nn
        hestimat3
  exact ae_eq_zero_of_tendsto_localizedMass_zero hκ1 ha0 hγ_pos hϱ hR_pos hR_tend
    hsol.locallyIntegrableOn (fun j ↦ (hreg (R j) (hR_pos j)).2)
    (fun j ↦ (hreg (R j) (hR_pos j)).1) hJsq_tend

/-- Combined existence and nonexistence dichotomy for `IsWeakEvolutionSol`: bundles global
positive `C^∞` solution existence when `Even k` and `1 ≤ q` with almost-everywhere vanishing of
weak solutions when `2 < p + q`, the critical `limsup` condition holds, and `u_{k-1}` satisfies
the initial-data positivity condition. -/
theorem thmain1 {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 < p) {K : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K) :
    (Even k → 1 ≤ q →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
          IsWeakEvolutionSol m k p q K (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
          ∀ x, iteratedDeriv (k - 1) (fun s ↦ u (x, s)) 0 < 0) ∧
    (∀ {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
      (hsol : IsWeakEvolutionSol m k p q K uInit u),
      2 < p + q →
      0 < Filter.limsup (fun R : ℝ ↦
        ((K R * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
          2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop →
      ((0 ≤ᵐ[volume] uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
        (Integrable (uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
          0 < ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x)) →
      u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0) :=
  ⟨fun hk_even hq1 ↦ thmain1_existence_even hN hm hk hk_even hp hq1 hK,
   fun hsol hpq hlim hinit ↦ thmain1_nonexistence hsol hK hpq hlim hinit⟩

/-- Joint non-vacuity witness for `thmain1_nonexistence`: at `N = 1, m = 1, k = 1, p = 2, q = 2`,
`K ≡ 1`, `uInit = 0`, `u = 0`, all hypotheses of `thmain1_nonexistence` hold simultaneously. -/
theorem exists_thmain1_nonexistence_joint_witness :
    ∃ (K : ℝ → ℝ) (uInit : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ),
      IsWeakEvolutionSol 1 1 2 2 K uInit u ∧
      IsRadialDecreasingPotential 1 K ∧
      2 < (2 : ℝ) + 2 ∧
      0 < Filter.limsup (fun R : ℝ ↦
        ((K R * R ^ ((2 * (1 : ℝ) + 2 * (1 : ℝ) / (1 : ℝ)) / ((2 : ℝ) + 2) - (1 : ℝ) +
          2 * (1 : ℝ) * (1 - 1 / (1 : ℝ))) : ℝ) : EReal)) atTop ∧
      ((0 ≤ᵐ[volume] uInit ⟨0, zero_lt_one⟩) ∨
        (Integrable (uInit ⟨0, zero_lt_one⟩) volume ∧ 0 < ∫ x, uInit ⟨0, zero_lt_one⟩ x)) := by
  refine ⟨fun _ ↦ 1, 0, 0,
    isWeakEvolutionSol_zero le_rfl le_rfl le_rfl zero_lt_two zero_lt_two (fun _ ↦ 1),
    isRadialDecreasingPotential_const_one, by norm_num, ?_,
    Or.inl (Eventually.of_forall fun _ ↦ le_rfl)⟩
  have hexp : (2 * (1 : ℝ) + 2 * (1 : ℝ) / (1 : ℝ)) / ((2 : ℝ) + 2) - (1 : ℝ) +
      2 * (1 : ℝ) * (1 - 1 / (1 : ℝ)) = 0 := by norm_num
  rw [hexp]
  have hcongr : (fun R : ℝ ↦ (((1 : ℝ) * R ^ (0 : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      fun _ ↦ ((1 : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    simp
  rw [Filter.limsup_congr hcongr, Filter.limsup_const]
  exact EReal.coe_pos.mpr zero_lt_one

end Theorem1Nonexistence

/-! ### 4. Critical Initial-Data Decay: Counterexample and Repaired Theorem -/

section PropositionLo

private lemma isRadialDecreasingPotential_one_add_rpow_neg {N : ℕ} {α : ℝ} (hα : 0 < α) :
    IsRadialDecreasingPotential N (fun r : ℝ ↦ (1 + r) ^ (-α)) := by
  refine ⟨?_, ?_, ?_, 2, one_lt_two, fun R hR ↦ ?_⟩
  · refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun r hr ↦ ?_
    have hr' : 0 < r := hr
    exact Or.inl (by linarith)
  · intro r hr
    exact Real.rpow_pos_of_pos (by linarith) _
  · exact (Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖))).locallyIntegrable
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
        ⟨(1 + 1) ^ (-α), 1, ⟨zero_lt_one, by linarith⟩, rfl⟩ ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hr.1]) (by linarith [hr.2]) (by linarith)
    · intro w hw
      have hcont : ContinuousAt (fun r : ℝ ↦ (1 + r) ^ (-α)) R :=
        (continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (ne_of_gt (by linarith : (0 : ℝ) < 1 + R)))
      have hlt : ∀ᶠ r in 𝓝[<] R, (1 + r) ^ (-α) < w :=
        (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hw)
      have hmem : ∀ᶠ r in 𝓝[<] R, r ∈ Set.Ioo (0 : ℝ) R :=
        Ioo_mem_nhdsLT (by linarith : (0 : ℝ) < R)
      obtain ⟨r, hr_lt, hr_mem⟩ := (hlt.and hmem).exists
      exact ⟨(1 + r) ^ (-α), ⟨r, hr_mem, rfl⟩, hr_lt⟩

private lemma integral_eucl1_one_add_norm_rpow_neg_two :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖z‖) ^ (-2 : ℝ)) volume ∧
    ∫ z : EuclideanSpace ℝ (Fin 1), (1 + ‖z‖) ^ (-2 : ℝ) = 2 := by
  let f : ℝ → ℝ := fun r ↦ (1 + r) ^ (-2 : ℝ)
  have hf_int_Ioi : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    have hshift : IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num)
    have hpre : ((fun r : ℝ ↦ r + 1) ⁻¹' Set.Ioi (1 : ℝ)) = Set.Ioi (0 : ℝ) := by
      ext r; simp
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
    have hemb := (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hshift
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun r _ ↦ by dsimp [f]; rw [add_comm]) measurableSet_Ioi
  have hball1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (ball 0 1) = 2 := by
    let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (-1 : ℝ) 1
    have hpres := PiLp.volume_preserving_ofLp (Fin 1)
    have hpre : (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' S = ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      ext x
      simp only [S, mem_preimage, mem_univ_pi, Fin.forall_fin_one, mem_Ioo, mem_ball_zero_iff,
        EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_lt' zero_lt_one, one_pow, sq_lt_one_iff_abs_lt_one, abs_lt]
    have hmeas_eq : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 1) = 2 := by
      rw [← hpre, hpres.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
        Real.volume_pi_Ioo]
      norm_num
    simp [Measure.real, hmeas_eq]
  have hint_eucl : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ f ‖z‖) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 1))) (f := f)]
    simpa [finrank_euclideanSpace_fin] using hf_int_Ioi
  refine ⟨hint_eucl, ?_⟩
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 1))) f
  rw [finrank_euclideanSpace_fin, hball1] at hrad
  simp only [Nat.sub_self, pow_zero, one_smul, one_mul, smul_eq_mul] at hrad
  have hval_Ioi : ∫ r in Set.Ioi (0 : ℝ), f r = 1 := by
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(1 + s) ^ (-1 : ℝ)) (f r) r := by
      intro r hr
      have hr_pos : (1 + r) ≠ 0 := by linarith [mem_Ici.mp hr]
      have h1 := ((Real.hasDerivAt_rpow_const (p := (-1 : ℝ)) (Or.inl hr_pos)).comp r
        ((hasDerivAt_id r).const_add 1)).neg
      refine h1.congr_deriv ?_
      dsimp [f]; ring_nf
    have htend : Tendsto (fun s : ℝ ↦ -(1 + s) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ 1 + s) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp h1).neg
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int_Ioi htend
  rw [hrad, hval_Ioi, mul_one]

/-- Counterexample showing that critical initial-data decay nonexistence fails when `2 < p + q` is
omitted: at `N = 1, m = 1, k = 2, p = 1 / 2, q = 1 / 2`, `K(r) = (1 + r) ^ (-2)`, `β = 3`, `κ = 2`,
the smooth positive function `u(x, t) = Real.cosh (2 * t)` with `uInit 0 = 1`, `uInit 1 = 0`
satisfies Condition `(A)`, `2 * m ≤ κ`, `IsWeakEvolutionSol`, the initial-data decay bound
`|∫ uInit 1 x * ϱ(‖x‖/R)^2| ≤ C * R ^ (-3)` for every standard radial cutoff `ϱ`, and the
`0 < limsup` hypothesis, yet `u` is strictly positive everywhere and does not vanish a.e. on
`ℝ × (0, ∞)`. -/
theorem erratum_prop_lo_counterexample :
    let K : ℝ → ℝ := fun r ↦ (1 + r) ^ (-2 : ℝ)
    let u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun pt ↦ Real.cosh (2 * pt.2)
    let uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ ↦ 1, fun _ ↦ 0]
    IsRadialDecreasingPotential 1 K ∧
    2 * 1 ≤ 2 ∧
    IsWeakEvolutionSol 1 2 (1 / 2) (1 / 2) K uInit u ∧
    (∀ (ϱ : ℝ → ℝ), IsStandardRadialCutoff ϱ →
      ∃ C ≥ (0 : ℝ), ∀ R ≥ 1,
        |∫ x : EuclideanSpace ℝ (Fin 1), uInit 1 x * (ϱ (‖x‖ / R)) ^ 2| ≤ C * R ^ (-3 : ℝ)) ∧
    0 < Filter.limsup (fun R : ℝ ↦
      ((K R * R ^ (min (3 : ℝ)
        ((2 * (1 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) / ((1 / 2 : ℝ) + 1 / 2) - (1 : ℝ) +
          2 * (1 : ℝ) * (1 - 1 / (2 : ℝ)))) : ℝ) : EReal)) atTop ∧
    ¬ (u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0) := by
  intro K u uInit
  obtain ⟨hK_int, hK_val⟩ := integral_eucl1_one_add_norm_rpow_neg_two
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦ Real.cosh_pos (2 * pt.2)
  have hu_cd : ContDiff ℝ ∞ u := Real.contDiff_cosh.comp (contDiff_const.mul contDiff_snd)
  have hconv_eq : ∀ x t,
      radialConv K (1 / 2) u x t = 2 * (Real.cosh (2 * t)) ^ (1 / 2 : ℝ) := by
    intro x t; rw [radialConv_def]
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ K ‖x - y‖ * |u (y, t)| ^ (1 / 2 : ℝ)) =
        fun y ↦ (Real.cosh (2 * t)) ^ (1 / 2 : ℝ) * (1 + ‖x - y‖) ^ (-2 : ℝ) := by
      ext y; dsimp [K, u]; rw [abs_of_pos (Real.cosh_pos (2 * t)), mul_comm]
    rw [heq, integral_const_mul,
      ← integral_sub_left_eq_self (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖x - y‖) ^ (-2 : ℝ))
        volume x]
    have hshift : (∫ z : EuclideanSpace ℝ (Fin 1), (1 + ‖x - (x - z)‖) ^ (-2 : ℝ)) = 2 := by
      simpa [sub_sub_cancel] using hK_val
    rw [hshift, mul_comm]
  have hconv_ae : ∀ᵐ pt ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ (1 / 2 : ℝ))
        volume := by
    refine Eventually.of_forall fun pt ↦ ?_
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        K ‖pt.1 - y‖ * |u (y, pt.2)| ^ (1 / 2 : ℝ)) =
        fun y ↦ (Real.cosh (2 * pt.2)) ^ (1 / 2 : ℝ) * (1 + ‖pt.1 - y‖) ^ (-2 : ℝ) := by
      ext y; dsimp [K, u]; rw [abs_of_pos (Real.cosh_pos (2 * pt.2)), mul_comm]
    rw [heq]
    have hcomp : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖pt.1 - y‖) ^ (-2 : ℝ))
        volume := by simpa [sub_sub_cancel] using hK_int.comp_sub_left pt.1
    exact hcomp.const_mul _
  have hconv_loc : LocallyIntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦ radialConv K (1 / 2) u pt.1 pt.2 *
        |u pt| ^ (1 / 2 : ℝ)) (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume) := by
    have hcont : Continuous (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        radialConv K (1 / 2) u pt.1 pt.2 * |u pt| ^ (1 / 2 : ℝ)) := by
      have heq : (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          radialConv K (1 / 2) u pt.1 pt.2 * |u pt| ^ (1 / 2 : ℝ)) =
          fun pt ↦ 2 * Real.cosh (2 * pt.2) := by
        ext ⟨x, t⟩; rw [hconv_eq x t]; dsimp [u]
        rw [abs_of_pos (Real.cosh_pos (2 * t)), mul_assoc,
          ← Real.rpow_add (Real.cosh_pos (2 * t)),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      rw [heq]
      exact continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))
    exact hcont.locallyIntegrable.locallyIntegrableOn _
  have hd1 : ∀ s : ℝ, deriv (fun r ↦ Real.cosh (2 * r)) s = 2 * Real.sinh (2 * s) := fun s ↦ by
    have h : HasDerivAt (fun r ↦ Real.cosh (2 * r)) (Real.sinh (2 * s) * (2 * 1)) s :=
      (Real.hasDerivAt_cosh (2 * s)).comp s ((hasDerivAt_id' s).const_mul 2)
    rw [h.deriv]; ring
  have hd2 : ∀ s : ℝ, iteratedDeriv 2 (fun r ↦ Real.cosh (2 * r)) s = 4 * Real.cosh (2 * s) :=
    fun s ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun r ↦ Real.cosh (2 * r)) = fun r ↦ 2 * Real.sinh (2 * r) from funext hd1]
      have h : HasDerivAt (fun r ↦ 2 * Real.sinh (2 * r)) (2 * (Real.cosh (2 * s) * (2 * 1))) s :=
        ((Real.hasDerivAt_sinh (2 * s)).comp s ((hasDerivAt_id' s).const_mul 2)).const_mul 2
      rw [h.deriv]; ring
  have hineq : ∀ pt ∈ (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
      radialConv K (1 / 2) u pt.1 pt.2 * |u pt| ^ (1 / 2 : ℝ) ≤
        iteratedDeriv 2 (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ _; rw [hconv_eq x t]
    have hlap0 : iteratedLaplacian 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Real.cosh (2 * t)) x =
        0 := by rw [iteratedLaplacian_const le_rfl, Pi.zero_apply]
    dsimp only [u]
    rw [abs_of_pos (Real.cosh_pos (2 * t)), mul_assoc,
      ← Real.rpow_add (Real.cosh_pos (2 * t)),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, hd2 t, hlap0, mul_zero, add_zero]
    linarith [Real.cosh_pos (2 * t)]
  have hsol_class := isWeakEvolutionSol_of_classical le_rfl le_rfl (by omega) (by norm_num)
    (by norm_num) hu_cd hconv_ae hconv_loc hineq
  have hinit_eq : (fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      iteratedDeriv i (fun s ↦ u (x, s)) 0) = uInit := by
    ext i x; fin_cases i
    · simp [u, uInit]
    · simp [u, uInit, iteratedDeriv_one, hd1 0]
  rw [hinit_eq] at hsol_class
  refine ⟨isRadialDecreasingPotential_one_add_rpow_neg zero_lt_two, le_rfl, hsol_class, ?_, ?_, ?_⟩
  · intro ϱ _; refine ⟨0, le_rfl, fun R _ ↦ ?_⟩; simp [uInit]
  · have hexp : min (3 : ℝ)
        ((2 * (1 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) / ((1 / 2 : ℝ) + 1 / 2) - (1 : ℝ) +
          2 * (1 : ℝ) * (1 - 1 / (2 : ℝ))) = 3 := by norm_num
    rw [hexp]
    have h_ge_one : ∀ᶠ R : ℝ in atTop, ((1 : ℝ) : EReal) ≤
        ((K R * R ^ (3 : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      refine EReal.coe_le_coe_iff.mpr ?_; dsimp [K]
      have hR_pos : 0 < R := by linarith
      have hk_ge : (2 * R) ^ (-2 : ℝ) ≤ (1 + R) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      calc (1 : ℝ)
          ≤ R / 4 := by linarith
        _ = (2 * R) ^ (-2 : ℝ) * R ^ (3 : ℝ) := by
            rw [Real.mul_rpow zero_le_two hR_pos.le, mul_assoc, ← Real.rpow_add hR_pos]
            norm_num; ring
        _ ≤ (1 + R) ^ (-2 : ℝ) * R ^ (3 : ℝ) :=
            mul_le_mul_of_nonneg_right hk_ge (Real.rpow_nonneg hR_pos.le _)
    have hlim_ge : ((1 : ℝ) : EReal) ≤
        Filter.limsup (fun R : ℝ ↦ ((K R * R ^ (3 : ℝ) : ℝ) : EReal)) atTop :=
      le_limsup_of_frequently_le h_ge_one.frequently ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
    exact lt_of_lt_of_le (EReal.coe_pos.mpr zero_lt_one) hlim_ge
  · intro hae
    let μ_pos : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))
    have hmeas_pos : 0 < μ_pos Set.univ := by
      dsimp [μ_pos]; rw [Measure.restrict_apply_univ]
      exact (isOpen_univ.prod isOpen_Ioi).measure_pos
        (volume : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)) ⟨(0, 1), mem_univ _, zero_lt_one⟩
    have _ : NeZero μ_pos := ⟨fun h0 ↦ hmeas_pos.ne' (by simp [h0])⟩
    obtain ⟨pt, hpt⟩ := (hae : u =ᵐ[μ_pos] 0).exists
    exact (hu_pos pt).ne' hpt

/-- Weighted AM-GM (`Young's inequality`) step reducing `K(4R) J_R^2 ≤ C_init R^{-β} + C_rhs
R^{-σ} (J_R^2)^{1/a}` to an explicit upper bound in terms of `K(4R) R^{min β σ}`. -/
private lemma young_localizedMass_bound {a β σ Jsq KR C_init C_rhs R : ℝ}
    (ha2 : 2 < a) (hKR : 0 < KR) (hR1 : 1 ≤ R) (hJsq : 0 ≤ Jsq)
    (hC_init : 0 < C_init) (hC_rhs : 0 < C_rhs)
    (hwea : KR * Jsq ≤ C_init * R ^ (-β) + C_rhs * R ^ (-σ) * Jsq ^ (1 / a)) :
    Jsq ≤ 2 * C_init / (KR * R ^ (min β σ)) +
      2 * (2 / a) ^ (1 / (a - 1)) * (C_rhs / (KR * R ^ (min β σ))) ^ (a / (a - 1)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have ha0 : 0 < a := by linarith
  have ha1_pos : 0 < a - 1 := by linarith
  set μ_exp : ℝ := min β σ
  have hμ_pos : 0 < KR * R ^ μ_exp := mul_pos hKR (Real.rpow_pos_of_pos hR_pos μ_exp)
  have hK_mono_β : KR * R ^ μ_exp ≤ KR * R ^ β :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (min_le_left β σ)) hKR.le
  have hK_mono_σ : KR * R ^ μ_exp ≤ KR * R ^ σ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (min_le_right β σ)) hKR.le
  have hdiv_K : Jsq ≤ C_init / (KR * R ^ β) + (C_rhs / (KR * R ^ σ)) * Jsq ^ (1 / a) := by
    have h1 : Jsq ≤ (C_init * R ^ (-β) + C_rhs * R ^ (-σ) * Jsq ^ (1 / a)) / KR :=
      (le_div_iff₀' hKR).mpr hwea
    refine h1.trans_eq ?_
    rw [add_div, Real.rpow_neg hR_pos.le β, Real.rpow_neg hR_pos.le σ]
    field_simp
  set A_term : ℝ := C_rhs / (KR * R ^ μ_exp)
  have hA_pos : 0 < A_term := div_pos hC_rhs hμ_pos
  have hdiv_μ : Jsq ≤ C_init / (KR * R ^ μ_exp) + A_term * Jsq ^ (1 / a) :=
    hdiv_K.trans (add_le_add (div_le_div_of_nonneg_left hC_init.le hμ_pos hK_mono_β)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC_rhs.le hμ_pos hK_mono_σ)
        (Real.rpow_nonneg hJsq _)))
  let w₁ : ℝ := 1 / a; let w₂ : ℝ := (a - 1) / a
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
  let p₁ : ℝ := (a / 2) * Jsq
  let p₂ : ℝ := (2 / a) ^ (1 / (a - 1)) * A_term ^ (a / (a - 1))
  have hp₁ : 0 ≤ p₁ := mul_nonneg (by positivity) hJsq
  have hp₂ : 0 ≤ p₂ := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hA_pos.le _)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw_sum
  have hlhs_eq : p₁ ^ w₁ * p₂ ^ w₂ = A_term * Jsq ^ (1 / a) := by
    dsimp [p₁, p₂, w₁, w₂]
    rw [Real.mul_rpow (by positivity) hJsq,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hA_pos.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hA_pos.le]
    have ha1_ne : a - 1 ≠ 0 := ha1_pos.ne'
    have ha_ne : a ≠ 0 := ha0.ne'
    rw [show (1 / (a - 1)) * ((a - 1) / a) = 1 / a by field_simp,
      show (a / (a - 1)) * ((a - 1) / a) = 1 by field_simp, Real.rpow_one]
    calc (a / 2) ^ (1 / a) * Jsq ^ (1 / a) * ((2 / a) ^ (1 / a) * A_term)
        = ((a / 2) * (2 / a)) ^ (1 / a) * (A_term * Jsq ^ (1 / a)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ = A_term * Jsq ^ (1 / a) := by
          rw [show (a / 2) * (2 / a) = 1 by field_simp, Real.one_rpow, one_mul]
  have hw₁p₁ : w₁ * p₁ = (1 / 2) * Jsq := by dsimp [w₁, p₁]; field_simp
  have hw₂_le : w₂ ≤ 1 := by dsimp [w₂]; rw [div_le_one ha0]; linarith
  have hmul2 : Jsq ≤ 2 * (C_init / (KR * R ^ μ_exp)) + 2 * p₂ := by
    linarith [hdiv_μ, hlhs_eq, hamgm, hw₁p₁, mul_le_of_le_one_left hp₂ hw₂_le]
  refine hmul2.trans_eq ?_
  dsimp [p₂]; ring

/-- Monotonicity of the nonlinear convolution integral `∫ (K * |u|^p) |u|^q φ_R` between nested
space-time cutoffs `φ_{R_0} ≤ φ_R` when `2 R_0 < R` and `2 R_0^γ < R^γ`. -/
private lemma integral_nonlin_scaledSpaceTimeTest_mono {N κ : ℕ} (hN : 1 ≤ N) (hκ1 : 1 ≤ κ)
    {p q R₀ R γ : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) (hjx : 2 * R₀ < R) (hjt : 2 * R₀ ^ γ < R ^ γ)
    {K ϱ : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K) (hϱ : IsStandardRadialCutoff ϱ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hnonlin_loc : LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume)) :
    ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
      radialConv K p u pt.1 pt.2 * |u pt| ^ q * scaledSpaceTimeTest ϱ hϱ κ hκ1 R₀ γ hR₀ pt ≤
    ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
      radialConv K p u pt.1 pt.2 * |u pt| ^ q * scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt := by
  have hint_nonlin :
      ∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ),
        IntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q * ψ pt)
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
    intro ψ
    let Kset := tsupport ψ ∩ (Set.univ ×ˢ Set.Ici (0 : ℝ))
    have hKcomp : IsCompact Kset :=
      ψ.hasCompactSupport.inter_right (isClosed_univ.prod isClosed_Ici)
    obtain ⟨Cψ, hCψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    have hKmul : Integrable (Kset.indicator fun pt ↦
        radialConv K p u pt.1 pt.2 * |u pt| ^ q * ψ pt) (volume.prod volume) :=
      (integrable_indicator_iff hKcomp.measurableSet).mpr
        ((Integrable.bdd_mul (f := fun pt ↦ ψ pt)
          (g := fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
          (hnonlin_loc.integrableOn_compact_subset inter_subset_right hKcomp)
          ψ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall fun pt ↦ by simpa [Real.norm_eq_abs] using hCψ pt)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _))
    refine ((integrable_indicator_iff (isClosed_univ.prod isClosed_Ici).measurableSet).mp
      (hKmul.congr (Eventually.of_forall fun pt ↦ ?_))).mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)
    by_cases hpt : pt ∈ Kset
    · simp [hpt, hpt.2]
    · simp only [indicator_of_notMem hpt]
      by_cases hmem : pt ∈ Set.univ ×ˢ Set.Ici (0 : ℝ)
      · simp [hmem, image_eq_zero_of_notMem_tsupport (fun h ↦ hpt ⟨h, hmem⟩)]
      · simp [hmem]
  rw [Measure.volume_eq_prod]
  refine setIntegral_mono_on
    (hint_nonlin (scaledSpaceTimeTest ϱ hϱ κ hκ1 R₀ γ hR₀))
    (hint_nonlin (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR))
    (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (radialConv_nonneg hN hK.nonneg p u pt.1 pt.2) (Real.rpow_nonneg (abs_nonneg _) q))
  by_cases hx : 2 * R₀ < ‖pt.1‖
  · rw [scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ1 R₀ γ hR₀ hx pt.2]
    exact scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR pt
  · by_cases ht : 2 * R₀ ^ γ < |pt.2|
    · rw [scaledSpaceTimeTest_eq_zero_of_abs_gt ϱ hϱ κ hκ1 R₀ γ hR₀ pt.1 ht]
      exact scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR pt
    · push Not at hx ht
      rw [scaledSpaceTimeTest_eq_one_of_mem ϱ hϱ κ hκ1 R γ hR
        (lt_of_le_of_lt hx hjx) (lt_of_le_of_lt ht hjt)]
      exact scaledSpaceTimeTest_le_one ϱ hϱ κ hκ1 R₀ γ hR₀ pt

/-- Repaired critical initial-data decay nonexistence theorem: assume `2 < p + q`, `0 < β`,
`(max (2 * m) k : ℝ) * ((p + q) / (p + q - 2)) ≤ κ`, `K` satisfies Condition `(A)`, `ϱ` is a
standard radial cutoff with `(fun R ↦ ∫ x, u_{k-1}(x) ϱ(‖x‖ / R)^κ) =O[atTop] (fun R ↦ R ^ (-β))`,
and `0 < limsup_{R → ∞} K(R) R^{min β ((2N + 2m/k)/(p+q) - N + 2m(1 - 1/k))}`. Then every weak
solution `u` of `∂_t^k u + (-Δ)^m u ≥ (K * |u|^p) |u|^q` vanishes a.e. on `ℝ^N × (0, ∞)`. -/
theorem repaired_prop_lo {N m k κ : ℕ} {p q β : ℝ} {K ϱ : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m k p q K uInit u)
    (hK : IsRadialDecreasingPotential N K)
    (hϱ : IsStandardRadialCutoff ϱ)
    (hpq : 2 < p + q)
    (hκ : (max (2 * m) k : ℝ) * ((p + q) / (p + q - 2)) ≤ κ)
    (hβ : 0 < β)
    (hinit : (fun R : ℝ ↦
      ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x *
        (ϱ (‖x‖ / R)) ^ κ) =O[atTop] (fun R : ℝ ↦ R ^ (-β)))
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦
      ((K R * R ^ (min β ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / (k : ℝ)))) : ℝ) : EReal)) atTop) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hN := hsol.one_le_dim; have hm := hsol.one_le_spaceOrder; have hk := hsol.one_le_timeOrder
  set a : ℝ := p + q
  have ha2 : 2 < a := hpq
  have ha1_pos : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hexp_a : 0 < a / (a - 1) := div_pos ha0 ha1_pos
  set γ : ℝ := (2 * m : ℝ) / k
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  set σ : ℝ := (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / a - (N : ℝ) +
    2 * (m : ℝ) * (1 - 1 / (k : ℝ))
  set μ_exp : ℝ := min β σ
  have hneg_σ : (N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a = -σ := by
    dsimp [σ]; ring
  have hκ1 : 1 ≤ κ := Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
    ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha2)).mpr
    (sub_le_self a zero_le_two))).trans hκ)
  obtain ⟨R₀, hR₀1, hR₀⟩ := hK.exists_sInf_eq
  obtain ⟨c₀, hc₀⟩ := hinit.bound
  rw [Filter.eventually_atTop] at hc₀; obtain ⟨R_bigO, hR_bigO⟩ := hc₀
  let C_init : ℝ := max c₀ 1
  have hC_init_pos : 0 < C_init := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R₁ : ℝ := max R_bigO 1
  have hinit_lower : ∀ R ≥ R₁, -(C_init * R ^ (-β)) ≤
      ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x * (ϱ (‖x‖ / R)) ^ κ := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
    have h1 := hR_bigO R ((le_max_left _ _).trans hR)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)] at h1
    linarith [neg_abs_le (∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x *
      (ϱ (‖x‖ / R)) ^ κ),
      mul_le_mul_of_nonneg_right (le_max_left c₀ 1) (Real.rpow_nonneg hR_pos.le (-β))]
  have hreg := fun (R : ℝ) (hR : 0 < R) ↦
    weakSol_localizedMass_integrable_all_pos hsol hK hR₀1 hR₀ hϱ hκ1 hγ_pos R hR
  obtain ⟨C_dt, hC_dt, h_dt⟩ := exists_integral_abs_mul_iteratedDeriv_le hN hm hk ha2 rfl
    hκ hϱ hsol.locallyIntegrableOn (fun R hR ↦ (hreg R hR).2) (fun R hR ↦ (hreg R hR).1)
  obtain ⟨C_lap, hC_lap, h_lap⟩ := exists_integral_abs_mul_iteratedLaplacian_le hN hm hk ha2 rfl
    hκ hϱ hsol.locallyIntegrableOn (fun R hR ↦ (hreg R hR).2) (fun R hR ↦ (hreg R hR).1)
  obtain ⟨C_rhs, hC_rhs, h_rhs⟩ := exists_integral_rhs_le_localizedMass hN hm hk ha2 rfl
    hκ hϱ hsol.locallyIntegrableOn (fun R hR ↦ (hreg R hR).2) (fun R hR ↦ (hreg R hR).1)
  obtain ⟨R, δ, hδ, hR0, hR_step, hR_δ, hR_cases⟩ :=
    exists_dyadic_seq_potential_rpow μ_exp (max R₀ R₁) hlim
  have hR_pos : ∀ j, 0 < R j := fun j ↦ (pos_and_ge_of_dyadic hR0 hR_step j).1
  have hR_ge1 : ∀ j, 1 ≤ R j := fun j ↦
    (le_max_right R_bigO 1).trans ((le_max_right R₀ R₁).trans
      (pos_and_ge_of_dyadic hR0 hR_step j).2)
  have hR_ge_R₀ : ∀ j, R₀ ≤ R j :=
    fun j ↦ (le_max_left R₀ R₁).trans (pos_and_ge_of_dyadic hR0 hR_step j).2
  have hR_ge_R₁ : ∀ j, R₁ ≤ R j :=
    fun j ↦ (le_max_right R₀ R₁).trans (pos_and_ge_of_dyadic hR0 hR_step j).2
  have hR_tend : Tendsto R atTop atTop := tendsto_atTop_of_dyadic (hR_pos 0) hR_step
  have hσ_nonneg : 0 ≤ σ := by
    have hμ_nonneg : 0 ≤ μ_exp := by
      by_contra hμ_neg; push Not at hμ_neg
      obtain ⟨Kmax, _, hKmax⟩ := hK.exists_bddAbove_Ici_one
      have htend0 : Tendsto (fun j ↦ Kmax * (R j) ^ μ_exp) atTop (𝓝 0) := by
        simpa [neg_neg] using (tendsto_const_nhds (x := Kmax)).mul
          ((tendsto_rpow_neg_atTop (neg_pos.mpr hμ_neg)).comp hR_tend)
      exact hδ.not_ge (ge_of_tendsto htend0 (Eventually.of_forall fun j ↦
        (hR_δ j).trans (mul_le_mul_of_nonneg_right (hKmax (4 * R j) (by linarith [hR_ge1 j]))
          (Real.rpow_nonneg (hR_pos j).le _))))
    exact hμ_nonneg.trans (min_le_right β σ)
  let Jsq : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
    (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j)) a t) ^ 2
  have hJsq_nn : ∀ j, 0 ≤ Jsq j :=
    fun j ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hyoung_bound : ∀ j,
      Jsq j ≤ 2 * C_init / (K (4 * R j) * (R j) ^ μ_exp) +
        2 * (2 / a) ^ (1 / (a - 1)) * (C_rhs / (K (4 * R j) * (R j) ^ μ_exp)) ^ (a / (a - 1)) := by
    intro j
    have hlhs := weakSol_localizedMass_lhs_le_abs_rhs hsol hK hR₀1 hR₀ hϱ hκ1 (hR_ge_R₀ j)
      (h_rhs (R j) (hR_pos j)).1
    have hrhs_j := (h_rhs (R j) (hR_pos j)).2; rw [hneg_σ] at hrhs_j
    refine young_localizedMass_bound ha2 (hK.pos (4 * R j) (by linarith [hR_pos j])) (hR_ge1 j)
      (hJsq_nn j) hC_init_pos hC_rhs ?_
    dsimp only [Jsq, γ, a] at hlhs hrhs_j ⊢
    linarith [hinit_lower (R j) (hR_ge_R₁ j)]
  have hJsq_tend : Tendsto Jsq atTop (𝓝 0) := by
    rcases hR_cases with htend_inf | ⟨_, _⟩
    · have ht1 : Tendsto (fun j ↦ 2 * C_init / (K (4 * R j) * (R j) ^ μ_exp)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := 2 * C_init)).mul (tendsto_inv_atTop_zero.comp htend_inf)
      have hdiv_rhs : Tendsto (fun j ↦ C_rhs / (K (4 * R j) * (R j) ^ μ_exp)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := C_rhs)).mul (tendsto_inv_atTop_zero.comp htend_inf)
      have ht2 : Tendsto (fun j ↦ 2 * (2 / a) ^ (1 / (a - 1)) *
          (C_rhs / (K (4 * R j) * (R j) ^ μ_exp)) ^ (a / (a - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * (2 / a) ^ (1 / (a - 1)))).mul
          (tendsto_rpow_zero_of_tendsto_zero hexp_a hdiv_rhs)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ht1.add ht2) hJsq_nn hyoung_bound
    · have hJsq_bdd : ∃ B : ℝ, ∀ j, Jsq j ≤ B :=
        ⟨2 * C_init / δ + 2 * (2 / a) ^ (1 / (a - 1)) * (C_rhs / δ) ^ (a / (a - 1)),
          fun j ↦ (hyoung_bound j).trans (add_le_add
            (div_le_div_of_nonneg_left (by positivity) hδ (hR_δ j))
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (div_nonneg hC_rhs.le (hδ.le.trans (hR_δ j)))
                (div_le_div_of_nonneg_left hC_rhs.le hδ (hR_δ j)) hexp_a.le) (by positivity)))⟩
      have hu_meas : AEStronglyMeasurable u
          ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
        (hsol.locallyIntegrableOn.mono_set
          (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
      obtain ⟨htail_t, htail_x⟩ := tendsto_localizedMass_tail_zero_of_bdd hκ1 hγ_pos hϱ hR_pos
        hR_step hu_meas (fun j ↦ (hreg (R j) (hR_pos j)).2) (fun j ↦ (hreg (R j) (hR_pos j)).1)
        hJsq_bdd
      let I_nonlin : ℕ → ℝ := fun j ↦ ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        radialConv K p u pt.1 pt.2 * |u pt| ^ q *
          scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j) pt
      have hI_nn : ∀ j, 0 ≤ I_nonlin j := fun j ↦
        setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦
          mul_nonneg (mul_nonneg (radialConv_nonneg hN hK.nonneg p u pt.1 pt.2)
            (Real.rpow_nonneg (abs_nonneg _) q))
            (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 (R j) γ (hR_pos j) pt)
      have hI_le : ∀ j, I_nonlin j ≤ C_init * (R j) ^ (-β) + (C_dt + C_lap) *
          ((∫ t in Set.Ioo ((R j) ^ γ) (2 * (R j) ^ γ),
              (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j)) a t) ^ 2) ^
              (1 / a) +
           (∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
              (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
                |u (x, t)| ^ (a / 2) *
                  scaledSpaceTimeTest ϱ hϱ κ hκ1 (R j) γ (hR_pos j) (x, t)) ^ 2) ^ (1 / a)) := by
        intro j
        obtain ⟨hcomb_int, hrhs_split⟩ := weakSol_rhs_split_le_tails hκ1 (hR_pos j) hneg_σ hϱ
          (h_dt (R j) (hR_pos j)) (h_lap (R j) (hR_pos j))
        have hnonlin := weakSol_nonlin_lhs_le_abs_rhs hsol hϱ hκ1 (hR_pos j) hcomb_int
        set φj := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 (R j) γ (hR_pos j)
        set T₁ : ℝ := (∫ t in Set.Ioo ((R j) ^ γ) (2 * (R j) ^ γ),
          (localizedMass u φj a t) ^ 2) ^ (1 / a)
        set T₂ : ℝ := (∫ t in Set.Ioo 0 (2 * (R j) ^ γ),
          (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
            |u (x, t)| ^ (a / 2) * φj (x, t)) ^ 2) ^ (1 / a)
        have hT₁_nn : 0 ≤ T₁ := Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _
        have hT₂_nn : 0 ≤ T₂ := Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _
        have hRσ_le1 : (R j) ^ (-σ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 j) (neg_nonpos.mpr hσ_nonneg)
        have h1 : I_nonlin j ≤
            C_init * (R j) ^ (-β) + C_dt * (R j) ^ (-σ) * T₁ + C_lap * (R j) ^ (-σ) * T₂ := by
          dsimp only [I_nonlin, φj, T₁, T₂, γ, a] at hnonlin hrhs_split ⊢
          linarith [hinit_lower (R j) (hR_ge_R₁ j)]
        have h2 : C_dt * (R j) ^ (-σ) * T₁ ≤ C_dt * T₁ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_dt.le hRσ_le1) hT₁_nn
        have h3 : C_lap * (R j) ^ (-σ) * T₂ ≤ C_lap * T₂ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_lap.le hRσ_le1) hT₂_nn
        have hdiff : (C_dt + C_lap) * (T₁ + T₂) - (C_dt * T₁ + C_lap * T₂) =
            C_dt * T₂ + C_lap * T₁ := by ring
        linarith [mul_nonneg hC_dt.le hT₂_nn, mul_nonneg hC_lap.le hT₁_nn]
      have hRβ_zero : Tendsto (fun j ↦ C_init * (R j) ^ (-β)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C_init)).mul
          ((tendsto_rpow_neg_atTop hβ).comp hR_tend)
      have ht1_rpow := tendsto_rpow_zero_of_tendsto_zero (by positivity : 0 < 1 / a) htail_t
      have ht2_rpow := tendsto_rpow_zero_of_tendsto_zero (by positivity : 0 < 1 / a) htail_x
      have hI_tend_zero : Tendsto I_nonlin atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hRβ_zero.add ((tendsto_const_nhds (x := C_dt + C_lap)).mul
            (ht1_rpow.add ht2_rpow))) hI_nn hI_le
      have hJsq_eq_zero : ∀ j₀, Jsq j₀ = 0 := by
        intro j₀
        have hRγ_tend : Tendsto (fun j ↦ (R j) ^ γ) atTop atTop :=
          (tendsto_rpow_atTop hγ_pos).comp hR_tend
        obtain ⟨_, _, hlk_j₀⟩ := lemma_lk_general hN hsol.pos_p hsol.pos_q hK hR₀1 hR₀
          (γ := γ) (hR_ge_R₀ j₀) hκ1 hϱ hu_meas hsol.locallyIntegrableOn_nonlin
          hsol.ae_integrable_radialConv
        have h_ev_mono : ∀ᶠ j in atTop, I_nonlin j₀ ≤ I_nonlin j := by
          filter_upwards [hR_tend.eventually_gt_atTop (2 * R j₀),
            hRγ_tend.eventually_gt_atTop (2 * (R j₀) ^ γ)] with j hjx hjt
          exact integral_nonlin_scaledSpaceTimeTest_mono hN hκ1 (hR_pos j₀) (hR_pos j) hjx hjt
            hK hϱ hsol.locallyIntegrableOn_nonlin
        have hI0_le : I_nonlin j₀ ≤ 0 := ge_of_tendsto hI_tend_zero h_ev_mono
        have hKJ0 : K (4 * R j₀) * Jsq j₀ ≤ 0 := by
          dsimp only [Jsq, a, I_nonlin] at hlk_j₀ hI0_le ⊢; linarith
        exact le_antisymm
          (nonpos_of_mul_nonpos_right hKJ0 (hK.pos (4 * R j₀) (by linarith [hR_pos j₀])))
          (hJsq_nn j₀)
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun j ↦ (hJsq_eq_zero j).symm
  exact ae_eq_zero_of_tendsto_localizedMass_zero hκ1 ha0 hγ_pos hϱ hR_pos hR_tend
    hsol.locallyIntegrableOn (fun j ↦ (hreg (R j) (hR_pos j)).2)
    (fun j ↦ (hreg (R j) (hR_pos j)).1) hJsq_tend

end PropositionLo

end Papers.arxiv_2203_10911

end
