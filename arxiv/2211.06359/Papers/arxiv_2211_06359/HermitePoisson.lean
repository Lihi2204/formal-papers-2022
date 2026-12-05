module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.HermiteBasic

import Papers.arxiv_2211_06359.HermitePoissonAux

/-!
# Optimal Two-Sided Decay for the Hermite Poisson Kernel

This file establishes the sharp two-sided decay estimate for the subordinated Poisson-like kernel
associated with the Hermite-type operator `L = -Δ + ‖x‖² + m` (`m ≥ -d`) on `ℝ^d`:
for `σ > 0`, `t > 0`, and `x ∈ ℝ^d`, there exist constants `0 < c₁ ≤ c₂` (depending on
`d, m, σ, t, x`) such that for every `y ∈ ℝ^d`,
`s ↦ exp(-(t² / (4 s))) h_s(x, y) / s^(1 + σ)` is integrable on `(0, ∞)` and its integral is
comparable to `hermiteWeight d m σ y`.

The proof splits the transformed integral in `u = tanh s ∈ (0, 1)` into `(0, 1 / 2)` and
`(1 / 2, 1)` (changed to `r = 1 - u ∈ (0, 1 / 2)`), treats bounded `‖y‖ ≤ M` by uniform
compactness bounds, and handles large `‖y‖ > M` via the super-Gaussian decay on `(0, 1 / 2)`
and the model integral estimates `hermiteJ_lower` and `hermiteJ_upper` on `r ∈ (0, 1 / 2)`.

## Main declarations

* `Papers.«arxiv-2211.06359».exists_bounds_hermitePoissonIntegral`: integrability and two-sided
  optimal
  decay of the Hermite Poisson-like kernel in terms of `hermiteWeight`.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  * `\label{L1}` / `\eqref{pk1}` — `Papers.«arxiv-2211.06359».exists_bounds_hermitePoissonIntegral`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set

/-! ### Part 1: Pointwise bounds and integrability in `u = tanh s` -/

section PoissonHelpers

private lemma hermitePoissonUIntegrand_nonneg {d : ℕ} {m σ t : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ hermitePoissonUIntegrand d m σ t x y u := by
  rw [hermitePoissonUIntegrand_def]
  have hu0 : 0 < u := hu.1
  have h1mu : 0 < 1 - u := by linarith [hu.2]
  have h1pu : 0 < 1 + u := by linarith
  have hart : 0 < hermiteArtanh u := hermiteArtanh_pos hu0 hu.2
  positivity

private lemma hermitePoissonU_pt_le_Ioo_half {d : ℕ} {m σ t : ℝ} (hσ0 : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    hermitePoissonUIntegrand d m σ t x y u ≤
      (max 1 ((1 / 2 : ℝ) ^ ((m + (d : ℝ)) / 2 - 1)) *
        max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
        (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ))) *
        Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) := by
  set α : ℝ := (m + (d : ℝ)) / 2
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := by linarith [hu.2]
  have hart_pos : 0 < hermiteArtanh u := hermiteArtanh_pos hu0 hu1
  have hart_ge : u ≤ hermiteArtanh u := hermiteArtanh_ge_self hu0 hu1
  have hart_le : hermiteArtanh u ≤ 2 * u := hermiteArtanh_le_two_mul_of_le_half hu0 hu.2.le
  have hexp_t : Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) ≤ Real.exp (-(t ^ 2 / (8 * u))) := by
    refine Real.exp_le_exp.mpr ?_
    have : t ^ 2 / (8 * u) ≤ t ^ 2 / (4 * hermiteArtanh u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith
  have h1mu_le : (1 - u) ^ (α - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (α - 1)) := by
    by_cases hα1 : 1 ≤ α
    · exact (Real.rpow_le_one (by linarith) (by linarith) (by linarith)).trans (le_max_left _ _)
    · push Not at hα1
      exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) (by linarith)).trans
        (le_max_right _ _)
  have h1pu_le : ((1 + u) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ ≤
      max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) := by
    rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + u)]
    by_cases hmd : 0 ≤ -((m - (d : ℝ)) / 2 + 1)
    · exact (Real.rpow_le_rpow (by linarith) (by linarith [hu.2]) hmd).trans (le_max_right _ _)
    · push Not at hmd
      exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
        (le_max_left _ _)
  have hart_pow : ((hermiteArtanh u) ^ (1 + σ))⁻¹ ≤ u ^ (-(1 + σ)) := by
    rw [← Real.rpow_neg hart_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hu0 hart_ge (by linarith)
  have h4π_eq : ((4 * Real.pi * u) ^ ((d : ℝ) / 2))⁻¹ =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hu0.le, mul_inv, neg_div, Real.rpow_neg (by positivity),
      Real.rpow_neg hu0.le]
  have hu_pow_eq : u ^ (-(d : ℝ) / 2) * u ^ (-(1 + σ)) = u ^ (-(d : ℝ) / 2 - (1 + σ)) := by
    rw [← Real.rpow_add hu0]; congr 1
  have hart_inv_nn : 0 ≤ ((hermiteArtanh u) ^ (1 + σ))⁻¹ := by positivity
  rw [hermitePoissonUIntegrand_def]
  calc Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) *
          ((1 - u) ^ (α - 1) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1)) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
          ((4 * Real.pi * u) ^ ((d : ℝ) / 2) * (hermiteArtanh u) ^ (1 + σ))
      = Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) * (1 - u) ^ (α - 1) *
          ((1 + u) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ *
          ((4 * Real.pi * u) ^ ((d : ℝ) / 2))⁻¹ * ((hermiteArtanh u) ^ (1 + σ))⁻¹ *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) := by ring
    _ ≤ Real.exp (-(t ^ 2 / (8 * u))) * max 1 ((1 / 2 : ℝ) ^ (α - 1)) *
          max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
          ((4 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2)) * u ^ (-(1 + σ)) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) := by
        rw [h4π_eq]; gcongr
    _ = (max 1 ((1 / 2 : ℝ) ^ (α - 1)) * max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
          (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ))) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) := by
        rw [← hu_pow_eq]; ring

private lemma hermitePoissonU_one_sub_pt_bounds {d : ℕ} {m σ t : ℝ} (hσ0 : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (min 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) * Real.exp (-(t ^ 2 / (2 * Real.log 2))) *
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(5 * ‖x‖ ^ 2))) *
        Real.exp (-(‖y‖ ^ 2 / 2)) *
        (r ^ ((m + (d : ℝ)) / 2 - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
          Real.exp (-(‖y‖ ^ 2) * r ^ 2)) ≤
      hermitePoissonUIntegrand d m σ t x y (1 - r) ∧
    hermitePoissonUIntegrand d m σ t x y (1 - r) ≤
      (max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (2 : ℝ) ^ (1 + σ) * Real.exp (8 * ‖x‖ ^ 2)) *
        Real.exp (-(‖y‖ ^ 2 / 2)) *
        (r ^ ((m + (d : ℝ)) / 2 - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
          Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2)) := by
  set α : ℝ := (m + (d : ℝ)) / 2
  have hr0 : 0 < r := hr.1
  have h1mr_lo : 1 / 2 < 1 - r := by linarith [hr.2]
  have h1mr_hi : 1 - r < 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hart_lo : (1 / 2 : ℝ) * Real.log r⁻¹ ≤ hermiteArtanh (1 - r) :=
    half_log_inv_le_hermiteArtanh hr0 hr.2.le
  have hart_hi : hermiteArtanh (1 - r) ≤ Real.log r⁻¹ :=
    hermiteArtanh_le_log_inv hr0 hr.2.le
  have hlog_ge : Real.log 2 ≤ Real.log r⁻¹ := by
    refine Real.log_le_log (by norm_num) ?_
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hr0 hr.2.le
  have hlog_r_pos : 0 < Real.log r⁻¹ := lt_of_lt_of_le hlog2_pos hlog_ge
  have hart_pos : 0 < hermiteArtanh (1 - r) := lt_of_lt_of_le (by positivity) hart_lo
  have hexp_t_lo : Real.exp (-(t ^ 2 / (2 * Real.log 2))) ≤
      Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 - r)))) := by
    refine Real.exp_le_exp.mpr ?_
    have : t ^ 2 / (4 * hermiteArtanh (1 - r)) ≤ t ^ 2 / (2 * Real.log 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith
  have hexp_t_hi : Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 - r)))) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ t ^ 2 / (4 * hermiteArtanh (1 - r)) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hq := hermitePoisson_quad_diff_bounds x y hr0 hr.2.le
  have hexp_q_lo : Real.exp (-(5 * ‖x‖ ^ 2)) * Real.exp (-(‖y‖ ^ 2 / 2)) *
      Real.exp (-(‖y‖ ^ 2) * r ^ 2) ≤
      Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hq.2])
  have hexp_q_hi : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2)) ≤
      Real.exp (8 * ‖x‖ ^ 2) * Real.exp (-(‖y‖ ^ 2 / 2)) *
        Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hq.1])
  have h1pu_lo : min 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) ≤
      ((1 + (1 - r)) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ := by
    rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + (1 - r))]
    by_cases hmd : 0 ≤ -((m - (d : ℝ)) / 2 + 1)
    · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith) hmd)
    · push Not at hmd
      exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hmd.le)
  have h1pu_hi : ((1 + (1 - r)) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ ≤
      max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) := by
    rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + (1 - r))]
    by_cases hmd : 0 ≤ -((m - (d : ℝ)) / 2 + 1)
    · exact (Real.rpow_le_rpow (by linarith) (by linarith) hmd).trans (le_max_right _ _)
    · push Not at hmd
      exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hmd.le).trans (le_max_left _ _)
  have h4π_lo : (4 * Real.pi) ^ (-(d : ℝ) / 2) ≤ ((4 * Real.pi * (1 - r)) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (1 - r)), neg_div]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (neg_nonpos.mpr (by positivity))
  have h4π_hi : ((4 * Real.pi * (1 - r)) ^ ((d : ℝ) / 2))⁻¹ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (1 - r)), neg_div]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (neg_nonpos.mpr (by positivity))
  have hart_lo_pow : (Real.log r⁻¹) ^ (-(1 + σ)) ≤ ((hermiteArtanh (1 - r)) ^ (1 + σ))⁻¹ := by
    rw [← Real.rpow_neg hart_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hart_pos hart_hi (by linarith)
  have hart_hi_pow : ((hermiteArtanh (1 - r)) ^ (1 + σ))⁻¹ ≤
      (2 : ℝ) ^ (1 + σ) * (Real.log r⁻¹) ^ (-(1 + σ)) := by
    rw [← Real.rpow_neg hart_pos.le]
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hart_lo (by linarith : -(1 + σ) ≤ 0)
    have hhalf : (1 / 2 : ℝ) ^ (-(1 + σ)) = (2 : ℝ) ^ (1 + σ) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [Real.mul_rpow (by norm_num) hlog_r_pos.le, hhalf] at hp
    exact hp
  have hart_inv_nn : 0 ≤ ((hermiteArtanh (1 - r)) ^ (1 + σ))⁻¹ := by positivity
  rw [hermitePoissonUIntegrand_def, show 1 - (1 - r) = r by ring]
  constructor
  · calc (min 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
            Real.exp (-(t ^ 2 / (2 * Real.log 2))) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-(5 * ‖x‖ ^ 2))) * Real.exp (-(‖y‖ ^ 2 / 2)) *
            (r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(‖y‖ ^ 2) * r ^ 2))
        = Real.exp (-(t ^ 2 / (2 * Real.log 2))) * r ^ (α - 1) *
            min 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
            (Real.exp (-(5 * ‖x‖ ^ 2)) * Real.exp (-(‖y‖ ^ 2 / 2)) *
              Real.exp (-(‖y‖ ^ 2) * r ^ 2)) *
            (4 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.log r⁻¹) ^ (-(1 + σ)) := by ring
      _ ≤ Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 - r)))) * r ^ (α - 1) *
            ((1 + (1 - r)) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2)) *
            ((4 * Real.pi * (1 - r)) ^ ((d : ℝ) / 2))⁻¹ *
            ((hermiteArtanh (1 - r)) ^ (1 + σ))⁻¹ := by gcongr
      _ = _ := by ring
  · calc Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 - r)))) *
            (r ^ (α - 1) / (1 + (1 - r)) ^ ((m - (d : ℝ)) / 2 + 1)) *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2)) /
            ((4 * Real.pi * (1 - r)) ^ ((d : ℝ) / 2) * (hermiteArtanh (1 - r)) ^ (1 + σ))
        = Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 - r)))) * r ^ (α - 1) *
            ((1 + (1 - r)) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2)) *
            ((4 * Real.pi * (1 - r)) ^ ((d : ℝ) / 2))⁻¹ *
            ((hermiteArtanh (1 - r)) ^ (1 + σ))⁻¹ := by ring
      _ ≤ 1 * r ^ (α - 1) * max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
            (Real.exp (8 * ‖x‖ ^ 2) * Real.exp (-(‖y‖ ^ 2 / 2)) *
              Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2)) *
            (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            ((2 : ℝ) ^ (1 + σ) * (Real.log r⁻¹) ^ (-(1 + σ))) := by gcongr
      _ = (max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (2 : ℝ) ^ (1 + σ) * Real.exp (8 * ‖x‖ ^ 2)) * Real.exp (-(‖y‖ ^ 2 / 2)) *
            (r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
              Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2)) := by ring

private lemma integrableOn_hermitePoissonU_dom (d : ℕ) (m σ : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun u : ℝ ↦
        (max 1 ((1 / 2 : ℝ) ^ ((m + (d : ℝ)) / 2 - 1)) *
          max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
          (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ))))
      (Set.Ioo 0 (1 / 2)) volume :=
  ((exp_neg_inv_mul_rpow_integrableOn (b := t ^ 2 / 8) (p := -(d : ℝ) / 2 - (1 + σ))
    (by positivity)).congr_fun
    (fun u _ ↦ by rw [show t ^ 2 / 8 / u = t ^ 2 / (8 * u) by ring]) measurableSet_Ioo).const_mul _

private lemma integrableOn_hermitePoissonU {d : ℕ} {m σ t : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ioo 0 1) volume := by
  have hα : 0 ≤ (m + (d : ℝ)) / 2 := div_nonneg (by linarith) (by norm_num)
  set C_u_hi : ℝ := max 1 ((1 / 2 : ℝ) ^ ((m + (d : ℝ)) / 2 - 1)) *
      max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) * (4 * Real.pi) ^ (-(d : ℝ) / 2)
  set C_r_hi : ℝ := max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (1 + σ) * Real.exp (8 * ‖x‖ ^ 2)
  have hu_dom_int := integrableOn_hermitePoissonU_dom d m σ ht
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (1 / 2) ∪ Set.Ico (1 / 2) 1 := by
    ext u; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hu; by_cases h : u < 1 / 2 <;> [left; right] <;> constructor <;> linarith
    · rintro (hu | hu) <;> constructor <;> linarith [hu.1, hu.2]
  have hmeas_u : AEStronglyMeasurable (hermitePoissonUIntegrand d m σ t x y)
      (volume.restrict (Set.Ioo 0 1)) :=
    (measurable_hermitePoissonUIntegrand d m σ t x y).aestronglyMeasurable
  have hint1 : IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ioo 0 (1 / 2)) volume := by
    refine hu_dom_int.mono' (hmeas_u.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_))
    rw [Real.norm_of_nonneg (hermitePoissonUIntegrand_nonneg x y ⟨hu.1, by linarith [hu.2]⟩)]
    have hexp1 : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hu0 : 0 < u := hu.1
      have hnn : 0 ≤ ‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2 := by positivity
      linarith
    have hu0 : 0 < u := hu.1
    have hpre_nn : 0 ≤ C_u_hi * (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ))) := by
      positivity
    exact (hermitePoissonU_pt_le_Ioo_half hσ0 x y hu).trans (mul_le_of_le_one_right hpre_nn hexp1)
  have hint2 : IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ico (1 / 2) 1) volume := by
    rw [integrableOn_Ico_iff_integrableOn_Ioo, hermitePoisson_one_sub_subst.1]
    have hdom := (integrableOn_hermiteJ hα hσ0
      (by positivity : 0 ≤ (1 / 8 : ℝ) * ‖y‖ ^ 2)).const_mul (C_r_hi * Real.exp (-(‖y‖ ^ 2 / 2)))
    refine hdom.mono' (((measurable_hermitePoissonUIntegrand d m σ t x y).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun r hr ↦ ?_))
    rw [Real.norm_of_nonneg (hermitePoissonUIntegrand_nonneg x y
      ⟨by linarith [hr.2], by linarith [hr.1]⟩)]
    exact (hermitePoissonU_one_sub_pt_bounds hσ0 x y hr).2
  rw [hsplit]
  exact hint1.union hint2

private lemma hermitePoisson_integral_split {d : ℕ} {m σ t : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
        (fun s ↦ Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ))
        (Set.Ioi 0) volume ∧
      (∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ)) =
        (∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u) +
        (∫ r in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y (1 - r)) := by
  have hyu := integrableOn_hermitePoissonU hm hσ0 ht x y
  have hcongr_int : IntegrableOn (fun s ↦ (1 - Real.tanh s ^ 2) *
      hermitePoissonUIntegrand d m σ t x y (Real.tanh s)) (Set.Ioi 0) volume ↔
      IntegrableOn (fun s ↦ Real.exp (-(t ^ 2 / (4 * s))) *
        hermiteHeatKernel d m s x y / s ^ (1 + σ)) (Set.Ioi 0) volume :=
    integrableOn_congr_fun (fun s hs ↦ (hermitePoisson_s_eq_u d m σ t x y hs).symm)
      measurableSet_Ioi
  refine ⟨hcongr_int.mp (integrableOn_tanh_subst.mpr hyu), ?_⟩
  have hcongr : ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ) =
      ∫ s in Set.Ioi (0 : ℝ), (1 - Real.tanh s ^ 2) *
        hermitePoissonUIntegrand d m σ t x y (Real.tanh s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hermitePoisson_s_eq_u d m σ t x y hs
  rw [hcongr, integral_tanh_subst]
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (1 / 2) ∪ Set.Ico (1 / 2) 1 := by
    ext u; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hu; by_cases h : u < 1 / 2 <;> [left; right] <;> constructor <;> linarith
    · rintro (hu | hu) <;> constructor <;> linarith [hu.1, hu.2]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  have hico_sub : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 1 := Set.Ico_subset_Ioo_left (by norm_num)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico
    (hyu.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
    (hyu.mono_set hico_sub),
    integral_Ico_eq_integral_Ioo, hermitePoisson_one_sub_subst.2]

/-! ### Part 2: Compactness bounds on `‖y‖ ≤ M` and large-`‖y‖` bounds -/

private lemma hermiteWeight_bounds_on_ball {d : ℕ} {m σ M : ℝ} (hσ0 : 0 < σ) (hM : 0 ≤ M) :
    ∃ c_w_lo > 0, ∃ C_w_hi > 0, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ M →
      c_w_lo ≤ hermiteWeight d m σ y ∧ hermiteWeight d m σ y ≤ C_w_hi := by
  have hlogM_pos : 0 < Real.log (Real.exp 1 + M) := by
    have he : Real.exp 1 ≤ Real.exp 1 + M := by linarith
    have h1 : 1 ≤ Real.log (Real.exp 1 + M) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    linarith
  set c_w_lo : ℝ := Real.exp (-(M ^ 2 / 2)) /
    (max 1 ((1 + M) ^ (((d : ℝ) + m) / 2)) * max 1 ((Real.log (Real.exp 1 + M)) ^ (1 + σ)) *
      max 1 ((Real.log (Real.exp 1 + M)) ^ σ))
  set C_w_hi : ℝ := max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) *
    max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) *
    max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ))
  refine ⟨c_w_lo, by positivity, C_w_hi, by positivity, fun y hyM ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + ‖y‖) := one_le_log_exp_add_norm y
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖y‖) := lt_of_lt_of_le zero_lt_one hlog1
  have hlog_le : Real.log (Real.exp 1 + ‖y‖) ≤ Real.log (Real.exp 1 + M) :=
    Real.log_le_log (by positivity) (by linarith)
  have hexp_lo : Real.exp (-(M ^ 2 / 2)) ≤ Real.exp (-(‖y‖ ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg y])
  have hexp_hi : Real.exp (-(‖y‖ ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  have h1y_lo : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have h1y_hi : 1 + ‖y‖ ≤ 1 + M := by linarith
  have hp1 : (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) ≤ max 1 ((1 + M) ^ (((d : ℝ) + m) / 2)) := by
    by_cases he : 0 ≤ ((d : ℝ) + m) / 2
    · exact (Real.rpow_le_rpow (by positivity) h1y_hi he).trans (le_max_right _ _)
    · push Not at he
      exact (Real.rpow_le_one_of_one_le_of_nonpos h1y_lo he.le).trans (le_max_left _ _)
  have hp2 : (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) ≤
      max 1 ((Real.log (Real.exp 1 + M)) ^ (1 + σ)) :=
    (Real.rpow_le_rpow hlog_pos.le hlog_le (by positivity)).trans (le_max_right _ _)
  have hp3 : (Real.log (Real.exp 1 + ‖y‖)) ^ σ ≤
      max 1 ((Real.log (Real.exp 1 + M)) ^ σ) :=
    (Real.rpow_le_rpow hlog_pos.le hlog_le hσ0.le).trans (le_max_right _ _)
  have hi1 : ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2))⁻¹ ≤
      max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) := by
    rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖)]
    by_cases he : 0 ≤ -(((d : ℝ) + m) / 2)
    · exact (Real.rpow_le_rpow (by positivity) h1y_hi he).trans (le_max_right _ _)
    · push Not at he
      exact (Real.rpow_le_one_of_one_le_of_nonpos h1y_lo he.le).trans (le_max_left _ _)
  have hi2 : ((Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))⁻¹ ≤
      max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) := by
    rw [← Real.rpow_neg hlog_pos.le]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)).trans (le_max_left _ _)
  have hi3 : ((Real.log (Real.exp 1 + ‖y‖)) ^ σ)⁻¹ ≤
      max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) := by
    rw [← Real.rpow_neg hlog_pos.le]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)).trans (le_max_left _ _)
  rw [hermiteWeight_def]
  split_ifs
  · constructor
    · have hden_le : (Real.log (Real.exp 1 + ‖y‖)) ^ σ ≤
          max 1 ((1 + M) ^ (((d : ℝ) + m) / 2)) *
            max 1 ((Real.log (Real.exp 1 + M)) ^ (1 + σ)) *
            max 1 ((Real.log (Real.exp 1 + M)) ^ σ) := by
        have ha : 1 ≤ max 1 ((1 + M) ^ (((d : ℝ) + m) / 2)) := le_max_left _ _
        have hb : 1 ≤ max 1 ((Real.log (Real.exp 1 + M)) ^ (1 + σ)) := le_max_left _ _
        calc (Real.log (Real.exp 1 + ‖y‖)) ^ σ
            = 1 * 1 * (Real.log (Real.exp 1 + ‖y‖)) ^ σ := by ring
          _ ≤ _ := by gcongr
      have hinv_ge := inv_anti₀ (Real.rpow_pos_of_pos hlog_pos σ) hden_le
      rw [div_eq_mul_inv]; simp only [c_w_lo]; rw [div_eq_mul_inv]; gcongr
    · rw [div_eq_mul_inv]; simp only [C_w_hi]
      have ha : 1 ≤ max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) := le_max_left _ _
      have hb : 1 ≤ max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) := le_max_left _ _
      calc Real.exp (-(‖y‖ ^ 2 / 2)) * ((Real.log (Real.exp 1 + ‖y‖)) ^ σ)⁻¹
          ≤ 1 * max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) := by gcongr
        _ = 1 * 1 * max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) := by ring
        _ ≤ max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) *
              max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) *
              max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) := by
            have hnn : 0 ≤ max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) :=
              le_trans zero_le_one (le_max_left _ _)
            gcongr
  · constructor
    · have hden_le : (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) ≤
          max 1 ((1 + M) ^ (((d : ℝ) + m) / 2)) *
            max 1 ((Real.log (Real.exp 1 + M)) ^ (1 + σ)) *
            max 1 ((Real.log (Real.exp 1 + M)) ^ σ) := by
        have hc : 1 ≤ max 1 ((Real.log (Real.exp 1 + M)) ^ σ) := le_max_left _ _
        calc (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ)
            = (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) * 1 := by
              ring
          _ ≤ _ := by gcongr
      have hden_pos : 0 < (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
          (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) := by positivity
      have hinv_ge := inv_anti₀ hden_pos hden_le
      simp only [c_w_lo]
      rw [div_eq_mul_inv (Real.exp _), div_eq_mul_inv (Real.exp _)]
      gcongr
    · rw [div_eq_mul_inv, mul_inv]; simp only [C_w_hi]
      have hc : 1 ≤ max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) := le_max_left _ _
      have hnn_ab : 0 ≤ max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) *
          max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) :=
        mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
      calc Real.exp (-(‖y‖ ^ 2 / 2)) *
              (((1 + ‖y‖) ^ (((d : ℝ) + m) / 2))⁻¹ * ((Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))⁻¹)
          ≤ 1 * (max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) *
              max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ)))) := by gcongr
        _ = max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) *
              max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) * 1 := by ring
        _ ≤ max 1 ((1 + M) ^ (-(((d : ℝ) + m) / 2))) *
              max 1 ((Real.log (Real.exp 1 + M)) ^ (-(1 + σ))) *
              max 1 ((Real.log (Real.exp 1 + M)) ^ (-σ)) := by gcongr

private lemma hermitePoissonU_lower_on_ball {d : ℕ} {m σ t M : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c_small > 0, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ M →
      c_small ≤ ∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u := by
  set α : ℝ := (m + (d : ℝ)) / 2
  set c_small : ℝ := (1 / 4 : ℝ) *
    (Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 / 4)))) * min 1 ((1 / 2 : ℝ) ^ (α - 1)) *
      min 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
      Real.exp (-(1 / 4) * ((‖x‖ + M) ^ 2 / (1 / 4) + (1 / 2) * (‖x‖ + M) ^ 2)) *
      ((4 * Real.pi * (1 / 2)) ^ ((d : ℝ) / 2))⁻¹ * ((hermiteArtanh (1 / 2)) ^ (1 + σ))⁻¹)
  have hart4_pos : 0 < hermiteArtanh (1 / 4) := hermiteArtanh_pos (by norm_num) (by norm_num)
  have hart2_pos : 0 < hermiteArtanh (1 / 2) := hermiteArtanh_pos (by norm_num) (by norm_num)
  refine ⟨c_small, by positivity, fun y hyM ↦ ?_⟩
  have hyu : IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ioo 0 (1 / 2)) volume :=
    (integrableOn_hermitePoissonU hm hσ0 ht x y).mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
  have hsub : ∫ u in Set.Ioo (1 / 4) (1 / 2), hermitePoissonUIntegrand d m σ t x y u ≤
      ∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u := by
    refine setIntegral_mono_set hyu ?_ (Set.Ioo_subset_Ioo_left (by norm_num)).eventuallySubset
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      hermitePoissonUIntegrand_nonneg x y ⟨hu.1, by linarith [hu.2]⟩
  have hpt : ∀ u ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      (Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 / 4)))) * min 1 ((1 / 2 : ℝ) ^ (α - 1)) *
        min 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
        Real.exp (-(1 / 4) * ((‖x‖ + M) ^ 2 / (1 / 4) + (1 / 2) * (‖x‖ + M) ^ 2)) *
        ((4 * Real.pi * (1 / 2)) ^ ((d : ℝ) / 2))⁻¹ * ((hermiteArtanh (1 / 2)) ^ (1 + σ))⁻¹) ≤
      hermitePoissonUIntegrand d m σ t x y u := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : u < 1 := by linarith [hu.2]
    have hart_u_pos : 0 < hermiteArtanh u := hermiteArtanh_pos hu0 hu1
    have hart_mono : hermiteArtanh (1 / 4) ≤ hermiteArtanh u ∧
        hermiteArtanh u ≤ hermiteArtanh (1 / 2) := by
      have h1 : (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) ≤ (1 + u) / (1 - u) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [hu.2])]; nlinarith [hu.1]
      have h2 : (1 + u) / (1 - u) ≤ (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) := by
        rw [div_le_div_iff₀ (by linarith [hu.2]) (by norm_num)]; nlinarith [hu.2]
      rw [hermiteArtanh_def, hermiteArtanh_def, hermiteArtanh_def]
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h1) (by norm_num),
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (by linarith) (by linarith)) h2)
          (by norm_num)⟩
    have hexp_t : Real.exp (-(t ^ 2 / (4 * hermiteArtanh (1 / 4)))) ≤
        Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : 4 * hermiteArtanh (1 / 4) ≤ 4 * hermiteArtanh u := by linarith [hart_mono.1]
      have := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) h4
      linarith
    have h1mu : min 1 ((1 / 2 : ℝ) ^ (α - 1)) ≤ (1 - u) ^ (α - 1) := by
      by_cases hα1 : 1 ≤ α
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow (by norm_num) (by linarith [hu.2]) (by linarith))
      · push Not at hα1
        exact (min_le_left _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hu.2]) (by linarith)
            (by linarith))
    have h1pu : min 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) ≤
        ((1 + u) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ := by
      rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + u)]
      by_cases hmd : 0 ≤ -((m - (d : ℝ)) / 2 + 1)
      · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith) hmd)
      · push Not at hmd
        exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.2]) hmd.le)
    have hnorm_sub : ‖x - y‖ ≤ ‖x‖ + M := (norm_sub_le x y).trans (by linarith)
    have hnorm_add : ‖x + y‖ ≤ ‖x‖ + M := (norm_add_le x y).trans (by linarith)
    have hexp_q : Real.exp (-(1 / 4) * ((‖x‖ + M) ^ 2 / (1 / 4) + (1 / 2) * (‖x‖ + M) ^ 2)) ≤
        Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq1 : ‖x - y‖ ^ 2 ≤ (‖x‖ + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2
      have hsq2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_add 2
      have hdiv1 : ‖x - y‖ ^ 2 / u ≤ (‖x‖ + M) ^ 2 / (1 / 4) := by
        calc ‖x - y‖ ^ 2 / u ≤ (‖x‖ + M) ^ 2 / u := div_le_div_of_nonneg_right hsq1 hu0.le
          _ ≤ (‖x‖ + M) ^ 2 / (1 / 4) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hu.1.le
      have hmul2 : u * ‖x + y‖ ^ 2 ≤ (1 / 2) * (‖x‖ + M) ^ 2 :=
        mul_le_mul hu.2.le hsq2 (sq_nonneg _) (by norm_num)
      linarith
    have h4π : ((4 * Real.pi * (1 / 2)) ^ ((d : ℝ) / 2))⁻¹ ≤
        ((4 * Real.pi * u) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (1 / 2)),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * u)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, hu.2])
        (neg_nonpos.mpr (by positivity))
    have hart_pow : ((hermiteArtanh (1 / 2)) ^ (1 + σ))⁻¹ ≤ ((hermiteArtanh u) ^ (1 + σ))⁻¹ := by
      rw [← Real.rpow_neg hart2_pos.le, ← Real.rpow_neg hart_u_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hart_u_pos hart_mono.2 (by linarith)
    rw [hermitePoissonUIntegrand_def]
    calc _ ≤ Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) * (1 - u) ^ (α - 1) *
            ((1 + u) ^ ((m - (d : ℝ)) / 2 + 1))⁻¹ *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) *
            ((4 * Real.pi * u) ^ ((d : ℝ) / 2))⁻¹ * ((hermiteArtanh u) ^ (1 + σ))⁻¹ := by gcongr
      _ = _ := by ring
  have hconst_int := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (hyu.mono_set (Set.Ioo_subset_Ioo (by norm_num) (by norm_num))) measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num),
    show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at hconst_int
  exact hconst_int.trans hsub

private lemma hermitePoisson_far_u_upper {d : ℕ} {m σ t : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ I_u ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d), 10 * ‖x‖ ≤ ‖y‖ →
      ∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u ≤
        I_u * Real.exp (-(1 / 2 + 1 / 160) * ‖y‖ ^ 2) := by
  set C_u_hi : ℝ := max 1 ((1 / 2 : ℝ) ^ ((m + (d : ℝ)) / 2 - 1)) *
      max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) * (4 * Real.pi) ^ (-(d : ℝ) / 2)
  have hu_dom_int := integrableOn_hermitePoissonU_dom d m σ ht
  set I_u : ℝ := ∫ u in Set.Ioo 0 (1 / 2),
    C_u_hi * (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ)))
  have hI_u_nn : 0 ≤ I_u := setIntegral_nonneg measurableSet_Ioo fun u hu ↦ by
    have hu0 : 0 ≤ u := hu.1.le; positivity
  refine ⟨I_u, hI_u_nn, fun y hyx10 ↦ ?_⟩
  have hxy_lb : (9 / 10 : ℝ) * ‖y‖ ≤ ‖x - y‖ := by
    have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x; rw [norm_sub_rev] at h1; linarith
  have hxy_add_lb : (9 / 10 : ℝ) * ‖y‖ ≤ ‖x + y‖ := by
    have h1 : ‖y‖ - ‖-x‖ ≤ ‖y - -x‖ := norm_sub_norm_le y (-x)
    rw [norm_neg, sub_neg_eq_add, add_comm] at h1; linarith
  have hyu : IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ioo 0 (1 / 2)) volume :=
    (integrableOn_hermitePoissonU hm hσ0 ht x y).mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
  have hdom := hu_dom_int.mul_const (Real.exp (-(1 / 2 + 1 / 160) * ‖y‖ ^ 2))
  have hle := setIntegral_mono_on hyu hdom measurableSet_Ioo fun u hu ↦ by
    have hu0 : 0 < u := hu.1
    have hu_52 : (5 / 2 : ℝ) ≤ u + u⁻¹ := by
      have h2u : 2 ≤ u⁻¹ := by
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hu0 hu.2.le
      have hmul : 0 ≤ (1 / 2 - u) * (u⁻¹ - 2) := mul_nonneg (by linarith [hu.2]) (by linarith)
      have hprod : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
      linarith
    have h910_sub : (81 / 100 : ℝ) * ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hxy_lb; linarith
    have h910_add : (81 / 100 : ℝ) * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hxy_add_lb; linarith
    have hexp_decay : (1 / 2 + 1 / 160 : ℝ) * ‖y‖ ^ 2 ≤
        (1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2) := by
      have ha1 : (81 / 100 : ℝ) * ‖y‖ ^ 2 * u⁻¹ ≤ ‖x - y‖ ^ 2 / u := by
        rw [div_eq_mul_inv (‖x - y‖ ^ 2)]; gcongr
      have ha2 : u * ((81 / 100 : ℝ) * ‖y‖ ^ 2) ≤ u * ‖x + y‖ ^ 2 := by gcongr
      have ha3 : (81 / 100 : ℝ) * ‖y‖ ^ 2 * (5 / 2) ≤
          (81 / 100 : ℝ) * ‖y‖ ^ 2 * (u + u⁻¹) := by gcongr
      have ha4 : (1 / 2 + 1 / 160 : ℝ) * ‖y‖ ^ 2 ≤
          (1 / 4) * ((81 / 100 : ℝ) * ‖y‖ ^ 2 * (5 / 2)) := by
        have : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _; linarith
      linarith
    have hexp_le : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) ≤
        Real.exp (-(1 / 2 + 1 / 160) * ‖y‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hpre_nn : 0 ≤ C_u_hi * (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ))) := by
      positivity
    exact (hermitePoissonU_pt_le_Ioo_half hσ0 x y hu).trans
      (mul_le_mul_of_nonneg_left hexp_le hpre_nn)
  rwa [integral_mul_const] at hle

private lemma hermitePoisson_ball_upper {d : ℕ} {m σ t : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C_small > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      (∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u) +
      (∫ r in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y (1 - r)) ≤ C_small := by
  have hα : 0 ≤ (m + (d : ℝ)) / 2 := div_nonneg (by linarith) (by norm_num)
  set C_u_hi : ℝ := max 1 ((1 / 2 : ℝ) ^ ((m + (d : ℝ)) / 2 - 1)) *
      max 1 ((3 / 2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) * (4 * Real.pi) ^ (-(d : ℝ) / 2)
  set C_r_hi : ℝ := max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (1 + σ) * Real.exp (8 * ‖x‖ ^ 2)
  have hu_dom_int := integrableOn_hermitePoissonU_dom d m σ ht
  set I_u1 : ℝ := ∫ u in Set.Ioo 0 (1 / 2),
    C_u_hi * (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ)))
  set I_r0 : ℝ := ∫ r in Set.Ioo 0 (1 / 2),
    r ^ ((m + (d : ℝ)) / 2 - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
      Real.exp (-((1 / 8 : ℝ) * 0 ^ 2) * r ^ 2)
  have hI_u1_nn : 0 ≤ I_u1 := setIntegral_nonneg measurableSet_Ioo fun u hu ↦ by
    have hu0 : 0 ≤ u := hu.1.le; positivity
  have hI_r0_nn : 0 ≤ I_r0 := setIntegral_nonneg measurableSet_Ioo fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hlog : 0 < Real.log r⁻¹ := Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2])
    positivity
  refine ⟨I_u1 + C_r_hi * I_r0 + 1, by positivity, fun y ↦ ?_⟩
  have h1 : ∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u ≤ I_u1 := by
    have hyu : IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ioo 0 (1 / 2)) volume :=
      (integrableOn_hermitePoissonU hm hσ0 ht x y).mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
    refine setIntegral_mono_on hyu hu_dom_int measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hexp1 : Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hnn : 0 ≤ ‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2 := by positivity
      linarith
    have hpre_nn : 0 ≤ C_u_hi * (Real.exp (-(t ^ 2 / (8 * u))) * u ^ (-(d : ℝ) / 2 - (1 + σ))) := by
      positivity
    exact (hermitePoissonU_pt_le_Ioo_half hσ0 x y hu).trans (mul_le_of_le_one_right hpre_nn hexp1)
  have h2 : ∫ r in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y (1 - r) ≤
      C_r_hi * I_r0 := by
    have hr_int : IntegrableOn (hermitePoissonUIntegrand d m σ t x y) (Set.Ioo (1 / 2) 1) volume :=
      (integrableOn_hermitePoissonU hm hσ0 ht x y).mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
    rw [hermitePoisson_one_sub_subst.1] at hr_int
    have hdom := (integrableOn_hermiteJ hα hσ0 (by norm_num : 0 ≤ (1 / 8 : ℝ) * 0 ^ 2)).const_mul
      C_r_hi
    have hle := setIntegral_mono_on hr_int hdom measurableSet_Ioo fun r hr ↦ by
      have hexp_y1 : Real.exp (-(‖y‖ ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
      have hexp_y2 : Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2) ≤
          Real.exp (-((1 / 8 : ℝ) * 0 ^ 2) * r ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖, sq_nonneg r])
      have hlog : 0 < Real.log r⁻¹ := Real.log_pos (by rw [one_lt_inv₀ hr.1]; linarith [hr.2])
      have hpos : 0 ≤ r ^ ((m + (d : ℝ)) / 2 - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) :=
        mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hlog.le _)
      calc hermitePoissonUIntegrand d m σ t x y (1 - r)
          ≤ C_r_hi * Real.exp (-(‖y‖ ^ 2 / 2)) *
              (r ^ ((m + (d : ℝ)) / 2 - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
                Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2)) :=
            (hermitePoissonU_one_sub_pt_bounds hσ0 x y hr).2
        _ ≤ C_r_hi * 1 *
              (r ^ ((m + (d : ℝ)) / 2 - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
                Real.exp (-((1 / 8 : ℝ) * 0 ^ 2) * r ^ 2)) := by gcongr
        _ = _ := by ring
    rwa [integral_const_mul] at hle
  linarith

private lemma hermiteWeight_eq_if_alpha {d : ℕ} (m σ K : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (if (m + (d : ℝ)) / 2 = 0 then K / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
     else K / ((1 + ‖y‖) ^ ((m + (d : ℝ)) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))) *
      Real.exp (-(‖y‖ ^ 2 / 2)) = K * hermiteWeight d m σ y := by
  rw [hermiteWeight_def]
  have hα_eq : ((m + (d : ℝ)) / 2 = 0) ↔ (m = -(d : ℝ)) := by
    constructor <;> intro h <;> linarith
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hα_eq.mp h1) h2
  · exact absurd (hα_eq.mpr h2) h1
  · rw [show (m + (d : ℝ)) / 2 = ((d : ℝ) + m) / 2 by ring]; ring

end PoissonHelpers

/-! ### Part 3: Main two-sided Hermite Poisson kernel estimate -/

section MainTheorem

/-- Two-sided optimal decay of the Hermite Poisson-like kernel:
for `m ≥ -d`, `0 < σ < 1`, `t > 0`, and `x ∈ ℝ^d`, there exist constants `c₁ > 0` and `c₂ > 0`
such that for all `y ∈ ℝ^d`, the function
`s ↦ exp(-(t² / (4 s))) h_s(x, y) / s^(1 + σ)` is integrable on `(0, ∞)` and its integral lies in
`[c₁ * hermiteWeight d m σ y, c₂ * hermiteWeight d m σ y]`. -/
theorem exists_bounds_hermitePoissonIntegral {d : ℕ} {m σ t : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (_hσ1 : σ < 1) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      IntegrableOn
          (fun s ↦ Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ))
          (Set.Ioi 0) volume ∧
      c₁ * hermiteWeight d m σ y ≤
        ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ) ∧
      ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ) ≤
        c₂ * hermiteWeight d m σ y := by
  set α : ℝ := (m + (d : ℝ)) / 2
  have hα : 0 ≤ α := div_nonneg (by linarith) (by norm_num)
  set M : ℝ := max (10 * ‖x‖) 4
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨c_w_lo, hc_w_lo, C_w_hi, hC_w_hi, hw_small⟩ :=
    hermiteWeight_bounds_on_ball (d := d) (m := m) (M := M) hσ0 hM
  obtain ⟨c_small_int, hc_small_int, hsmall_lo⟩ :=
    hermitePoissonU_lower_on_ball (M := M) hm hσ0 ht x
  obtain ⟨C_small_hi, hC_small_hi, hsmall_hi⟩ := hermitePoisson_ball_upper hm hσ0 ht x
  obtain ⟨I_u, hI_u_nn, hfar_u⟩ := hermitePoisson_far_u_upper hm hσ0 ht x
  obtain ⟨K_lo, hK_lo, hJ_lo⟩ := hermiteJ_lower hα hσ0 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨K_hi, hK_hi, hJ_hi⟩ := hermiteJ_upper hα hσ0 (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨C_exp, hC_exp, hExp_w⟩ := exists_exp_neg_le_hermiteWeight (d := d)
    (by norm_num : (0 : ℝ) < 1 / 160) m σ
  set C_r_lo : ℝ := min 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
      Real.exp (-(t ^ 2 / (2 * Real.log 2))) * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      Real.exp (-(5 * ‖x‖ ^ 2))
  set C_r_hi : ℝ := max 1 ((2 : ℝ) ^ (-((m - (d : ℝ)) / 2 + 1))) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (1 + σ) * Real.exp (8 * ‖x‖ ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₁ : ℝ := min (c_small_int / C_w_hi) (C_r_lo * K_lo)
  set c₂ : ℝ := max (C_small_hi / c_w_lo) (I_u * C_exp + C_r_hi * K_hi)
  refine ⟨c₁, by positivity, c₂, by positivity, fun y ↦ ?_⟩
  obtain ⟨hint_y, hsplit_y⟩ := hermitePoisson_integral_split hm hσ0 ht x y
  refine ⟨hint_y, ?_, ?_⟩
  · rw [hsplit_y]
    by_cases hyM : ‖y‖ ≤ M
    · have h1 : 0 ≤ ∫ r in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y (1 - r) :=
        setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          hermitePoissonUIntegrand_nonneg x y ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 := hsmall_lo y hyM
      have hw := (hw_small y hyM).2
      have hc1_le : c₁ ≤ c_small_int / C_w_hi := min_le_left _ _
      have hw_nn : 0 ≤ hermiteWeight d m σ y := hermiteWeight_nonneg d m σ y
      calc c₁ * hermiteWeight d m σ y ≤ (c_small_int / C_w_hi) * C_w_hi := by gcongr
        _ = c_small_int := by field_simp
        _ ≤ _ := by linarith
    · push Not at hyM
      have hY4 : 4 ≤ ‖y‖ := by linarith [le_max_right (10 * ‖x‖) 4]
      have h1 : 0 ≤ ∫ u in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y u :=
        setIntegral_nonneg measurableSet_Ioo fun u hu ↦
          hermitePoissonUIntegrand_nonneg x y ⟨hu.1, by linarith [hu.2]⟩
      have h2 : C_r_lo * Real.exp (-(‖y‖ ^ 2 / 2)) *
          ∫ r in Set.Ioo 0 (1 / 2),
            r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(‖y‖ ^ 2) * r ^ 2) ≤
          ∫ r in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y (1 - r) := by
        rw [← integral_const_mul]
        have hr_int : IntegrableOn (hermitePoissonUIntegrand d m σ t x y)
            (Set.Ioo (1 / 2) 1) volume :=
          (integrableOn_hermitePoissonU hm hσ0 ht x y).mono_set
            (Set.Ioo_subset_Ioo_left (by norm_num))
        rw [hermitePoisson_one_sub_subst.1] at hr_int
        exact setIntegral_mono_on
          ((integrableOn_hermiteJ hα hσ0 (sq_nonneg ‖y‖)).const_mul _) hr_int measurableSet_Ioo
          fun r hr ↦ (hermitePoissonU_one_sub_pt_bounds hσ0 x y hr).1
      have hJ : (if α = 0 then K_lo / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
          else K_lo / ((1 + ‖y‖) ^ α * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))) ≤
          ∫ r in Set.Ioo 0 (1 / 2),
            r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(‖y‖ ^ 2) * r ^ 2) := by
        simpa [one_mul] using hJ_lo ‖y‖ hY4
      have hW_eq := hermiteWeight_eq_if_alpha m σ K_lo y
      have hc1_le : c₁ ≤ C_r_lo * K_lo := min_le_right _ _
      have hw_nn : 0 ≤ hermiteWeight d m σ y := hermiteWeight_nonneg d m σ y
      calc c₁ * hermiteWeight d m σ y
          ≤ (C_r_lo * K_lo) * hermiteWeight d m σ y := by gcongr
        _ = C_r_lo * (K_lo * hermiteWeight d m σ y) := by ring
        _ = C_r_lo * Real.exp (-(‖y‖ ^ 2 / 2)) *
              (if α = 0 then K_lo / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
               else K_lo / ((1 + ‖y‖) ^ α * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))) := by
            rw [← hW_eq]; ring
        _ ≤ C_r_lo * Real.exp (-(‖y‖ ^ 2 / 2)) *
              ∫ r in Set.Ioo 0 (1 / 2),
                r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(‖y‖ ^ 2) * r ^ 2) := by
            gcongr
        _ ≤ _ := by linarith
  · rw [hsplit_y]
    by_cases hyM : ‖y‖ ≤ M
    · have hw := (hw_small y hyM).1
      have hc2_ge : C_small_hi / c_w_lo ≤ c₂ := le_max_left _ _
      calc _ ≤ C_small_hi := hsmall_hi y
        _ = (C_small_hi / c_w_lo) * c_w_lo := by field_simp
        _ ≤ c₂ * hermiteWeight d m σ y := by gcongr
    · push Not at hyM
      have hY4 : 4 ≤ ‖y‖ := by linarith [le_max_right (10 * ‖x‖) 4]
      have hyx10 : 10 * ‖x‖ ≤ ‖y‖ := by linarith [le_max_left (10 * ‖x‖) 4]
      have h1 := hfar_u y hyx10
      have h2 : ∫ r in Set.Ioo 0 (1 / 2), hermitePoissonUIntegrand d m σ t x y (1 - r) ≤
          C_r_hi * Real.exp (-(‖y‖ ^ 2 / 2)) *
            ∫ r in Set.Ioo 0 (1 / 2),
              r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
                Real.exp (-((1 / 8 : ℝ) * ‖y‖ ^ 2) * r ^ 2) := by
        have hr_int : IntegrableOn (hermitePoissonUIntegrand d m σ t x y)
            (Set.Ioo (1 / 2) 1) volume :=
          (integrableOn_hermitePoissonU hm hσ0 ht x y).mono_set
            (Set.Ioo_subset_Ioo_left (by norm_num))
        rw [hermitePoisson_one_sub_subst.1] at hr_int
        have hdom := (integrableOn_hermiteJ hα hσ0
          (by positivity : 0 ≤ (1 / 8 : ℝ) * ‖y‖ ^ 2)).const_mul
          (C_r_hi * Real.exp (-(‖y‖ ^ 2 / 2)))
        have hle := setIntegral_mono_on hr_int hdom measurableSet_Ioo fun r hr ↦
          (hermitePoissonU_one_sub_pt_bounds hσ0 x y hr).2
        rwa [integral_const_mul] at hle
      have hJ := hJ_hi ‖y‖ hY4
      have hW_eq := hermiteWeight_eq_if_alpha m σ K_hi y
      have hc2_ge : I_u * C_exp + C_r_hi * K_hi ≤ c₂ := le_max_right _ _
      have hw_nn : 0 ≤ hermiteWeight d m σ y := hermiteWeight_nonneg d m σ y
      calc _ ≤ I_u * Real.exp (-(1 / 2 + 1 / 160) * ‖y‖ ^ 2) +
              C_r_hi * Real.exp (-(‖y‖ ^ 2 / 2)) *
                (if α = 0 then K_hi / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
                 else K_hi / ((1 + ‖y‖) ^ α * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))) :=
            add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hJ (by positivity)))
        _ ≤ I_u * (C_exp * hermiteWeight d m σ y) + C_r_hi * (K_hi * hermiteWeight d m σ y) := by
            have h1' : I_u * Real.exp (-(1 / 2 + 1 / 160) * ‖y‖ ^ 2) ≤
                I_u * (C_exp * hermiteWeight d m σ y) :=
              mul_le_mul_of_nonneg_left (hExp_w y) hI_u_nn
            have h2' : C_r_hi * Real.exp (-(‖y‖ ^ 2 / 2)) *
                (if α = 0 then K_hi / (Real.log (Real.exp 1 + ‖y‖)) ^ σ
                 else K_hi / ((1 + ‖y‖) ^ α * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ))) =
                C_r_hi * (K_hi * hermiteWeight d m σ y) := by
              rw [← hW_eq]; ring
            linarith
        _ = (I_u * C_exp + C_r_hi * K_hi) * hermiteWeight d m σ y := by ring
        _ ≤ c₂ * hermiteWeight d m σ y := by gcongr

end MainTheorem

end Papers.arxiv_2211_06359

end
