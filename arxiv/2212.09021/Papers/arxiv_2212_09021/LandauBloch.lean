module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Rohit Kumar,
   "Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings",
   arXiv:2212.09021v2, https://arxiv.org/abs/2212.09021, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128215. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import Papers.arxiv_2212_09021.LandauRadii

import PaperLib.Analysis.HarmonicMapping.Bloch
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2212_09021.CoefficientBounds

/-!
# Landau--Bloch Type Theorems for Elliptic and $K$-Quasiregular Harmonic Mappings

This module formalizes Section 2 Landau--Bloch type theorems (Theorem 2.5, Corollary 2.6, and
Theorem 2.7) of Vasudevarao Allu and Rohit Kumar, *Landau-Bloch type theorem for elliptic and
$K$-quasiregular harmonic mappings* (`arXiv:2212.09021v2`,
`main.tex`), reusing the radius functions from
`Papers.arxiv_2212_09021.LandauRadii`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2212_09021.landau_of_isEllipticHarmonicOn`: if $f$ is $(K, K')$-elliptic
  harmonic on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$, $\lambda_f(0) = 1$, and
  $\lambda_f(z) \le \lambda$ on `Metric.ball (0 : ℂ) 1`, then $f$ is injective on
  `Metric.ball (0 : ℂ) ρ₁`, its image of `Metric.ball (0 : ℂ) ρ₁` contains
  `Metric.ball (0 : ℂ) R₁`, and `IsSchlichtDisk f 0 R₁`, where
  $\rho_1 =$ `Papers.arxiv_2212_09021.ellipticLandauRadius K K' lam` and
  $R_1 =$ `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius K K' lam`.
* `Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn`: $K$-quasiregular specialization
  assuming $f(0) = 0$, $\lambda_f(0) = 1$, and $\lambda_f \le \lambda$, using
  `Papers.arxiv_2212_09021.quasiregularLandauRadius` and
  `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`.
* `Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn_jacobian_one`: $K$-quasiregular
  Landau--Bloch theorem assuming $f(0) = 0$, $J_f(0) = 1$, and $\lambda_f \le \lambda$, using
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius` and
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`.
* `Papers.arxiv_2212_09021.ellipticHarmonic_landau_witness`,
  `Papers.arxiv_2212_09021.quasiregularJacobianOne_landau_witness`: non-holomorphic
  intended-domain witnesses satisfying the joint hypotheses of the main theorems.

## Source correspondence

Corresponds to `main.tex` (Section 2, `arXiv:2212.09021v2`):

* `\label{Rohi-Vasu-P1-Theorem-002}` (Theorem 2.5):
  `Papers.arxiv_2212_09021.landau_of_isEllipticHarmonicOn` (with radii
  `Papers.arxiv_2212_09021.ellipticLandauRadius`,
  `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius`).
* `\label{Rohi-Vasu-P1-Corollary-002}` (Corollary 2.6):
  `Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn` (with radii
  `Papers.arxiv_2212_09021.quasiregularLandauRadius`,
  `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`).
* `\label{Rohi-Vasu-P1-Theorem-003}` (Theorem 2.7):
  `Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn_jacobian_one` (with radii
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`,
  `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09021

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

section LandauSeriesHelpers

private lemma taylor_sub_linear_norm_le {H : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c (n + 1) * z ^ (n + 1)) (H z))
    (hr0 : 0 ≤ r) (hr1 : r < 1) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ r) (hz₂ : ‖z₂‖ ≤ r)
    (hsumm : Summable (fun n : ℕ ↦ ‖c (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1))) :
    ‖H z₂ - H z₁ - c 1 * (z₂ - z₁)‖ ≤
      (∑' n : ℕ, ‖c (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) * ‖z₂ - z₁‖ := by
  have hz₁_ball : z₁ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz₁.trans_lt hr1)
  have hz₂_ball : z₂ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz₂.trans_lt hr1)
  have hs₁ : HasSum (fun n : ℕ ↦ c (n + 2) * z₁ ^ (n + 2)) (H z₁ - c 1 * z₁) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ c (n + 1) * z₁ ^ (n + 1))).mpr
      (hh z₁ hz₁_ball)
    simpa [add_assoc, Finset.sum_range_one] using h1
  have hs₂ : HasSum (fun n : ℕ ↦ c (n + 2) * z₂ ^ (n + 2)) (H z₂ - c 1 * z₂) := by
    have h2 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ c (n + 1) * z₂ ^ (n + 1))).mpr
      (hh z₂ hz₂_ball)
    simpa [add_assoc, Finset.sum_range_one] using h2
  have hdiff : HasSum (fun n : ℕ ↦ c (n + 2) * (z₂ ^ (n + 2) - z₁ ^ (n + 2)))
      (H z₂ - H z₁ - c 1 * (z₂ - z₁)) := by
    have hsub := hs₂.sub hs₁
    have hfun : (fun n : ℕ ↦ c (n + 2) * z₂ ^ (n + 2) - c (n + 2) * z₁ ^ (n + 2)) =
        fun n : ℕ ↦ c (n + 2) * (z₂ ^ (n + 2) - z₁ ^ (n + 2)) :=
      funext fun n ↦ by ring
    have hval : (H z₂ - c 1 * z₂) - (H z₁ - c 1 * z₁) = H z₂ - H z₁ - c 1 * (z₂ - z₁) := by ring
    rwa [hfun, hval] at hsub
  have hterm : ∀ n : ℕ, ‖c (n + 2) * (z₂ ^ (n + 2) - z₁ ^ (n + 2))‖ ≤
      (‖c (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) * ‖z₂ - z₁‖ := by
    intro n
    have hgeom : (z₂ - z₁) * ∑ i ∈ Finset.range (n + 2), z₂ ^ i * z₁ ^ (n + 2 - 1 - i) =
        z₂ ^ (n + 2) - z₁ ^ (n + 2) :=
      (Commute.all z₂ z₁).mul_geom_sum₂ (n + 2)
    have hpow_le : ‖z₂ ^ (n + 2) - z₁ ^ (n + 2)‖ ≤
        ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * ‖z₂ - z₁‖ := by
      rw [← hgeom, norm_mul]
      have hsum_le : ‖∑ i ∈ Finset.range (n + 2), z₂ ^ i * z₁ ^ (n + 2 - 1 - i)‖ ≤
          ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) := by
        calc
          ‖∑ i ∈ Finset.range (n + 2), z₂ ^ i * z₁ ^ (n + 2 - 1 - i)‖
              ≤ ∑ i ∈ Finset.range (n + 2), ‖z₂ ^ i * z₁ ^ (n + 2 - 1 - i)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (n + 2), r ^ (n + 1) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hidx : i + (n + 2 - 1 - i) = n + 1 := by omega
                rw [norm_mul, norm_pow, norm_pow]
                calc
                  ‖z₂‖ ^ i * ‖z₁‖ ^ (n + 2 - 1 - i)
                      ≤ r ^ i * r ^ (n + 2 - 1 - i) :=
                        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₂ i)
                          (pow_le_pow_left₀ (norm_nonneg _) hz₁ _) (by positivity) (by positivity)
                  _ = r ^ (i + (n + 2 - 1 - i)) := (pow_add r i _).symm
                  _ = r ^ (n + 1) := by rw [hidx]
          _ = ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) := by simp
      calc
        ‖z₂ - z₁‖ * ‖∑ i ∈ Finset.range (n + 2), z₂ ^ i * z₁ ^ (n + 2 - 1 - i)‖
            ≤ ‖z₂ - z₁‖ * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ = ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * ‖z₂ - z₁‖ := by ring
    calc
      ‖c (n + 2) * (z₂ ^ (n + 2) - z₁ ^ (n + 2))‖
          = ‖c (n + 2)‖ * ‖z₂ ^ (n + 2) - z₁ ^ (n + 2)‖ := norm_mul _ _
      _ ≤ ‖c (n + 2)‖ * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * ‖z₂ - z₁‖) :=
            mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ = (‖c (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) * ‖z₂ - z₁‖ := by ring
  exact hdiff.norm_le_of_bounded (hsumm.hasSum.mul_right ‖z₂ - z₁‖) hterm

private lemma taylor_tail_norm_le {H : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c (n + 1) * z ^ (n + 1)) (H z))
    (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = r)
    (hsumm : Summable (fun n : ℕ ↦ ‖c (n + 2)‖ * r ^ (n + 2))) :
    ‖H z - c 1 * z‖ ≤ ∑' n : ℕ, ‖c (n + 2)‖ * r ^ (n + 2) := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.le.trans_lt hr1)
  have hs : HasSum (fun n : ℕ ↦ c (n + 2) * z ^ (n + 2)) (H z - c 1 * z) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ c (n + 1) * z ^ (n + 1))).mpr
      (hh z hz_ball)
    simpa [add_assoc, Finset.sum_range_one] using h1
  refine hs.norm_le_of_bounded hsumm.hasSum fun n ↦ ?_
  rw [norm_mul, norm_pow, hz]

private lemma norm_sub_norm_le_norm_add (x y : ℂ) : ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by
  have h := norm_add_le (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at h
  linarith

private lemma landau_core_injOn {lam₀ M : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hlam₀ : 0 < lam₀) (hM : 0 < M)
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam0 : lam₀ ≤ |‖a 1‖ - ‖b 1‖|)
    (hcoeff : ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ M / n) :
    Set.InjOn f (ball (0 : ℂ) (lam₀ / (lam₀ + M))) := by
  set ρ : ℝ := lam₀ / (lam₀ + M)
  have hsum_pos : 0 < lam₀ + M := add_pos hlam₀ hM
  have hρ_lt_one : ρ < 1 := (div_lt_one hsum_pos).mpr (lt_add_of_pos_right _ hM)
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  set r : ℝ := max ‖z₁‖ ‖z₂‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg z₁)
  have hrρ : r < ρ := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hr1 : r < 1 := hrρ.trans hρ_lt_one
  have hsumm_geom : Summable (fun n : ℕ ↦ M * r ^ (n + 1)) := by
    simpa only [pow_succ'] using
      ((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left M
  have hhasSum_geom : HasSum (fun n : ℕ ↦ M * r ^ (n + 1)) (M * r / (1 - r)) := by
    have hg := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).mul_left M
    convert hg using 1
    · funext n
      ring
    · ring
  have hsumm_a : Summable (fun n : ℕ ↦ ‖a (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsumm_geom
    have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have ha_le : ‖a (n + 2)‖ ≤ M / ((n + 2 : ℕ) : ℝ) :=
      (le_add_of_nonneg_right (norm_nonneg (b (n + 2)))).trans (hcoeff (n + 2) (by omega))
    calc
      ‖a (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)
          ≤ (M / ((n + 2 : ℕ) : ℝ)) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) := by
            gcongr
      _ = M * r ^ (n + 1) := by
            rw [div_mul_cancel₀ _ hn_pos.ne']
  have hsumm_b : Summable (fun n : ℕ ↦ ‖b (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsumm_geom
    have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hb_le : ‖b (n + 2)‖ ≤ M / ((n + 2 : ℕ) : ℝ) :=
      (le_add_of_nonneg_left (norm_nonneg (a (n + 2)))).trans (hcoeff (n + 2) (by omega))
    calc
      ‖b (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)
          ≤ (M / ((n + 2 : ℕ) : ℝ)) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) := by
            gcongr
      _ = M * r ^ (n + 1) := by
            rw [div_mul_cancel₀ _ hn_pos.ne']
  have ha_inc := taylor_sub_linear_norm_le hha hr0 hr1 (le_max_left _ _) (le_max_right _ _)
    hsumm_a
  have hb_inc := taylor_sub_linear_norm_le hgb hr0 hr1 (le_max_left _ _) (le_max_right _ _)
    hsumm_b
  have hsum_tsum :
      (∑' n : ℕ, ‖a (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) +
        (∑' n : ℕ, ‖b (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) ≤ M * r / (1 - r) := by
    rw [← hsumm_a.tsum_add hsumm_b]
    refine (hsumm_a.add hsumm_b).tsum_le_tsum (fun n ↦ ?_) hsumm_geom |>.trans_eq
      hhasSum_geom.tsum_eq
    have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    calc
      ‖a (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) +
          ‖b (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)
          = (‖a (n + 2)‖ + ‖b (n + 2)‖) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) := by ring
      _ ≤ (M / ((n + 2 : ℕ) : ℝ)) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) := by
            gcongr
            exact hcoeff (n + 2) (by omega)
      _ = M * r ^ (n + 1) := by
            rw [div_mul_cancel₀ _ hn_pos.ne']
  have hz₁_1 : z₁ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hr1)
  have hz₂_1 : z₂ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hr1)
  have hlin : lam₀ * ‖z₂ - z₁‖ ≤ ‖a 1 * (z₂ - z₁) + conj (b 1 * (z₂ - z₁))‖ :=
    (mul_le_mul_of_nonneg_right hlam0 (norm_nonneg _)).trans
      (abs_norm_sub_norm_mul_le_norm_add_conj_mul (a 1) (b 1) (z₂ - z₁))
  have hdecomp : f z₂ - f z₁ =
      (a 1 * (z₂ - z₁) + conj (b 1 * (z₂ - z₁))) +
        ((h z₂ - h z₁ - a 1 * (z₂ - z₁)) + conj (g z₂ - g z₁ - b 1 * (z₂ - z₁))) := by
    rw [hfg z₂ hz₂_1, hfg z₁ hz₁_1, map_sub, map_sub]
    ring
  have herr_norm :
      ‖(h z₂ - h z₁ - a 1 * (z₂ - z₁)) + conj (g z₂ - g z₁ - b 1 * (z₂ - z₁))‖ ≤
        (M * r / (1 - r)) * ‖z₂ - z₁‖ := by
    calc
      ‖(h z₂ - h z₁ - a 1 * (z₂ - z₁)) + conj (g z₂ - g z₁ - b 1 * (z₂ - z₁))‖
          ≤ ‖h z₂ - h z₁ - a 1 * (z₂ - z₁)‖ + ‖conj (g z₂ - g z₁ - b 1 * (z₂ - z₁))‖ :=
            norm_add_le _ _
      _ = ‖h z₂ - h z₁ - a 1 * (z₂ - z₁)‖ + ‖g z₂ - g z₁ - b 1 * (z₂ - z₁)‖ := by
            rw [Complex.norm_conj]
      _ ≤ ((∑' n : ℕ, ‖a (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) +
            (∑' n : ℕ, ‖b (n + 2)‖ * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1))) * ‖z₂ - z₁‖ := by
            linarith
      _ ≤ (M * r / (1 - r)) * ‖z₂ - z₁‖ :=
            mul_le_mul_of_nonneg_right hsum_tsum (norm_nonneg _)
  have hrev :
      ‖a 1 * (z₂ - z₁) + conj (b 1 * (z₂ - z₁))‖ -
          ‖(h z₂ - h z₁ - a 1 * (z₂ - z₁)) + conj (g z₂ - g z₁ - b 1 * (z₂ - z₁))‖ ≤
        ‖f z₂ - f z₁‖ := by
    rw [hdecomp]
    exact norm_sub_norm_le_norm_add _ _
  have hf0_diff : f z₂ - f z₁ = 0 := sub_eq_zero.mpr hfeq.symm
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hgap_pos : 0 < lam₀ - M * r / (1 - r) := by
    have hr_mul : (lam₀ + M) * r < lam₀ := by
      simpa only [mul_comm r (lam₀ + M)] using (lt_div_iff₀ hsum_pos).mp hrρ
    have hdiv_lt : M * r / (1 - r) < lam₀ := (div_lt_iff₀ h1r_pos).mpr (by linarith)
    linarith
  have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hle0 : (lam₀ - M * r / (1 - r)) * ‖z₂ - z₁‖ ≤ 0 := by
    rw [hf0_diff, norm_zero] at hrev
    linarith
  nlinarith

private lemma landau_core_sphere_lower_bound {lam₀ M : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hlam₀ : 0 < lam₀) (hM : 0 < M) (hf0 : f 0 = 0)
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam0 : lam₀ ≤ |‖a 1‖ - ‖b 1‖|)
    (hcoeff : ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ M / n) :
    let ρ := lam₀ / (lam₀ + M)
    let R := lam₀ * ρ + M * (ρ + Real.log (1 - ρ))
    ∀ z ∈ sphere (0 : ℂ) ρ, R ≤ ‖f z - f 0‖ := by
  intro ρ R z hz
  have hsum_pos : 0 < lam₀ + M := add_pos hlam₀ hM
  have hρ_pos : 0 < ρ := div_pos hlam₀ hsum_pos
  have hρ_lt_one : ρ < 1 := (div_lt_one hsum_pos).mpr (lt_add_of_pos_right _ hM)
  have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzn.le.trans_lt hρ_lt_one)
  have hlog_series : HasSum (fun n : ℕ ↦ (M / ((n + 2 : ℕ) : ℝ)) * ρ ^ (n + 2))
      (-(M * (ρ + Real.log (1 - ρ)))) := by
    have h0 : HasSum (fun n : ℕ ↦ ρ ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - ρ)) :=
      Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hρ_pos])
    have h1 := ((hasSum_nat_add_iff' 1
      (f := fun n : ℕ ↦ ρ ^ (n + 1) / (n + 1 : ℝ))).mpr h0).mul_left M
    convert h1 using 1
    · funext n
      push_cast
      ring
    · simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one]
      ring
  have hsumm_log : Summable (fun n : ℕ ↦ (M / ((n + 2 : ℕ) : ℝ)) * ρ ^ (n + 2)) :=
    hlog_series.summable
  have hsumm_a : Summable (fun n : ℕ ↦ ‖a (n + 2)‖ * ρ ^ (n + 2)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsumm_log
    have ha_le : ‖a (n + 2)‖ ≤ M / ((n + 2 : ℕ) : ℝ) :=
      (le_add_of_nonneg_right (norm_nonneg (b (n + 2)))).trans (hcoeff (n + 2) (by omega))
    exact mul_le_mul_of_nonneg_right ha_le (pow_nonneg hρ_pos.le _)
  have hsumm_b : Summable (fun n : ℕ ↦ ‖b (n + 2)‖ * ρ ^ (n + 2)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsumm_log
    have hb_le : ‖b (n + 2)‖ ≤ M / ((n + 2 : ℕ) : ℝ) :=
      (le_add_of_nonneg_left (norm_nonneg (a (n + 2)))).trans (hcoeff (n + 2) (by omega))
    exact mul_le_mul_of_nonneg_right hb_le (pow_nonneg hρ_pos.le _)
  have ha_tail := taylor_tail_norm_le hha hρ_lt_one hzn hsumm_a
  have hb_tail := taylor_tail_norm_le hgb hρ_lt_one hzn hsumm_b
  have htail_le :
      (∑' n : ℕ, ‖a (n + 2)‖ * ρ ^ (n + 2)) + (∑' n : ℕ, ‖b (n + 2)‖ * ρ ^ (n + 2)) ≤
        -(M * (ρ + Real.log (1 - ρ))) := by
    rw [← hsumm_a.tsum_add hsumm_b]
    refine (hsumm_a.add hsumm_b).tsum_le_tsum (fun n ↦ ?_) hsumm_log |>.trans_eq
      hlog_series.tsum_eq
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hcoeff (n + 2) (by omega)) (pow_nonneg hρ_pos.le _)
  have hlin : lam₀ * ρ ≤ ‖a 1 * z + conj (b 1 * z)‖ := by
    rw [← hzn]
    exact (mul_le_mul_of_nonneg_right hlam0 (norm_nonneg z)).trans
      (abs_norm_sub_norm_mul_le_norm_add_conj_mul (a 1) (b 1) z)
  have hdecomp : f z = (a 1 * z + conj (b 1 * z)) + ((h z - a 1 * z) + conj (g z - b 1 * z)) := by
    rw [hfg z hz1, map_sub]
    ring
  have herr_norm : ‖(h z - a 1 * z) + conj (g z - b 1 * z)‖ ≤ -(M * (ρ + Real.log (1 - ρ))) := by
    calc
      ‖(h z - a 1 * z) + conj (g z - b 1 * z)‖
          ≤ ‖h z - a 1 * z‖ + ‖conj (g z - b 1 * z)‖ := norm_add_le _ _
      _ = ‖h z - a 1 * z‖ + ‖g z - b 1 * z‖ := by rw [Complex.norm_conj]
      _ ≤ (∑' n : ℕ, ‖a (n + 2)‖ * ρ ^ (n + 2)) +
            (∑' n : ℕ, ‖b (n + 2)‖ * ρ ^ (n + 2)) := add_le_add ha_tail hb_tail
      _ ≤ -(M * (ρ + Real.log (1 - ρ))) := htail_le
  have hrev : ‖a 1 * z + conj (b 1 * z)‖ - ‖(h z - a 1 * z) + conj (g z - b 1 * z)‖ ≤ ‖f z‖ := by
    rw [hdecomp]
    exact norm_sub_norm_le_norm_add _ _
  rw [hf0, sub_zero]
  linarith

private lemma landau_core_of_series {lam₀ M : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hlam₀ : 0 < lam₀) (hM : 0 < M)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam0 : lam₀ ≤ |‖a 1‖ - ‖b 1‖|)
    (hcoeff : ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ M / n) :
    let ρ := lam₀ / (lam₀ + M)
    let R := lam₀ * ρ + M * (ρ + Real.log (1 - ρ))
    Set.InjOn f (ball (0 : ℂ) ρ) ∧ ball (0 : ℂ) R ⊆ f '' ball (0 : ℂ) ρ ∧ IsSchlichtDisk f 0 R := by
  intro ρ R
  have hsum_pos : 0 < lam₀ + M := add_pos hlam₀ hM
  have hρ_pos : 0 < ρ := div_pos hlam₀ hsum_pos
  have hρ_lt_one : ρ < 1 := (div_lt_one hsum_pos).mpr (lt_add_of_pos_right _ hM)
  have hR_pos : 0 < R := unifiedSchlichtRadius_pos hlam₀ hM
  have hcont : ContinuousOn f (closedBall (0 : ℂ) ρ) := fun z hz ↦
    (hf z (closedBall_subset_ball hρ_lt_one hz)).1.continuousAt.continuousWithinAt
  have hinj : Set.InjOn f (ball (0 : ℂ) ρ) :=
    landau_core_injOn hlam₀ hM hfg hha hgb hlam0 hcoeff
  have hsphere : ∀ z ∈ sphere (0 : ℂ) ρ, R ≤ ‖f z - f 0‖ :=
    landau_core_sphere_lower_bound hlam₀ hM hf0 hfg hha hgb hlam0 hcoeff
  have hcover : ball (0 : ℂ) R ⊆ f '' ball (0 : ℂ) ρ := by
    simpa only [hf0] using ball_subset_image_ball_of_continuousOn_of_injOn hρ_pos hcont hinj hsphere
  have hschlicht : IsSchlichtDisk f 0 R := by
    simpa only [hf0] using isSchlichtDisk_of_continuousOn_of_injOn_subdisc hρ_pos hρ_lt_one.le
      hR_pos hcont hinj hsphere
  exact ⟨hinj, hcover, hschlicht⟩

private lemma exists_series_decomp_of_harmonicOnNhd_ball {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    ∃ (h g : ℂ → ℂ) (a b : ℕ → ℂ),
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z)) ∧
      |‖a 1‖ - ‖b 1‖| = minDirectionalStretch f 0 := by
  obtain ⟨h, g, hh_an, hg_an, hg0, hfg⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  let a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0
  let b : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hh0 : h 0 = 0 := by
    have h0 := hfg 0 h0_mem
    rw [hf0, hg0, map_zero, add_zero] at h0
    exact h0.symm
  have hseries_of : ∀ {F : ℂ → ℂ}, AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) → F 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, HasSum
        (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) F 0) * z ^ (n + 1))
        (F z) := by
    intro F hF hF0 z hz
    have ht := hasSum_taylorSeries_on_ball hF.differentiableOn hz
    have hrew : (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n F 0) =
        fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0) * z ^ n) := by
      funext n
      simp only [smul_eq_mul, sub_zero]
      ring
    rw [hrew] at ht
    have hshift := (hasSum_nat_add_iff' 1
      (f := fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0) * z ^ n)).mpr ht
    simpa [Finset.sum_range_one, hF0] using hshift
  have hfz_eq : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h w + conj (g w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hfg
  have ha1 : a 1 = deriv h 0 := by simp [a]
  have hb1 : b 1 = deriv g 0 := by simp [b]
  have hstretch : |‖a 1‖ - ‖b 1‖| = minDirectionalStretch f 0 := by
    rw [ha1, hb1, ← minDirectionalStretch_add_conj (hh_an 0 h0_mem).differentiableAt
      (hg_an 0 h0_mem).differentiableAt, minDirectionalStretch_apply, minDirectionalStretch_apply,
      planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
      planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfz_eq.fderiv_eq]
  exact ⟨h, g, a, b, hfg, hseries_of hh_an hh0, hseries_of hg_an hg0, hstretch⟩

end LandauSeriesHelpers

section LandauBlochTheorems

/-- **Landau--Bloch theorem for $(K, K')$-elliptic harmonic mappings**: if $f$ is
$(K, K')$-elliptic harmonic on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$,
`minDirectionalStretch f 0 = 1`, and `minDirectionalStretch f z ≤ lam` on `Metric.ball (0 : ℂ) 1`,
then $f$ is injective on `Metric.ball 0 (ellipticLandauRadius K K' lam)`, its image of that
subdisk contains `Metric.ball 0 (ellipticLandauSchlichtRadius K K' lam)`, and
`IsSchlichtDisk f 0 (ellipticLandauSchlichtRadius K K' lam)`. -/
theorem landau_of_isEllipticHarmonicOn {K K' lam : ℝ} {f : ℂ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam) :
    Set.InjOn f (ball (0 : ℂ) (ellipticLandauRadius K K' lam)) ∧
      ball (0 : ℂ) (ellipticLandauSchlichtRadius K K' lam) ⊆
        f '' ball (0 : ℂ) (ellipticLandauRadius K K' lam) ∧
      IsSchlichtDisk f 0 (ellipticLandauSchlichtRadius K K' lam) := by
  have h1_le_lam : 1 ≤ lam := hlam0 ▸ hlam 0 (mem_ball_self zero_lt_one)
  have hM_pos : 0 < K * lam + Real.sqrt K' := by
    have : 1 ≤ K * lam := one_le_mul_of_one_le_of_one_le hf.2.2.one_le h1_le_lam
    linarith [Real.sqrt_nonneg K']
  obtain ⟨h, g, a, b, hfg, hha, hgb, hstretch⟩ :=
    exists_series_decomp_of_harmonicOnNhd_ball hf.2.1 hf0
  have hcore := landau_core_of_series zero_lt_one hM_pos hf.2.1 hf0 hfg hha hgb
    (by rw [hstretch, hlam0])
    (fun n hn ↦ norm_add_norm_coeff_le_of_isEllipticHarmonicOn hf hfg hha hgb hlam (by omega))
  dsimp only at hcore
  have hρ_eq : 1 / (1 + (K * lam + Real.sqrt K')) = ellipticLandauRadius K K' lam := by
    rw [ellipticLandauRadius_def, add_assoc]
  have hR_eq :
      1 * ellipticLandauRadius K K' lam +
          (K * lam + Real.sqrt K') *
            (ellipticLandauRadius K K' lam + Real.log (1 - ellipticLandauRadius K K' lam)) =
        ellipticLandauSchlichtRadius K K' lam := by
    rw [one_mul, ellipticLandauSchlichtRadius_def, ellipticLandauRadius_def]
    dsimp only
    have harg :
        (K * lam + Real.sqrt K') * (1 / (1 + K * lam + Real.sqrt K')) =
          1 - 1 / (1 + K * lam + Real.sqrt K') := by
      field_simp [show (1 + K * lam + Real.sqrt K') ≠ 0 by linarith]
      ring
    rw [harg]
  rwa [hρ_eq, hR_eq] at hcore

/-- **Landau--Bloch theorem for $K$-quasiregular harmonic mappings (`λ_f(0) = 1`)**: if $f$ is
$K$-quasiregular harmonic on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$,
`minDirectionalStretch f 0 = 1`, and `minDirectionalStretch f z ≤ lam` on `Metric.ball (0 : ℂ) 1`,
then $f$ is injective on `Metric.ball 0 (quasiregularLandauRadius K lam)`, its image of that
subdisk contains `Metric.ball 0 (quasiregularLandauSchlichtRadius K lam)`, and
`IsSchlichtDisk f 0 (quasiregularLandauSchlichtRadius K lam)`. -/
theorem landau_of_isQuasiregularHarmonicOn {K lam : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam) :
    Set.InjOn f (ball (0 : ℂ) (quasiregularLandauRadius K lam)) ∧
      ball (0 : ℂ) (quasiregularLandauSchlichtRadius K lam) ⊆
        f '' ball (0 : ℂ) (quasiregularLandauRadius K lam) ∧
      IsSchlichtDisk f 0 (quasiregularLandauSchlichtRadius K lam) := by
  have he := landau_of_isEllipticHarmonicOn (hf.isEllipticHarmonicOn isOpen_ball) hf0 hlam0 hlam
  simpa only [ellipticLandauRadius_zero_right, ellipticLandauSchlichtRadius_zero_right] using he

/-- **Landau--Bloch theorem for $K$-quasiregular harmonic mappings (`J_f(0) = 1`)**: if $f$ is
$K$-quasiregular harmonic on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$, `complexJacobian f 0 = 1`,
and `minDirectionalStretch f z ≤ lam` on `Metric.ball (0 : ℂ) 1`, then $f$ is injective on
`Metric.ball 0 (quasiregularJacobianOneLandauRadius K lam)`, its image of that subdisk contains
`Metric.ball 0 (quasiregularJacobianOneLandauSchlichtRadius K lam)`, and
`IsSchlichtDisk f 0 (quasiregularJacobianOneLandauSchlichtRadius K lam)`. -/
theorem landau_of_isQuasiregularHarmonicOn_jacobian_one {K lam : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hJ0 : complexJacobian f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam) :
    Set.InjOn f (ball (0 : ℂ) (quasiregularJacobianOneLandauRadius K lam)) ∧
      ball (0 : ℂ) (quasiregularJacobianOneLandauSchlichtRadius K lam) ⊆
        f '' ball (0 : ℂ) (quasiregularJacobianOneLandauRadius K lam) ∧
      IsSchlichtDisk f 0 (quasiregularJacobianOneLandauSchlichtRadius K lam) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hf.1
  have hsqK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hlam₀_pos : 0 < 1 / Real.sqrt K := div_pos zero_lt_one hsqK_pos
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hprod : maxDirectionalStretch f 0 * minDirectionalStretch f 0 = 1 := by
    rw [maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian (hJ0 ▸ zero_le_one),
      hJ0]
  have hlam₀_le_f0 : 1 / Real.sqrt K ≤ minDirectionalStretch f 0 := by
    have hKlam_sq : 1 ≤ K * minDirectionalStretch f 0 ^ 2 := by
      have hΛ_le := hf.2.2.2 0 h0_mem
      have hmul := mul_le_mul_of_nonneg_right hΛ_le (minDirectionalStretch_nonneg f 0)
      linarith
    have hsq_le : (1 / Real.sqrt K) ^ 2 ≤ minDirectionalStretch f 0 ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hK_pos.le]
      exact (div_le_iff₀' hK_pos).mpr hKlam_sq
    exact (sq_le_sq₀ hlam₀_pos.le (minDirectionalStretch_nonneg f 0)).mp hsq_le
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos (hlam₀_le_f0.trans (hlam 0 h0_mem))
  have hM_pos : 0 < K * lam := mul_pos hK_pos hlam_pos
  obtain ⟨h, g, a, b, hfg, hha, hgb, hstretch⟩ :=
    exists_series_decomp_of_harmonicOnNhd_ball hf.2.2.1 hf0
  have hcore := landau_core_of_series hlam₀_pos hM_pos hf.2.2.1 hf0 hfg hha hgb
    (hstretch ▸ hlam₀_le_f0)
    (fun n hn ↦ norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn hf hfg hha hgb hlam (by omega))
  dsimp only at hcore
  have hK32 : K ^ ((3 : ℝ) / 2) = K * Real.sqrt K := rpow_three_halves_eq_mul_sqrt hK_pos
  have hden_pos : 0 < 1 + lam * K ^ ((3 : ℝ) / 2) := by
    have : 0 < K ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
    positivity
  have hρ_eq : (1 / Real.sqrt K) / (1 / Real.sqrt K + K * lam) =
      quasiregularJacobianOneLandauRadius K lam := by
    rw [quasiregularJacobianOneLandauRadius_def, hK32]
    field_simp [hsqK_pos.ne']
  have hR_eq :
      (1 / Real.sqrt K) * quasiregularJacobianOneLandauRadius K lam +
          (K * lam) * (quasiregularJacobianOneLandauRadius K lam +
            Real.log (1 - quasiregularJacobianOneLandauRadius K lam)) =
        quasiregularJacobianOneLandauSchlichtRadius K lam := by
    rw [quasiregularJacobianOneLandauSchlichtRadius_def,
      quasiregularJacobianOneLandauRadius_def]
    dsimp only
    have harg :
        lam * K ^ ((3 : ℝ) / 2) * (1 / (1 + lam * K ^ ((3 : ℝ) / 2))) =
          1 - 1 / (1 + lam * K ^ ((3 : ℝ) / 2)) := by
      field_simp [hden_pos.ne']
      ring
    rw [harg]
    ring
  rwa [hρ_eq, hR_eq] at hcore

end LandauBlochTheorems

section IntendedDomainWitnesses

/-- Joint intended-domain witness: the non-holomorphic affine harmonic mapping
`z ↦ 2 * z + conj z` vanishes at `0`, has nonzero co-analytic derivative (`∂_{\bar z} f 0 = 1`),
is both `(2, 3)`-elliptic harmonic (`K' > 0`) and `3`-quasiregular harmonic on
`Metric.ball (0 : ℂ) 1`, and satisfies `minDirectionalStretch f 0 = 1` and
`minDirectionalStretch f z ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem ellipticHarmonic_landau_witness :
    let f : ℂ → ℂ := fun z ↦ 2 * z + conj z
    planarWirtingerDerivBar f 0 ≠ 0 ∧
      IsEllipticHarmonicOn 2 3 f (ball (0 : ℂ) 1) ∧
      IsQuasiregularHarmonicOn 3 f (ball (0 : ℂ) 1) ∧
      f 0 = 0 ∧
      minDirectionalStretch f 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ 1 := by
  intro f
  let h : ℂ → ℂ := fun z ↦ 2 * z
  let g : ℂ → ℂ := fun z ↦ z
  have hfg : f = fun z ↦ h z + conj (g z) := rfl
  have hh_an : AnalyticOnNhd ℂ h univ := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have hg_an : AnalyticOnNhd ℂ g univ := fun _ _ ↦ analyticAt_id
  have hdh : ∀ z : ℂ, deriv h z = 2 := fun z ↦ by
    have : HasDerivAt h 2 z := by simpa [h] using (hasDerivAt_id' z).const_mul (2 : ℂ)
    exact this.deriv
  have hdg : ∀ z : ℂ, deriv g z = 1 := fun z ↦ by simp [g]
  have hharm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    rw [hfg]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd
      (hh_an.mono (subset_univ _)) (hg_an.mono (subset_univ _))
  have hsense : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
    rw [hfg, isSensePreservingOn_add_conj_iff
      (fun z _ ↦ (hh_an z trivial).differentiableAt)
      (fun z _ ↦ (hg_an z trivial).differentiableAt)]
    intro z _
    rw [hdh z, hdg z]
    norm_num
  have hstretch_max : ∀ z : ℂ, maxDirectionalStretch f z = 3 := fun z ↦ by
    rw [hfg, maxDirectionalStretch_add_conj
      (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt, hdh z, hdg z]
    norm_num
  have hstretch_min : ∀ z : ℂ, minDirectionalStretch f z = 1 := fun z ↦ by
    rw [hfg, minDirectionalStretch_add_conj
      (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt, hdh z, hdg z]
    norm_num
  have hJ : ∀ z : ℂ, complexJacobian f z = 3 := fun z ↦ by
    rw [hfg, complexJacobian_add_conj
      (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt, hdh z, hdg z]
    norm_num
  refine ⟨?_, ?_, ?_, by simp [f], hstretch_min 0, fun z _ ↦ (hstretch_min z).le⟩
  · rw [hfg, planarWirtingerDerivBar_add_conj
      (hh_an 0 trivial).differentiableAt (hg_an 0 trivial).differentiableAt, hdg 0]
    simp
  · refine isEllipticHarmonicOn_of_harmonicOnNhd isOpen_ball (by norm_num) (by norm_num)
      hsense hharm fun z _ ↦ ?_
    rw [hstretch_max z, hJ z]
    norm_num
  · refine ⟨by norm_num, hsense, hharm, fun z _ ↦ ?_⟩
    rw [hstretch_max z, hstretch_min z]
    norm_num

/-- Joint intended-domain witness: the non-holomorphic affine harmonic mapping
`z ↦ ((2 / √3 : ℝ) : ℂ) * z + ((1 / √3 : ℝ) : ℂ) * conj z` has nonzero co-analytic derivative,
is `3`-quasiregular harmonic on `Metric.ball (0 : ℂ) 1`, vanishes at `0`, satisfies
`complexJacobian f 0 = 1`, and satisfies `minDirectionalStretch f z ≤ 1 / √3` on
`Metric.ball (0 : ℂ) 1`. -/
theorem quasiregularJacobianOne_landau_witness :
    let c₁ : ℝ := 2 / Real.sqrt 3
    let c₂ : ℝ := 1 / Real.sqrt 3
    let f : ℂ → ℂ := fun z ↦ (c₁ : ℂ) * z + (c₂ : ℂ) * conj z
    planarWirtingerDerivBar f 0 ≠ 0 ∧
      IsQuasiregularHarmonicOn 3 f (ball (0 : ℂ) 1) ∧
      f 0 = 0 ∧
      complexJacobian f 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ c₂ := by
  intro c₁ c₂ f
  let h : ℂ → ℂ := fun z ↦ (c₁ : ℂ) * z
  let g : ℂ → ℂ := fun z ↦ (c₂ : ℂ) * z
  have hfg : ∀ z : ℂ, f z = h z + conj (g z) := fun z ↦ by
    simp only [f, h, g, map_mul, conj_ofReal]
  have hh_an : AnalyticOnNhd ℂ h univ := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have hg_an : AnalyticOnNhd ℂ g univ := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have hsq3 : 0 < Real.sqrt 3 := by positivity
  have hc₁_pos : 0 < c₁ := div_pos zero_lt_two hsq3
  have hc₂_pos : 0 < c₂ := div_pos zero_lt_one hsq3
  have hdh : ∀ z : ℂ, deriv h z = (c₁ : ℂ) := fun z ↦ by
    have : HasDerivAt h (c₁ : ℂ) z := by simpa [h] using (hasDerivAt_id' z).const_mul (c₁ : ℂ)
    exact this.deriv
  have hdg : ∀ z : ℂ, deriv g z = (c₂ : ℂ) := fun z ↦ by
    have : HasDerivAt g (c₂ : ℂ) z := by simpa [g] using (hasDerivAt_id' z).const_mul (c₂ : ℂ)
    exact this.deriv
  have hnorm_dh : ∀ z : ℂ, ‖deriv h z‖ = c₁ := fun z ↦ by
    rw [hdh z, Complex.norm_real, Real.norm_of_nonneg hc₁_pos.le]
  have hnorm_dg : ∀ z : ℂ, ‖deriv g z‖ = c₂ := fun z ↦ by
    rw [hdg z, Complex.norm_real, Real.norm_of_nonneg hc₂_pos.le]
  have hharm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    rw [show f = fun z ↦ h z + conj (g z) from funext hfg]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd
      (hh_an.mono (subset_univ _)) (hg_an.mono (subset_univ _))
  have hsense : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
    rw [show f = fun z ↦ h z + conj (g z) from funext hfg,
      isSensePreservingOn_add_conj_iff
        (fun z _ ↦ (hh_an z trivial).differentiableAt)
        (fun z _ ↦ (hg_an z trivial).differentiableAt)]
    intro z _
    rw [hnorm_dh z, hnorm_dg z]
    dsimp [c₁, c₂]
    exact div_lt_div_of_pos_right one_lt_two hsq3
  have hstretch_max : ∀ z : ℂ, maxDirectionalStretch f z = c₁ + c₂ := fun z ↦ by
    rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      maxDirectionalStretch_add_conj
        (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt,
      hnorm_dh z, hnorm_dg z]
  have hstretch_min : ∀ z : ℂ, minDirectionalStretch f z = c₂ := fun z ↦ by
    rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      minDirectionalStretch_add_conj
        (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt,
      hnorm_dh z, hnorm_dg z]
    have hdiff : c₁ - c₂ = c₂ := by dsimp [c₁, c₂]; ring
    rw [hdiff, abs_of_nonneg hc₂_pos.le]
  have hJ0 : complexJacobian f 0 = 1 := by
    rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      complexJacobian_add_conj
        (hh_an 0 trivial).differentiableAt (hg_an 0 trivial).differentiableAt,
      hnorm_dh 0, hnorm_dg 0]
    dsimp [c₁, c₂]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ⟨by norm_num, hsense, hharm, fun z _ ↦ ?_⟩, by simp [f], hJ0,
    fun z _ ↦ (hstretch_min z).le⟩
  · rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      planarWirtingerDerivBar_add_conj
        (hh_an 0 trivial).differentiableAt (hg_an 0 trivial).differentiableAt,
      hdg 0, conj_ofReal]
    exact ofReal_ne_zero.mpr hc₂_pos.ne'
  · rw [hstretch_max z, hstretch_min z]
    dsimp [c₁, c₂]
    ring_nf
    rfl

end IntendedDomainWitnesses

end Papers.arxiv_2212_09021
