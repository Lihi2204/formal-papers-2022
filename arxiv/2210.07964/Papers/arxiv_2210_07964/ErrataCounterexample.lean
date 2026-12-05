module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07964.FrustumArea

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Counterexample to Theorem 3.1 Outside the Closed Convergence Region

This module proves the machine-checked counterexample to the unguarded statement of Theorem 3.1
(`\label{TH4}`, Eq. `\label{H12.10}`, `Frustum.tex:360–373`) at the explicit triaxial frustum
parameters `(a, b, c, h, H) = (3, 2, 1, 1 / 6, 1 / 3)`, demonstrating under standard Lean axioms
that all stated inequalities in `Frustum.tex:372` hold, yet both Srivastava $F^{(3)}$ triple series
diverge and the closed-form expression (under Lean's totalized `tsum` convention) is strictly less
than `frustumCurvedSurfaceArea 3 2 1 (1 / 6) (1 / 3)`.

## Main declarations

* `Papers.arxiv_2210_07964.erratum_thm_3_1_hypotheses_satisfied`: verification of every
  inequality and radial identity stated in `Frustum.tex:372` at `(3, 2, 1, 1 / 6, 1 / 3)`.
* `Papers.arxiv_2210_07964.erratum_thm_3_1_srivastava_diverges`: non-summability of both
  Srivastava $F^{(3)}$ triple series at `γ = frustumGamma 1 (1 / 6)` and
  `β = frustumBeta 1 (1 / 3)`.
* `Papers.arxiv_2210_07964.erratum_thm_3_1_formula_strict_lt`: strict inequality between the
  totalized right-hand side of Eq. (`H12.10`) and `frustumCurvedSurfaceArea 3 2 1 (1 / 6) (1 / 3)`.

## Source correspondence

* Section `\label{T20.3}`, Theorem 3.1 (`\label{TH4}` / `\label{H12.10}`, `Frustum.tex:360–373`):
  `erratum_thm_3_1_hypotheses_satisfied`, `erratum_thm_3_1_srivastava_diverges`,
  `erratum_thm_3_1_formula_strict_lt`.

## Formalization Notes

Documents and proves the counterexample for Item 1 of `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_07964

open MeasureTheory Polynomial
open scoped Interval Nat Real Topology

private lemma intervalIntegrable_inner_theta {F : ℝ × ℝ → ℝ} {β γ : ℝ}
    (hbg : β ≤ γ) (hcont : ContinuousOn F (Set.Icc β γ ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    IntervalIntegrable (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, F (r, θ)) volume β γ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : IntegrableOn F (Set.Ioc β γ ×ˢ Set.Ioc (-Real.pi) Real.pi) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  have hint_left := hint.integral_prod_left
  have hcongr : (fun r ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, F (r, θ)) =
      fun r ↦ ∫ θ in (-Real.pi)..Real.pi, F (r, θ) := by
    funext r
    exact (intervalIntegral.integral_of_le hpi).symm
  rw [hcongr] at hint_left
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hbg).mpr hint_left

/-! ### 1. Integral Representation of the Appell `F₂` Difference -/

private noncomputable def flatFrustumRatio (a b c r θ : ℝ) : ℝ :=
  c ^ 2 * r ^ 2 * (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)

private noncomputable def flatFrustumIntegrand (a b c r θ : ℝ) : ℝ :=
  Real.sqrt (1 + flatFrustumRatio a b c r θ) * r

private noncomputable def flatFrustumSeriesTerm (a b c : ℝ) (k : ℕ) (r θ : ℝ) : ℝ :=
  Ring.choose (1 / 2 : ℝ) k * r * flatFrustumRatio a b c r θ ^ k

private lemma flatFrustumRatio_abs_le_one {a b c β γ r θ : ℝ}
    (hb : 0 < b) (hba : b < a) (hβ_pos : 0 < β) (hr : r ∈ Set.Icc β γ)
    (hcr : c ^ 2 * γ ^ 2 < b ^ 2) :
    |flatFrustumRatio a b c r θ| ≤ 1 := by
  have hr_pos : 0 < r := hβ_pos.trans_le hr.1
  have hnn : 0 ≤ flatFrustumRatio a b c r θ := by
    rw [flatFrustumRatio]
    positivity
  have htrig : Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2 ≤ 1 / b ^ 2 := by
    have ha2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba.le
    have hcos : Real.cos θ ^ 2 / a ^ 2 ≤ Real.cos θ ^ 2 / b ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb) ha2
    calc
      Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2
          ≤ Real.cos θ ^ 2 / b ^ 2 + Real.sin θ ^ 2 / b ^ 2 := add_le_add hcos le_rfl
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) / b ^ 2 := (add_div _ _ _).symm
      _ = 1 / b ^ 2 := by rw [Real.cos_sq_add_sin_sq]
  have hrad : c ^ 2 * r ^ 2 ≤ c ^ 2 * γ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr.2 2) (sq_nonneg c)
  have hle : flatFrustumRatio a b c r θ ≤ 1 := by
    rw [flatFrustumRatio]
    calc
      c ^ 2 * r ^ 2 * (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)
          ≤ (c ^ 2 * γ ^ 2) * (1 / b ^ 2) :=
        mul_le_mul hrad htrig (by positivity) (by positivity)
      _ = c ^ 2 * γ ^ 2 / b ^ 2 := mul_one_div _ _
      _ ≤ 1 := (div_le_one (sq_pos_of_pos hb)).mpr hcr.le
  exact abs_le.mpr ⟨by linarith, hle⟩

private lemma flatFrustumSeriesTerm_theta_integral (a b c : ℝ) (hb : 0 < b) (hba : b < a)
    (k : ℕ) (r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, flatFrustumSeriesTerm a b c k r θ) =
      (Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
        c ^ (2 * k)) * r ^ (2 * k + 1) := by
  have hfac : ∀ θ : ℝ, flatFrustumSeriesTerm a b c k r θ =
      (Ring.choose (1 / 2 : ℝ) k * c ^ (2 * k) * r ^ (2 * k + 1)) *
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2) ^ k := fun θ ↦ by
    rw [flatFrustumSeriesTerm, flatFrustumRatio, mul_pow, mul_pow,
      ← pow_mul c 2 k, ← pow_mul r 2 k, pow_succ r (2 * k)]
    ring
  simp_rw [hfac]
  rw [intervalIntegral.integral_const_mul]
  have hθ := theorem_2_1_real (k : ℝ) hb hba.le
  simp_rw [Real.rpow_natCast] at hθ
  have ha_pow : a ^ (1 + 2 * (k : ℝ)) = a ^ (1 + 2 * k) := by
    rw [show (1 + 2 * (k : ℝ)) = ((1 + 2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [ha_pow] at hθ
  rw [hθ]
  ring

private lemma hasSum_appellF2_frustum_term {a b c r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hr_pos : 0 < r)
    (hcr : c ^ 2 * r ^ 2 < b ^ 2) :
    HasSum (fun k : ℕ ↦ (a * b) * Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
        (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))))))
      (b ^ 2 * r ^ 2 * Real.pi *
        Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
          (1 - b ^ 2 / a ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2)) := by
  let x : ℝ := 1 - b ^ 2 / a ^ 2
  let z : ℝ := -c ^ 2 * r ^ 2 / a ^ 2
  have hx_bounds := theorem_2_1_arg_bounds hb hba.le
  have hz_abs : |z| = c ^ 2 * r ^ 2 / a ^ 2 := by
    dsimp only [z]
    rw [abs_div, abs_of_pos (sq_pos_of_pos ha),
      show -c ^ 2 * r ^ 2 = -(c ^ 2 * r ^ 2) by ring, abs_neg,
      abs_of_pos (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hr_pos))]
  have hxz_norm : ‖x‖ + ‖z‖ < 1 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx_bounds.1, hz_abs]
    have hz_lt : c ^ 2 * r ^ 2 / a ^ 2 < b ^ 2 / a ^ 2 :=
      (div_lt_div_iff_of_pos_right (sq_pos_of_pos ha)).mpr hcr
    linarith
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx_bounds.1], hx_bounds.2⟩
  have h2f1_hasSum (k : ℕ) : HasSum (fun m : ℕ ↦
      ordinaryHypergeometricCoefficient ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 m * x ^ m)
      (ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x) := by
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ ((1 : ℝ) + (k : ℝ))
      (1 / 2 : ℝ) 1
    have hmem : x ∈ Metric.eball (0 : ℝ)
        (ordinaryHypergeometricSeries ℝ ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
        exact ENNReal.ofReal_lt_one.mpr hx_abs)
    simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
      (ordinaryHypergeometricSeries ℝ ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1).hasSum hmem
  have happell_prod : Summable (fun q : ℕ × ℕ ↦
      Hypergeometric.appellF2Term (1 : ℝ) (1 / 2) (-1 / 2) 1 2 x z (q.2, q.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr
      (Hypergeometric.summable_appellF2Term (1 : ℝ) (1 / 2) (-1 / 2) 1 2 hxz_norm)
  have happell_outer : Summable (fun k : ℕ ↦
      ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
        ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) *
      ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x) := by
    refine happell_prod.prod.congr fun k ↦ ?_
    rw [← ((h2f1_hasSum k).mul_left ((ascPochhammer ℝ k).eval 1 *
      (ascPochhammer ℝ k).eval (-1 / 2) /
      ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Hypergeometric.appellF2Term_def]
    dsimp only
    have h1km : (ascPochhammer ℝ (m + k)).eval (1 : ℝ) =
        (ascPochhammer ℝ k).eval (1 : ℝ) * (ascPochhammer ℝ m).eval (1 + (k : ℝ)) := by
      have h1 : (X + (k : ℝ[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
      rw [add_comm m k, ← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
      simp
    rw [h1km]
    simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
    ring
  have hsum_scaled := happell_outer.hasSum.mul_left (b ^ 2 * r ^ 2 * Real.pi)
  rw [← Hypergeometric.appellF2_eq_tsum_ordinaryHypergeometric 1 (1 / 2) (-1 / 2) 1 2
    hxz_norm] at hsum_scaled
  refine hsum_scaled.congr_fun fun k ↦ ?_
  have h2_eval : (ascPochhammer ℝ k).eval (2 : ℝ) = (1 + (k : ℝ)) * (k ! : ℝ) := by
    have h := ascPochhammer_eval_succ (S := ℝ) k (1 : ℝ)
    norm_num at h
    rw [h, mul_comm]
  have hsymm : ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 x =
      ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x := by
    simp only [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]
  have hpre : (a * b) * Ring.choose (1 / 2 : ℝ) k * (2 * Real.pi * b / a ^ (1 + 2 * k)) *
        (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))))) =
      b ^ 2 * r ^ 2 * Real.pi *
        ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
          ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) := by
    rw [ringChoose_one_half_eq_ascPochhammer, ascPochhammer_eval_one, h2_eval]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_ne : (1 + (k : ℝ)) ≠ 0 := by positivity
    have ha_ne : a ≠ 0 := ha.ne'
    have hpow_a : a ^ (1 + 2 * k) = a * (a ^ 2) ^ k := by rw [pow_add, pow_one, pow_mul]
    have hpow_r : r ^ (2 + 2 * k) = r ^ 2 * (r ^ 2) ^ k := by rw [pow_add, pow_mul]
    have hpow_c : c ^ (2 * k) = (c ^ 2) ^ k := by rw [pow_mul]
    have hpow_z : z ^ k = (-1 : ℝ) ^ k * (c ^ 2) ^ k * (r ^ 2) ^ k / (a ^ 2) ^ k := by
      dsimp only [z]
      rw [show (-c ^ 2 * r ^ 2 / a ^ 2 : ℝ) = ((-1 : ℝ) * c ^ 2 * r ^ 2) / a ^ 2 by ring,
        div_pow, mul_pow, mul_pow]
    rw [hpow_a, hpow_r, hpow_c, hpow_z]
    field_simp [ha_ne, hk_ne, hk1_ne]
  dsimp only [x] at hsymm ⊢
  rw [← hsymm]
  linear_combination
    ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2) * hpre

private theorem appellF2_diff_eq_integral {a b c β γ : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c)
    (hβ_pos : 0 < β) (hβγ : β < γ) (hcr : c ^ 2 * γ ^ 2 < b ^ 2) :
    b ^ 2 * γ ^ 2 * Real.pi *
        Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
          (1 - b ^ 2 / a ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2) -
      b ^ 2 * β ^ 2 * Real.pi *
        Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
          (1 - b ^ 2 / a ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2) =
      a * b * ∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi,
        Real.sqrt (1 + c ^ 2 * r ^ 2 *
          (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)) * r := by
  have ha : 0 < a := hb.trans hba
  have hγ_pos : 0 < γ := hβ_pos.trans hβγ
  have hcr_β : c ^ 2 * β ^ 2 < b ^ 2 := by
    have hle : c ^ 2 * β ^ 2 ≤ c ^ 2 * γ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le hβγ.le 2) (sq_nonneg c)
    exact hle.trans_lt hcr
  have h_bound_pt : ∀ (k : ℕ) (r : ℝ), r ∈ Set.Icc β γ → ∀ θ : ℝ,
      ‖flatFrustumSeriesTerm a b c k r θ‖ ≤ γ * |Ring.choose (1 / 2 : ℝ) k| := by
    intro k r hr θ
    have hr_nn : 0 ≤ r := hβ_pos.le.trans hr.1
    have hu : |flatFrustumRatio a b c r θ| ≤ 1 :=
      flatFrustumRatio_abs_le_one hb hba hβ_pos hr hcr
    rw [flatFrustumSeriesTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr_nn]
    calc
      |Ring.choose (1 / 2 : ℝ) k| * r * |flatFrustumRatio a b c r θ| ^ k
          ≤ |Ring.choose (1 / 2 : ℝ) k| * γ * 1 ^ k := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _))
          (pow_le_pow_left₀ (abs_nonneg _) hu k) (by positivity) (by positivity)
      _ = γ * |Ring.choose (1 / 2 : ℝ) k| := by ring
  have h_sum_inner : ∀ r ∈ Set.Icc β γ,
      HasSum (fun k : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, flatFrustumSeriesTerm a b c k r θ)
        (∫ θ in (-Real.pi)..Real.pi, flatFrustumIntegrand a b c r θ) := by
    intro r hr
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ γ * |Ring.choose (1 / 2 : ℝ) k|) ?_ ?_ ?_ intervalIntegrable_const ?_
    · intro k
      have hcont : Continuous (fun θ : ℝ ↦ flatFrustumSeriesTerm a b c k r θ) := by
        simp only [flatFrustumSeriesTerm, flatFrustumRatio]
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun θ _ ↦ h_bound_pt k r hr θ
    · exact Filter.Eventually.of_forall fun _ _ ↦
        Real.summable_abs_ringChoose_one_half.mul_left γ
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hu : |flatFrustumRatio a b c r θ| ≤ 1 :=
        flatFrustumRatio_abs_le_one hb hba hβ_pos hr hcr
      have hs := (hasSum_ringChoose_one_half_mul_pow_of_abs_le_one hu).mul_right r
      rw [flatFrustumIntegrand]
      refine hs.congr_fun fun k ↦ ?_
      rw [flatFrustumSeriesTerm]
      ring
  have h_sum_outer :
      HasSum (fun k : ℕ ↦ ∫ r in β..γ,
          ∫ θ in (-Real.pi)..Real.pi, flatFrustumSeriesTerm a b c k r θ)
        (∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi, flatFrustumIntegrand a b c r θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ (2 * Real.pi * γ) * |Ring.choose (1 / 2 : ℝ) k|) ?_ ?_ ?_
      intervalIntegrable_const ?_
    · intro k
      have hcont : Continuous (fun r : ℝ ↦
          ∫ θ in (-Real.pi)..Real.pi, flatFrustumSeriesTerm a b c k r θ) := by
        have hfn : (fun r : ℝ ↦
            ∫ θ in (-Real.pi)..Real.pi, flatFrustumSeriesTerm a b c k r θ) =
            fun r : ℝ ↦ (Ring.choose (1 / 2 : ℝ) k *
              ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
                ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
              c ^ (2 * k)) * r ^ (2 * k + 1) :=
          funext (flatFrustumSeriesTerm_theta_integral a b c hb hba k)
        rw [hfn]
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [Set.uIoc_of_le hβγ.le] at hr
      have hr_icc : r ∈ Set.Icc β γ := Set.Ioc_subset_Icc_self hr
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -Real.pi) (b := Real.pi) (C := γ * |Ring.choose (1 / 2 : ℝ) k|)
        (f := fun θ ↦ flatFrustumSeriesTerm a b c k r θ)
        (fun θ _ ↦ h_bound_pt k r hr_icc θ)
      have hpi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
        rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring, abs_of_pos (by positivity)]
      rw [hpi] at hle
      exact hle.trans_eq (by ring)
    · exact Filter.Eventually.of_forall fun _ _ ↦
        Real.summable_abs_ringChoose_one_half.mul_left (2 * Real.pi * γ)
    · refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [Set.uIoc_of_le hβγ.le] at hr
      exact h_sum_inner r (Set.Ioc_subset_Icc_self hr)
  let U : ℝ → ℕ → ℝ := fun r k ↦ (a * b) * Ring.choose (1 / 2 : ℝ) k *
    ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
    (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ)))))
  have h_int_sum : HasSum (fun k : ℕ ↦ U γ k - U β k)
      (a * b * ∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi, flatFrustumIntegrand a b c r θ) := by
    have hmul := h_sum_outer.mul_left (a * b)
    refine hmul.congr_fun fun k ↦ ?_
    have h_inner_fn : (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, flatFrustumSeriesTerm a b c k r θ) =
        fun r ↦ (Ring.choose (1 / 2 : ℝ) k *
          ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
            ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
          c ^ (2 * k)) * r ^ (2 * k + 1) :=
      funext (flatFrustumSeriesTerm_theta_integral a b c hb hba k)
    rw [h_inner_fn, intervalIntegral.integral_const_mul]
    have hr_int : (∫ r in β..γ, r ^ (2 * k + 1)) =
        (γ ^ (2 + 2 * k) - β ^ (2 + 2 * k)) / (2 * (1 + (k : ℝ))) := by
      have hp := integral_pow (2 * k + 1) (a := β) (b := γ)
      have hden : ((2 * k + 1 : ℕ) + 1 : ℝ) = 2 * (1 + (k : ℝ)) := by push_cast; ring
      have hexp : 2 * k + 1 + 1 = 2 + 2 * k := by omega
      rw [hp, hexp, hden]
    rw [hr_int]
    dsimp only [U]
    ring
  have hUγ := hasSum_appellF2_frustum_term ha hb hba hc hγ_pos hcr
  have hUβ := hasSum_appellF2_frustum_term ha hb hba hc hβ_pos hcr_β
  exact (hUγ.sub hUβ).unique h_int_sum

/-! ### 2. Counterexample to Unguarded Theorem 3.1 at `(3, 2, 1, 1 / 6, 1 / 3)` -/

/-- Verification that `(a, b, c, h, H) = (3, 2, 1, 1 / 6, 1 / 3)` satisfies every inequality and
radial identity explicitly stated in `Frustum.tex:372`. -/
theorem erratum_thm_3_1_hypotheses_satisfied :
    let a : ℝ := 3
    let b : ℝ := 2
    let c : ℝ := 1
    let h : ℝ := 1 / 6
    let H : ℝ := 1 / 3
    let β := frustumBeta c H
    let γ := frustumGamma c h
    (0 < h ∧ h < H ∧ H < c) ∧
      (0 < c ∧ c < b ∧ b < a) ∧
      β ^ 2 = 8 / 9 ∧
      γ ^ 2 = 35 / 36 ∧
      (0 < β ∧ β < γ ∧ γ < 1) ∧
      |1 - b ^ 2 / a ^ 2| < 1 ∧
      |-c ^ 2 * β ^ 2 / a ^ 2| < 1 ∧
      |-c ^ 2 * γ ^ 2 / a ^ 2| < 1 := by
  dsimp only
  have hβ2 : frustumBeta 1 (1 / 3) ^ 2 = 8 / 9 := by
    rw [frustumBeta_sq (by norm_num) (by norm_num)]
    norm_num
  have hγ2 : frustumGamma 1 (1 / 6) ^ 2 = 35 / 36 := by
    rw [frustumGamma_sq (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨hβ_pos, hβγ, hγ_lt, hx_lt, hβ_arg, hγ_arg⟩ :=
    frustum_stated_bounds (a := 3) (b := 2) (c := 1) (h := 1 / 6) (H := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    hβ2, hγ2, ⟨hβ_pos, hβγ, hγ_lt⟩, hx_lt, hβ_arg, hγ_arg⟩

/-- At `(a, b, c, h, H) = (3, 2, 1, 1 / 6, 1 / 3)`, both Srivastava $F^{(3)}$ triple
hypergeometric series at `γ = frustumGamma 1 (1 / 6)` and `β = frustumBeta 1 (1 / 3)` diverge. -/
theorem erratum_thm_3_1_srivastava_diverges :
    let a : ℝ := 3
    let b : ℝ := 2
    let c : ℝ := 1
    let β := frustumBeta c (1 / 3)
    let γ := frustumGamma c (1 / 6)
    ¬ Summable (Hypergeometric.srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2]
        ![1 / 2] ![1] ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
        (1 - b ^ 2 / a ^ 2) (γ ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2)) ∧
    ¬ Summable (Hypergeometric.srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2]
        ![1 / 2] ![1] ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
        (1 - b ^ 2 / a ^ 2) (β ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2)) := by
  dsimp only
  have hβ2 : frustumBeta 1 (1 / 3) ^ 2 = 8 / 9 := by
    rw [frustumBeta_sq (by norm_num) (by norm_num)]
    norm_num
  have hγ2 : frustumGamma 1 (1 / 6) ^ 2 = 35 / 36 := by
    rw [frustumGamma_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hγ2, hβ2]
  constructor
  · exact not_summable_srivastavaF3Term_frustum
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_summable_srivastavaF3Term_frustum
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Even under Lean's totalized `tsum` convention (which evaluates both divergent Srivastava
$F^{(3)}$ series to `0`), the closed-form expression at
`(a, b, c, h, H) = (3, 2, 1, 1 / 6, 1 / 3)` is strictly less than
`frustumCurvedSurfaceArea 3 2 1 (1 / 6) (1 / 3)`. -/
theorem erratum_thm_3_1_formula_strict_lt :
    let a : ℝ := 3
    let b : ℝ := 2
    let c : ℝ := 1
    let h : ℝ := 1 / 6
    let H : ℝ := 1 / 3
    let β := frustumBeta c H
    let γ := frustumGamma c h
    (b ^ 2 * γ ^ 2 * Real.pi *
        Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
          (1 - b ^ 2 / a ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2) +
      b ^ 2 * c ^ 2 * γ ^ 6 * Real.pi / (6 * a ^ 2) *
        Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
          (1 - b ^ 2 / a ^ 2) (γ ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2)) -
    (b ^ 2 * β ^ 2 * Real.pi *
        Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
          (1 - b ^ 2 / a ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2) +
      b ^ 2 * c ^ 2 * β ^ 6 * Real.pi / (6 * a ^ 2) *
        Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
          (1 - b ^ 2 / a ^ 2) (β ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2)) <
      frustumCurvedSurfaceArea a b c h H := by
  dsimp only
  obtain ⟨hdiv_γ, hdiv_β⟩ := erratum_thm_3_1_srivastava_diverges
  have hzero_γ : Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
      ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
      (1 - (2 : ℝ) ^ 2 / (3 : ℝ) ^ 2) (frustumGamma 1 (1 / 6) ^ 2)
      (-(1 : ℝ) ^ 2 * frustumGamma 1 (1 / 6) ^ 2 / (3 : ℝ) ^ 2) = 0 := by
    rw [Hypergeometric.srivastavaF3_def]
    exact tsum_eq_zero_of_not_summable hdiv_γ
  have hzero_β : Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
      ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
      (1 - (2 : ℝ) ^ 2 / (3 : ℝ) ^ 2) (frustumBeta 1 (1 / 3) ^ 2)
      (-(1 : ℝ) ^ 2 * frustumBeta 1 (1 / 3) ^ 2 / (3 : ℝ) ^ 2) = 0 := by
    rw [Hypergeometric.srivastavaF3_def]
    exact tsum_eq_zero_of_not_summable hdiv_β
  rw [hzero_γ, hzero_β, mul_zero, mul_zero, add_zero, add_zero]
  let β := frustumBeta 1 (1 / 3)
  let γ := frustumGamma 1 (1 / 6)
  have hβ2 : β ^ 2 = 8 / 9 := by
    rw [frustumBeta_sq (by norm_num) (by norm_num)]
    norm_num
  have hγ2 : γ ^ 2 = 35 / 36 := by
    rw [frustumGamma_sq (by norm_num) (by norm_num)]
    norm_num
  have hβ_pos : 0 < β := frustumBeta_pos (by norm_num) (by norm_num)
  have hβγ : β < γ := frustumBeta_lt_frustumGamma (by norm_num) (by norm_num) (by norm_num)
  have hγ_lt : γ < 1 := frustumGamma_lt_one (by norm_num) (by norm_num)
  have hcr : (1 : ℝ) ^ 2 * γ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [hγ2]
    norm_num
  rw [appellF2_diff_eq_integral (by norm_num) (by norm_num) (by norm_num) hβ_pos hβγ hcr,
    frustumCurvedSurfaceArea_eq_polar_integral_swap (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h_flat_inner_ub : ∀ r ∈ Set.Icc β γ,
      (∫ θ in (-Real.pi)..Real.pi,
        Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
          (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) * r) ≤
        2 * Real.pi * (5 / 4 : ℝ) := by
    intro r hr
    have hconst : (∫ _θ in (-Real.pi)..Real.pi, (5 / 4 : ℝ)) = 2 * Real.pi * (5 / 4 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    have hcont : Continuous (fun θ : ℝ ↦
        Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
          (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) * r) := by
      fun_prop
    refine intervalIntegral.integral_mono_on hpi (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ ?_
    have hr_nn : 0 ≤ r := hβ_pos.le.trans hr.1
    have hr_le : r ≤ 1 := (hr.2.trans_lt hγ_lt).le
    have htrig : Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2 ≤ 1 / 4 := by
      have hcos : Real.cos θ ^ 2 / 9 ≤ Real.cos θ ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
      have h1 : Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2 ≤
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) / 4 := by linarith
      rwa [Real.cos_sq_add_sin_sq] at h1
    have hinside : 1 + (1 : ℝ) ^ 2 * r ^ 2 *
        (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2) ≤ (5 / 4) ^ 2 := by
      have hr2 : (1 : ℝ) ^ 2 * r ^ 2 ≤ 1 := by nlinarith
      have hmul : (1 : ℝ) ^ 2 * r ^ 2 *
          (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2) ≤ 1 * (1 / 4) :=
        mul_le_mul hr2 htrig (by positivity) (by norm_num)
      linarith
    have hsqrt : Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
        (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) ≤ 5 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hinside⟩
    calc
      Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
          (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) * r
          ≤ (5 / 4) * 1 := mul_le_mul hsqrt hr_le hr_nn (by norm_num)
      _ = 5 / 4 := mul_one _
  have h_flat_outer_int : IntervalIntegrable
      (fun r ↦ ∫ θ in (-Real.pi)..Real.pi,
        Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
          (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) * r) volume β γ :=
    intervalIntegrable_inner_theta hβγ.le
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.sqrt (1 + (1 : ℝ) ^ 2 * p.1 ^ 2 *
          (Real.cos p.2 ^ 2 / (3 : ℝ) ^ 2 + Real.sin p.2 ^ 2 / (2 : ℝ) ^ 2)) * p.1).continuousOn)
  have h_flat_ub : (∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi,
      Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
        (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) * r) ≤
      (γ - β) * (2 * Real.pi * (5 / 4 : ℝ)) := by
    have hconst : (∫ _r in β..γ, 2 * Real.pi * (5 / 4 : ℝ)) =
        (γ - β) * (2 * Real.pi * (5 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hβγ.le h_flat_outer_int intervalIntegrable_const
      h_flat_inner_ub
  have h_frust_inner_lb : ∀ r ∈ Set.Icc β γ,
      2 * Real.pi * ((4 / 3 : ℝ) * β) ≤
        ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ := by
    intro r hr
    have hconst : (∫ _θ in (-Real.pi)..Real.pi, (4 / 3 : ℝ) * β) =
        2 * Real.pi * ((4 / 3 : ℝ) * β) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    have hcont : Continuous (fun θ : ℝ ↦ frustumIntegrand 3 2 1 r θ) := by
      simp_rw [frustumIntegrand_apply]
      fun_prop
    refine intervalIntegral.integral_mono_on hpi intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun θ _ ↦ ?_
    rw [frustumIntegrand_apply]
    have hr_nn : 0 ≤ r := hβ_pos.le.trans hr.1
    have hr2_ge : 8 / 9 ≤ r ^ 2 := by
      have hsq := pow_le_pow_left₀ hβ_pos.le hr.1 2
      rwa [hβ2] at hsq
    have h1r_pos : 0 < 1 - r ^ 2 := by
      have hr_lt : r < 1 := hr.2.trans_lt hγ_lt
      nlinarith
    have h1r_le : 1 - r ^ 2 ≤ 1 / 9 := by linarith
    have hrad_ge : 8 ≤ (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) := by
      rw [one_pow, one_mul, le_div_iff₀ h1r_pos]
      linarith
    have htrig_ge : 1 / 9 ≤ Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2 := by
      have hsin : Real.sin θ ^ 2 / 9 ≤ Real.sin θ ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
      have h1 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) / 9 ≤
          Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2 := by linarith
      rwa [Real.cos_sq_add_sin_sq] at h1
    have hinside : (4 / 3 : ℝ) ^ 2 ≤ 1 + (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
        (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2) := by
      have hmul : (8 : ℝ) * (1 / 9) ≤ (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
          (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2) :=
        mul_le_mul hrad_ge htrig_ge (by norm_num) (by positivity)
      linarith
    have hsqrt : 4 / 3 ≤ Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 / (1 - r ^ 2) *
        (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) :=
      Real.le_sqrt_of_sq_le hinside
    exact mul_le_mul hsqrt hr.1 hβ_pos.le (by positivity)
  have h_frust_outer_int : IntervalIntegrable
      (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ) volume β γ :=
    intervalIntegrable_inner_theta hβγ.le
      ((continuousOn_frustumIntegrand 3 2 1 (by linarith) hγ_lt).mono
        (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
  have h_frust_lb : (γ - β) * (2 * Real.pi * ((4 / 3 : ℝ) * β)) ≤
      ∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ := by
    have hconst : (∫ _r in β..γ, 2 * Real.pi * ((4 / 3 : ℝ) * β)) =
        (γ - β) * (2 * Real.pi * ((4 / 3 : ℝ) * β)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hβγ.le intervalIntegrable_const h_frust_outer_int
      h_frust_inner_lb
  have hgap_const : (5 / 4 : ℝ) < (4 / 3 : ℝ) * β := by
    have hsq_lt : (5 / 4 : ℝ) ^ 2 < ((4 / 3 : ℝ) * β) ^ 2 := by
      rw [mul_pow, hβ2]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hstrict : (γ - β) * (2 * Real.pi * (5 / 4 : ℝ)) <
      (γ - β) * (2 * Real.pi * ((4 / 3 : ℝ) * β)) := by
    have hgb : 0 < γ - β := sub_pos.mpr hβγ
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgap_const h2pi) hgb
  have hchain : (∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi,
      Real.sqrt (1 + (1 : ℝ) ^ 2 * r ^ 2 *
        (Real.cos θ ^ 2 / (3 : ℝ) ^ 2 + Real.sin θ ^ 2 / (2 : ℝ) ^ 2)) * r) <
      ∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand 3 2 1 r θ :=
    (h_flat_ub.trans_lt hstrict).trans_le h_frust_lb
  exact mul_lt_mul_of_pos_left hchain (by norm_num)

end Papers.arxiv_2210_07964
