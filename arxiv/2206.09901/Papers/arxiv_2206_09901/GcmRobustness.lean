module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v2, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09901.GcmRates

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.NevaiWeak
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Robustness of GCM Average-Case Rates to Overestimating `L`

Formalizes Remark 3.3 (`main.tex:446–448`) of Cunha, Gidel, Pedregosa, Scieur, and Paquette,
*Only Tails Matter: Average-Case Universality and Robustness in the Convex Regime*
(`arXiv:2206.09901v2`), under standard Lean axioms inside `namespace Papers.«arxiv-2206.09901»`.

When GCM(`α, β`) is run with an overestimated upper spectral endpoint `L' ≥ L` on a problem whose
expected spectral distribution `ν` satisfies `HasEdgeConcentration L τ ξ ν`:
* For every `L' ≥ L`, the weighted moment integral and all three expected convergence metrics remain
  `=O[Filter.atTop] (gcmAverageRate α β τ ξ l)` (and optimal GCM(`τ', ξ + l + 1`) with any
  `-1 < τ'` achieves the exact optimal rate `Θ(t ^ (-2 * (ξ + l + 1)))`, independent of `τ` and
  `τ'`).
* Whenever `L < L'` strictly, the true upper edge `L` maps strictly inside `(-1, 1)` (to
  `2 * L / L' - 1 < 1`), so the right-edge blowup at `u = 1` never occurs and the normalized
  integral satisfies `=Θ[Filter.atTop] (gcmOverestimateRate β ξ l)`, where
  `gcmOverestimateRate β ξ l t = t ^ (-2 * β) * jacobiWeightedL2Rate β (ξ + l) t`.
  Consequently, slow `α > τ + 1 / 2` rates strictly improve when `L' > L`.

## Main declarations

* `Optimization.gcmOverestimateRate`, `Optimization.gcmOverestimateRate_def`,
  `Optimization.gcmOverestimateRate_pos`, `Optimization.gcmOverestimateRate_isBigO_gcmAverageRate`.
* `Optimization.integral_betaSpectralDist_shiftedResidualJacobiPoly_overestimate_isTheta`,
  `Optimization.integral_shiftedResidualJacobiPoly_overestimate_isTheta`,
  `Optimization.integral_shiftedResidualJacobiPoly_overestimate_isBigO`,
  `Optimization.integral_shiftedResidualJacobiPoly_optimal_strict_overestimate_isTheta`,
  `Optimization.integral_shiftedResidualJacobiPoly_optimal_overestimate_isTheta`,
  `Optimization.expected_gcmIter_overestimate_rates_isBigO`,
  `Optimization.expected_gcmIter_strict_overestimate_rates`,
  `Optimization.expected_optimal_averageCase_overestimate_rates`,
  `Optimization.gcmOverestimateRate_isLittleO_of_slow_alpha`.

## Source correspondence

* `main.tex` (Section 3, Remark 3.3, lines 446–448):
  robustness of GCM's average-case convergence rates under overestimation `L' ≥ L` of the upper
  eigenvalue parameter `L`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Polynomial ProbabilityTheory Topology

namespace Papers.arxiv_2206_09901

namespace Optimization

/-! ### 1. Overestimated GCM Rate Function (`L < L'`) -/

/-- Exact asymptotic rate of GCM(`α, β`) on an edge-concentrated spectral distribution
`HasEdgeConcentration L τ ξ` when the algorithm's upper-edge parameter `L'` strictly exceeds `L`:
since `L` maps to `2 * L / L' - 1 ∈ (-1, 1)`, only the left-edge regime `β` vs `ξ + l + 1 / 2`
governs the rate, matching `t ^ (-2 * β) * jacobiWeightedL2Rate β (ξ + l) t`. -/
@[expose] def gcmOverestimateRate (β ξ : ℝ) (l t : ℕ) : ℝ :=
  if β < ξ + (l : ℝ) + 1 / 2 then (t : ℝ) ^ (-1 - 2 * β)
  else if β = ξ + (l : ℝ) + 1 / 2 then (t : ℝ) ^ (-1 - 2 * β) * Real.log t
  else (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1))

theorem gcmOverestimateRate_def (β ξ : ℝ) (l t : ℕ) :
    gcmOverestimateRate β ξ l t =
      if β < ξ + (l : ℝ) + 1 / 2 then (t : ℝ) ^ (-1 - 2 * β)
      else if β = ξ + (l : ℝ) + 1 / 2 then (t : ℝ) ^ (-1 - 2 * β) * Real.log t
      else (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := rfl

/-- Strict positivity of `gcmOverestimateRate β ξ l t` for `2 ≤ t`. -/
theorem gcmOverestimateRate_pos (β ξ : ℝ) (l : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    0 < gcmOverestimateRate β ξ l t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht_gt1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  rw [gcmOverestimateRate_def]; split_ifs
  · exact Real.rpow_pos_of_pos ht_pos _
  · exact mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.log_pos ht_gt1)
  · exact Real.rpow_pos_of_pos ht_pos _

private lemma gcmOverestimateRate_isTheta_mul_weightedL2Rate (β ξ : ℝ) (l : ℕ) :
    gcmOverestimateRate β ξ l =Θ[atTop] fun t : ℕ ↦
      (t : ℝ) ^ (-2 * β) * _root_.Polynomial.jacobiWeightedL2Rate β (ξ + (l : ℝ)) t := by
  refine EventuallyEq.isTheta ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  rcases lt_trichotomy β (ξ + (l : ℝ) + 1 / 2) with hlt | heq | hgt
  · rw [gcmOverestimateRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      _root_.Polynomial.jacobiWeightedL2Rate_of_lt hlt, ← Real.rpow_neg_one,
      ← Real.rpow_add ht_pos]
    congr 1; ring
  · rw [gcmOverestimateRate_def, ite_eq_right_iff.mpr fun h ↦ absurd heq h.ne,
      ite_eq_left_iff.mpr fun h ↦ absurd heq h,
      _root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half heq, ← Real.rpow_neg_one,
      ← mul_assoc, ← Real.rpow_add ht_pos]
    congr 2; ring
  · rw [gcmOverestimateRate_def, ite_eq_right_iff.mpr fun h ↦ absurd hgt h.asymm,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
      _root_.Polynomial.jacobiWeightedL2Rate_of_lt_add_half hgt, ← Real.rpow_add ht_pos]
    congr 1; ring

/-- Because `jacobiWeightedL2Rate α τ t ≥ 0`, `gcmOverestimateRate β ξ l` is always
`=O[Filter.atTop] (gcmAverageRate α β τ ξ l)`. -/
theorem gcmOverestimateRate_isBigO_gcmAverageRate (α β τ ξ : ℝ) (l : ℕ) :
    gcmOverestimateRate β ξ l =O[Filter.atTop] gcmAverageRate α β τ ξ l := by
  have h1 : (fun t : ℕ ↦
      (t : ℝ) ^ (-2 * β) * _root_.Polynomial.jacobiWeightedL2Rate β (ξ + (l : ℝ)) t) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-2 * β) *
        (_root_.Polynomial.jacobiWeightedL2Rate α τ t +
          _root_.Polynomial.jacobiWeightedL2Rate β (ξ + (l : ℝ)) t) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht
    have hL2_nn : 0 ≤ _root_.Polynomial.jacobiWeightedL2Rate β (ξ + (l : ℝ)) t :=
      (_root_.Polynomial.jacobiWeightedL2Rate_pos β (ξ + (l : ℝ)) ht).le
    have hL1_nn : 0 ≤ _root_.Polynomial.jacobiWeightedL2Rate α τ t :=
      (_root_.Polynomial.jacobiWeightedL2Rate_pos α τ ht).le
    have hpow_nn : 0 ≤ (t : ℝ) ^ (-2 * β) := Real.rpow_nonneg (Nat.cast_nonneg t) _
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg hpow_nn hL2_nn),
      Real.norm_of_nonneg (mul_nonneg hpow_nn (add_nonneg hL1_nn hL2_nn))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL1_nn) hpow_nn
  exact ((gcmOverestimateRate_isTheta_mul_weightedL2Rate β ξ l).isBigO.trans h1).trans
    (gcmAverageRate_isTheta_mul_weightedL2Rate α β τ ξ l).symm.isBigO

/-! ### 2. Jacobi Integral on `(-1, a]` (`-1 < a < 1`) and Strict Overestimate `Θ`-Rate -/

private lemma isTheta_inv_eval_neg_one_sq {α β : ℝ} (hβ : -1 < β) :
    (fun t : ℕ ↦ (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-2 * β) := by
  obtain ⟨c, C, hc, hC, hch⟩ := _root_.Polynomial.isTheta_ringChoose_add_nat_of_one_le hβ
  have hsq : ∀ t : ℕ, (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2 =
      ((Ring.choose ((t : ℝ) + β) t) ^ 2)⁻¹ := fun t ↦ by
    rw [_root_.Polynomial.eval_neg_one_jacobiPoly, inv_pow, mul_pow,
      show ((-1 : ℝ) ^ t) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
      one_mul, add_comm β (t : ℝ)]
  refine ⟨Asymptotics.IsBigO.of_bound (c ^ 2)⁻¹ ?_, Asymptotics.IsBigO.of_bound (C ^ 2) ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hcr : 0 < c * (t : ℝ) ^ β := mul_pos hc (Real.rpow_pos_of_pos ht_pos β)
    rw [hsq, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    refine (inv_anti₀ (pow_pos hcr 2) (pow_le_pow_left₀ hcr.le (hch t ht).1 2)).trans_eq ?_
    rw [mul_pow, mul_inv, ← Real.rpow_natCast ((t : ℝ) ^ β) 2, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_neg ht_pos.le]; congr 2; push_cast; ring
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hch_pos : 0 < Ring.choose ((t : ℝ) + β) t :=
      lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos ht_pos β)) (hch t ht).1
    rw [hsq, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      Real.norm_of_nonneg (by positivity)]
    have hinv := inv_anti₀ (pow_pos hch_pos 2) (pow_le_pow_left₀ hch_pos.le (hch t ht).2 2)
    have hpow : (t : ℝ) ^ (-2 * β) = C ^ 2 * ((C * (t : ℝ) ^ β) ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hC.ne'), one_mul,
        ← Real.rpow_natCast ((t : ℝ) ^ β) 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
      congr 1; push_cast; ring
    rw [hpow]; exact mul_le_mul_of_nonneg_left hinv (sq_nonneg C)

private lemma intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq {α β η : ℝ} (hη : -1 < η)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (n : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (1 + u) ^ η * ((_root_.Polynomial.jacobiPoly ℝ α β n).eval u) ^ 2)
      volume a b := by
  have hint_full : IntervalIntegrable
      (fun u : ℝ ↦ (1 + u) ^ η * ((_root_.Polynomial.jacobiPoly ℝ α β n).eval u) ^ 2)
      volume (-1) 1 :=
    ((TauCeti.intervalIntegrable_sub_const_rpow hη (-1) (-1) 1).congr_ae
      (ae_of_all _ fun u ↦ by simp [sub_neg_eq_add, add_comm])).mul_continuousOn
      ((_root_.Polynomial.jacobiPoly ℝ α β n).continuous.pow 2).continuousOn
  refine hint_full.mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact Set.Icc_subset_Icc ha hb

private lemma integral_one_add_rpow_mul_jacobiPoly_sq_Icc_of_lt_one_isTheta {α β η a : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hη : -1 < η) (ha_gt : -1 < a) (ha_lt : a < 1) :
    (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..a,
        (1 + u) ^ η * ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2) =Θ[atTop]
      _root_.Polynomial.jacobiWeightedL2Rate β η := by
  let J := _root_.Polynomial.jacobiPoly ℝ α β
  let f : ℕ → ℝ → ℝ := fun t u ↦ (1 + u) ^ η * ((J t).eval u) ^ 2
  change (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..a, f t u) =Θ[atTop] _
  have hI_nonneg : ∀ u v : ℝ, -1 ≤ u → u ≤ v → ∀ t, 0 ≤ ∫ x in u..v, f t x := fun u v hu huv t ↦
    intervalIntegral.integral_nonneg huv fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hu, hx.1]) _) (sq_nonneg _)
  have hsplit_le : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 → ∀ t,
      ∫ x in (-1 : ℝ)..u, f t x ≤ ∫ x in (-1 : ℝ)..v, f t x := fun u v hu huv hv t ↦
    intervalIntegral.integral_mono_interval le_rfl hu huv
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (sq_nonneg _))
      (intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl (hu.trans huv) hv t)
  have hsub_int : ∀ u v : ℝ, -1 < u → u < v → v < 1 →
      (fun t : ℕ ↦ ∫ x in u..v, f t x) =Θ[atTop] fun t : ℕ ↦ ((t : ℝ))⁻¹ :=
    fun u v hu huv hv ↦ by
      let ratio : ℝ → ℝ := fun x ↦ (1 - x) ^ (-α) * (1 + x) ^ (η - β)
      have hcont_w : ∀ r₁ r₂ : ℝ,
          ContinuousOn (fun x : ℝ ↦ (1 - x) ^ r₁ * (1 + x) ^ r₂) (Set.Icc u v) :=
        fun r₁ r₂ x hx ↦
          (((continuousAt_const.sub continuousAt_id).rpow_const
              (Or.inl (show (1 : ℝ) - x ≠ 0 by linarith [hv, hx.2]))).mul
            ((continuousAt_const.add continuousAt_id).rpow_const
              (Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [hu, hx.1])))).continuousWithinAt
      have hcont_r : ContinuousOn ratio (Set.Icc u v) := hcont_w (-α) (η - β)
      obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, le_rfl, huv.le⟩ hcont_r
      obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, le_rfl, huv.le⟩ hcont_r
      have hmin_pos : 0 < ratio xmin :=
        mul_pos (Real.rpow_pos_of_pos (by linarith [hv, hxmin.2]) _)
          (Real.rpow_pos_of_pos (by linarith [hu, hxmin.1]) _)
      have hint_w : ∀ t, IntervalIntegrable
          (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * ((J t).eval x) ^ 2) volume u v := fun t ↦
        ((hcont_w α β).mul
          ((J t).continuous.pow 2).continuousOn).intervalIntegrable_of_Icc huv.le
      have hint_f : ∀ t, IntervalIntegrable (f t) volume u v := fun t ↦
        intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη hu.le huv.le hv.le t
      have hw_eq : ∀ t, ∀ x ∈ Set.Icc u v,
          f t x = ratio x * ((1 - x) ^ α * (1 + x) ^ β * ((J t).eval x) ^ 2) := fun t x hx ↦ by
        have h1 : (1 - x) ^ (-α) * (1 - x) ^ α = 1 := by
          rw [← Real.rpow_add (by linarith [hv, hx.2]), neg_add_cancel, Real.rpow_zero]
        have h2 : (1 + x) ^ (η - β) * (1 + x) ^ β = (1 + x) ^ η := by
          rw [← Real.rpow_add (by linarith [hu, hx.1]), sub_add_cancel]
        dsimp [f, ratio]
        calc (1 + x) ^ η * (J t).eval x ^ 2
            = 1 * (1 + x) ^ η * (J t).eval x ^ 2 := by rw [one_mul]
          _ = ((1 - x) ^ (-α) * (1 - x) ^ α) * ((1 + x) ^ (η - β) * (1 + x) ^ β) *
                (J t).eval x ^ 2 := by rw [h1, h2]
          _ = _ := by ring
      have hw_nn : ∀ t, ∀ x ∈ Set.Icc u v,
          0 ≤ (1 - x) ^ α * (1 + x) ^ β * ((J t).eval x) ^ 2 := fun _ x hx ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hv, hx.2]) _)
          (Real.rpow_nonneg (by linarith [hu, hx.1]) _)) (sq_nonneg _)
      have hf_nn : ∀ t, 0 ≤ ∫ x in u..v, f t x := fun t ↦ hI_nonneg u v hu.le huv.le t
      have hwn_nn : ∀ t, 0 ≤ ∫ x in u..v,
          (1 - x) ^ α * (1 + x) ^ β * ((J t).eval x) ^ 2 := fun t ↦
        intervalIntegral.integral_nonneg huv.le (hw_nn t)
      have hsand : (fun t : ℕ ↦ ∫ x in u..v, f t x) =Θ[atTop]
          fun t : ℕ ↦ ∫ x in u..v, (1 - x) ^ α * (1 + x) ^ β * ((J t).eval x) ^ 2 := by
        refine ⟨Asymptotics.IsBigO.of_bound (ratio xmax) (Eventually.of_forall fun t ↦ ?_),
          Asymptotics.IsBigO.of_bound (ratio xmin)⁻¹ (Eventually.of_forall fun t ↦ ?_)⟩
        · rw [Real.norm_of_nonneg (hf_nn t), Real.norm_of_nonneg (hwn_nn t),
            ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on huv.le (hint_f t) ((hint_w t).const_mul _)
            fun x hx ↦ (hw_eq t x hx) ▸ mul_le_mul_of_nonneg_right (hmax hx) (hw_nn t x hx)
        · rw [Real.norm_of_nonneg (hwn_nn t), Real.norm_of_nonneg (hf_nn t),
            le_inv_mul_iff₀ hmin_pos, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on huv.le ((hint_w t).const_mul _) (hint_f t)
            fun x hx ↦ (hw_eq t x hx) ▸ mul_le_mul_of_nonneg_right (hmin hx) (hw_nn t x hx)
      exact hsand.trans (_root_.Polynomial.integral_jacobiWeight_mul_Icc_isTheta hα hβ hu huv hv).1
  have h0_theta :=
    (_root_.Polynomial.integral_one_add_rpow_mul_jacobiPoly_sq_Icc_neg_one_zero_isTheta hα hβ hη).1
  have hinv_le_rate : (fun t : ℕ ↦ ((t : ℝ))⁻¹) =O[atTop]
      _root_.Polynomial.jacobiWeightedL2Rate β η := by
    rcases lt_trichotomy β (η + 1 / 2) with hlt | heq | hgt
    · rw [show _root_.Polynomial.jacobiWeightedL2Rate β η = fun t : ℕ ↦ ((t : ℝ))⁻¹ from
          funext (_root_.Polynomial.jacobiWeightedL2Rate_of_lt hlt)]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr
        (Real.exp_one_lt_three.le.trans (by exact_mod_cast ht))
      rw [_root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half heq, one_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (zero_le_one.trans hlog1))]
      exact le_mul_of_one_le_right (inv_nonneg.mpr ht_pos.le) hlog1
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
      rw [_root_.Polynomial.jacobiWeightedL2Rate_of_lt_add_half hgt, one_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  rcases le_or_gt a 0 with ha_le0 | ha_pos
  · have hup : (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..a, f t u) =O[atTop]
        _root_.Polynomial.jacobiWeightedL2Rate β η := by
      refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)).trans h0_theta.1
      rw [one_mul, Real.norm_of_nonneg (hI_nonneg (-1) a le_rfl ha_gt.le t),
        Real.norm_of_nonneg (hI_nonneg (-1) 0 le_rfl (by norm_num) t)]
      exact hsplit_le a 0 ha_gt.le ha_le0 zero_le_one t
    have hlo : _root_.Polynomial.jacobiWeightedL2Rate β η =O[atTop]
        fun t : ℕ ↦ ∫ u in (-1 : ℝ)..a, f t u := by
      by_cases hlt : β < η + 1 / 2
      · let c₀ : ℝ := (-1 + a) / 2
        have hc₀_gt : -1 < c₀ := by dsimp [c₀]; linarith
        have hc₀_lt : c₀ < a := by dsimp [c₀]; linarith
        have hinv := hsub_int c₀ a hc₀_gt hc₀_lt (ha_le0.trans_lt zero_lt_one)
        rw [show _root_.Polynomial.jacobiWeightedL2Rate β η = fun t : ℕ ↦ ((t : ℝ))⁻¹ from
          funext (_root_.Polynomial.jacobiWeightedL2Rate_of_lt hlt)]
        refine hinv.2.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_))
        rw [one_mul, Real.norm_of_nonneg (hI_nonneg c₀ a hc₀_gt.le hc₀_lt.le t),
          Real.norm_of_nonneg (hI_nonneg (-1) a le_rfl ha_gt.le t)]
        exact intervalIntegral.integral_mono_interval hc₀_gt.le hc₀_lt.le le_rfl
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (sq_nonneg _))
          (intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl ha_gt.le
            (ha_le0.trans zero_le_one) t)
      · have hge : η + 1 / 2 ≤ β := le_of_not_gt hlt
        rcases ha_le0.lt_or_eq with ha_lt0 | rfl
        · have hadd : ∀ t : ℕ, (∫ u in (-1 : ℝ)..a, f t u) + (∫ u in a..0, f t u) =
              ∫ u in (-1 : ℝ)..0, f t u := fun t ↦
            intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl ha_gt.le
                (ha_lt0.le.trans zero_le_one) t)
              (intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη ha_gt.le ha_lt0.le
                zero_le_one t)
          have hinv_o : (fun t : ℕ ↦ ((t : ℝ))⁻¹) =o[atTop]
              _root_.Polynomial.jacobiWeightedL2Rate β η := by
            rcases hge.lt_or_eq with hgt | heq
            · rw [show _root_.Polynomial.jacobiWeightedL2Rate β η =
                    fun t : ℕ ↦ (t : ℝ) ^ (2 * (β - η - 1)) from
                  funext (_root_.Polynomial.jacobiWeightedL2Rate_of_lt_add_half hgt)]
              have hp : (-1 : ℝ) < 2 * (β - η - 1) := by linarith
              rw [Asymptotics.isLittleO_iff_tendsto' ((eventually_ge_atTop (1 : ℕ)).mono
                fun t ht h0 ↦ absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne')]
              refine (tendsto_rpow_neg_atTop (sub_pos.mpr hp) |>.comp
                tendsto_natCast_atTop_atTop).congr' ?_
              filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
              have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
              dsimp only [Function.comp_def]
              rw [← Real.rpow_neg_one (t : ℝ), div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
                ← Real.rpow_add ht_pos]; congr 1; ring
            · rw [show _root_.Polynomial.jacobiWeightedL2Rate β η =
                    fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log t from
                  funext (_root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half heq.symm)]
              rw [Asymptotics.isLittleO_iff_tendsto' ((eventually_ge_atTop (2 : ℕ)).mono
                fun t ht h0 ↦ by
                  have hpos : 0 < ((t : ℝ))⁻¹ * Real.log t :=
                    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
                      (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))
                  exact absurd h0 hpos.ne')]
              refine (Real.tendsto_log_atTop.inv_tendsto_atTop.comp
                tendsto_natCast_atTop_atTop).congr' ?_
              filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht
              have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
              have hlog_ne : Real.log t ≠ 0 :=
                (Real.log_pos (Nat.one_lt_cast.mpr (by omega))).ne'
              dsimp only [Function.comp_def, Pi.inv_apply]
              field_simp [ht_ne, hlog_ne]
          have ho_tail : (fun t : ℕ ↦ ∫ u in a..0, f t u) =o[atTop]
              _root_.Polynomial.jacobiWeightedL2Rate β η :=
            (hsub_int a 0 ha_gt ha_lt0 zero_lt_one).1.trans_isLittleO hinv_o
          have h0_sub : (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..0, f t u) =O[atTop]
              fun t : ℕ ↦ ∫ u in (-1 : ℝ)..a, f t u := by
            have htail_small :=
              (ho_tail.trans_isBigO h0_theta.2).bound (by norm_num : (0 : ℝ) < 1 / 2)
            refine Asymptotics.IsBigO.of_bound 2 ?_
            filter_upwards [htail_small] with t ht
            have hnn_a := hI_nonneg (-1) a le_rfl ha_gt.le t
            have hnn_0 := hI_nonneg (-1) 0 le_rfl (by norm_num) t
            have hnn_tail := hI_nonneg a 0 ha_gt.le ha_lt0.le t
            rw [Real.norm_of_nonneg hnn_tail, Real.norm_of_nonneg hnn_0] at ht
            rw [Real.norm_of_nonneg hnn_0, Real.norm_of_nonneg hnn_a]
            linarith [hadd t]
          exact h0_theta.2.trans h0_sub
        · exact h0_theta.2
    exact ⟨hup, hlo⟩
  · have hadd : ∀ t : ℕ, ∫ u in (-1 : ℝ)..a, f t u =
        (∫ u in (-1 : ℝ)..0, f t u) + ∫ u in (0 : ℝ)..a, f t u := fun t ↦
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl (by norm_num) zero_le_one t)
        (intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη
          (by norm_num) ha_pos.le ha_lt.le t)).symm
    have h0a := (hsub_int 0 a (by norm_num) ha_pos ha_lt).1
    refine ⟨?_, ?_⟩
    · rw [funext hadd]
      exact h0_theta.1.add (h0a.trans hinv_le_rate)
    · refine h0_theta.2.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_))
      rw [one_mul, Real.norm_of_nonneg (hI_nonneg (-1) 0 le_rfl (by norm_num) t),
        Real.norm_of_nonneg (hI_nonneg (-1) a le_rfl ha_gt.le t)]
      exact hsplit_le 0 a (by norm_num) ha_pos.le ha_lt.le t

private lemma jacobiPoly_sq_uniform_le_on_Icc {α β c b : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hc : -1 < c) (hcb : c ≤ b) (hb : b < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∀ u ∈ Set.Icc c b,
      ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2 ≤ K * ((t : ℝ))⁻¹ := by
  obtain ⟨cE, CE, hcE, hCE, hE⟩ :=
    _root_.Polynomial.eventually_jacobiLiouvilleEnergy_le_of_mem_Icc hα hβ
  obtain ⟨cQ, _, hcQ, _, NQ, _, hQ_all⟩ :=
    _root_.Polynomial.exists_jacobiLiouvilleQ_lower_and_gronwall_bound α β
  let θ₁ : ℝ := Real.arccos b
  let θ₂ : ℝ := Real.arccos c
  have hθ₁_pos : 0 < θ₁ := Real.arccos_pos.mpr hb
  have hθ₂_lt : θ₂ < Real.pi := Real.arccos_lt_pi.mpr hc
  have hθ₁₂ : θ₁ ≤ θ₂ := Real.arccos_le_arccos hcb
  have hsin_lo : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₁_pos)
      (by linarith [hθ₁₂, hθ₂_lt, Real.pi_pos])
  have hcos_lo : 0 < Real.cos (θ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁_pos, hθ₁₂], by linarith [hθ₂_lt]⟩
  let Ms : ℝ := max 1 (Real.sin (θ₁ / 2) ^ (-(2 * α + 1)))
  let Mc : ℝ := max 1 (Real.cos (θ₂ / 2) ^ (-(2 * β + 1)))
  have hMs : 0 < Ms := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMc : 0 < Mc := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let cm : ℝ := max cE cQ
  let N₀ : ℕ := max NQ (max (⌈cm / θ₁⌉₊ + 1) (⌈cm / (Real.pi - θ₂)⌉₊ + 1))
  refine ⟨Ms * Mc * CE, by positivity, ?_⟩
  filter_upwards [hE, eventually_ge_atTop N₀] with t hEt ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hcm1 : cm / (t : ℝ) ≤ θ₁ := by
    rw [div_le_iff₀ ht_pos]
    have h1 : (⌈cm / θ₁⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 1)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)))
    have h2 : cm / θ₁ ≤ (t : ℝ) := (Nat.le_ceil _).trans h1
    exact ((div_le_iff₀ hθ₁_pos).mp h2).trans_eq (mul_comm _ _)
  have hcm2 : θ₂ ≤ Real.pi - cm / (t : ℝ) := by
    have h1 : (⌈cm / (Real.pi - θ₂)⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)))
    have h2 : cm / (Real.pi - θ₂) ≤ (t : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : cm / (t : ℝ) ≤ Real.pi - θ₂ :=
      (div_le_iff₀ ht_pos).mpr (((div_le_iff₀ (sub_pos.mpr hθ₂_lt)).mp h2).trans_eq (mul_comm _ _))
    linarith
  obtain ⟨_, hQ_lo, _, _⟩ := hQ_all t (le_trans (le_max_left _ _) ht)
  intro u hu
  let θ : ℝ := Real.arccos u
  have hθ_sub : θ ∈ Set.Icc θ₁ θ₂ := ⟨Real.arccos_le_arccos hu.2, Real.arccos_le_arccos hu.1⟩
  have hθ_cE : θ ∈ Set.Icc (cE / (t : ℝ)) (Real.pi - cE / (t : ℝ)) :=
    ⟨(div_le_div_of_nonneg_right (le_max_left cE cQ) ht_pos.le).trans (hcm1.trans hθ_sub.1),
     hθ_sub.2.trans (hcm2.trans
       (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left cE cQ) ht_pos.le) _))⟩
  have hθ_cQ : θ ∈ Set.Icc (cQ / (t : ℝ)) (Real.pi - cQ / (t : ℝ)) :=
    ⟨(div_le_div_of_nonneg_right (le_max_right cE cQ) ht_pos.le).trans (hcm1.trans hθ_sub.1),
     hθ_sub.2.trans (hcm2.trans
       (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_right cE cQ) ht_pos.le) _))⟩
  have hQ_pos : 0 ≤ _root_.Polynomial.jacobiLiouvilleQ α β t θ := by
    linarith [hQ_lo θ hθ_cQ, sq_nonneg (t : ℝ)]
  have hu2_le : (_root_.Polynomial.liouvilleJacobi α β t θ) ^ 2 ≤ CE * ((t : ℝ))⁻¹ :=
    (_root_.Polynomial.sq_liouvilleJacobi_le_energy hQ_pos).trans
      ((hEt θ hθ_cE).trans_eq (div_eq_mul_inv CE _))
  have hs_ge : Real.sin (θ₁ / 2) ≤ Real.sin (θ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₁_pos, Real.pi_pos])
      (by linarith [hθ_sub.2, hθ₂_lt]) (div_le_div_of_nonneg_right hθ_sub.1 zero_le_two)
  have hc_ge : Real.cos (θ₂ / 2) ≤ Real.cos (θ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (half_pos (hθ₁_pos.trans_le hθ_sub.1)).le
      (by linarith [hθ₂_lt]) (div_le_div_of_nonneg_right hθ_sub.2 zero_le_two)
  have hs_pos : 0 < Real.sin (θ / 2) := hsin_lo.trans_le hs_ge
  have hc_pos : 0 < Real.cos (θ / 2) := hcos_lo.trans_le hc_ge
  have hs_inv : Real.sin (θ / 2) ^ (-(2 * α + 1)) ≤ Ms := by
    rcases le_total 0 (-(2 * α + 1)) with hp | hp
    · exact (Real.rpow_le_rpow hs_pos.le (Real.sin_le_one _) hp).trans
        (by rw [Real.one_rpow]; exact le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hsin_lo hs_ge hp).trans (le_max_right _ _)
  have hc_inv : Real.cos (θ / 2) ^ (-(2 * β + 1)) ≤ Mc := by
    rcases le_total 0 (-(2 * β + 1)) with hp | hp
    · exact (Real.rpow_le_rpow hc_pos.le (Real.cos_le_one _) hp).trans
        (by rw [Real.one_rpow]; exact le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hcos_lo hc_ge hp).trans (le_max_right _ _)
  have hcos_u : Real.cos θ = u := Real.cos_arccos (by linarith [hc, hu.1]) (by linarith [hb, hu.2])
  have hw_eq : (Real.sin (θ / 2) ^ (α + 1 / 2)) ^ 2 * (Real.cos (θ / 2) ^ (β + 1 / 2)) ^ 2 *
      ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2 =
      (_root_.Polynomial.liouvilleJacobi α β t θ) ^ 2 := by
    rw [_root_.Polynomial.liouvilleJacobi_def, hcos_u]; ring
  have hs_sq_pos : 0 < (Real.sin (θ / 2) ^ (α + 1 / 2)) ^ 2 :=
    pow_pos (Real.rpow_pos_of_pos hs_pos _) 2
  have hc_sq_pos : 0 < (Real.cos (θ / 2) ^ (β + 1 / 2)) ^ 2 :=
    pow_pos (Real.rpow_pos_of_pos hc_pos _) 2
  have hs_eq : ((Real.sin (θ / 2) ^ (α + 1 / 2)) ^ 2)⁻¹ = Real.sin (θ / 2) ^ (-(2 * α + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg hs_pos.le]
    congr 1; push_cast; ring
  have hc_eq : ((Real.cos (θ / 2) ^ (β + 1 / 2)) ^ 2)⁻¹ = Real.cos (θ / 2) ^ (-(2 * β + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le, ← Real.rpow_neg hc_pos.le]
    congr 1; push_cast; ring
  calc ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2
      = ((Real.sin (θ / 2) ^ (α + 1 / 2)) ^ 2)⁻¹ * ((Real.cos (θ / 2) ^ (β + 1 / 2)) ^ 2)⁻¹ *
          (_root_.Polynomial.liouvilleJacobi α β t θ) ^ 2 := by
        rw [← hw_eq]; field_simp [hs_sq_pos.ne', hc_sq_pos.ne']
    _ = Real.sin (θ / 2) ^ (-(2 * α + 1)) * Real.cos (θ / 2) ^ (-(2 * β + 1)) *
          (_root_.Polynomial.liouvilleJacobi α β t θ) ^ 2 := by rw [hs_eq, hc_eq]
    _ ≤ Ms * Mc * (CE * ((t : ℝ))⁻¹) := by gcongr
    _ = (Ms * Mc * CE) * ((t : ℝ))⁻¹ := by ring

private lemma integral_sub_rpow_mul_one_add_rpow_mul_jacobiPoly_sq_isTheta
    {α β τ η b : ℝ} (hα : -1 < α) (hβ : -1 < β) (hτ : -1 < τ) (hη : -1 < η)
    (hb_gt : -1 < b) (hb_lt : b < 1) :
    (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..b,
        (b - u) ^ τ * (1 + u) ^ η * ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2) =Θ[atTop]
      _root_.Polynomial.jacobiWeightedL2Rate β η := by
  let J := _root_.Polynomial.jacobiPoly ℝ α β
  let g : ℕ → ℝ → ℝ := fun t u ↦ (b - u) ^ τ * (1 + u) ^ η * ((J t).eval u) ^ 2
  let c : ℝ := (-1 + b) / 2
  have hc1 : -1 < c := by dsimp [c]; linarith
  have hc2 : c < b := by dsimp [c]; linarith
  have hcont_b : ContinuousOn (fun u : ℝ ↦ (b - u) ^ τ) (Set.Icc (-1) c) := fun u hu ↦
    ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (show b - u ≠ 0 by linarith [hc2, hu.2]))).continuousWithinAt
  obtain ⟨umin, humin, hmin_b⟩ := isCompact_Icc.exists_isMinOn ⟨-1, le_rfl, hc1.le⟩ hcont_b
  obtain ⟨umax, _, hmax_b⟩ := isCompact_Icc.exists_isMaxOn ⟨-1, le_rfl, hc1.le⟩ hcont_b
  have hm_pos : 0 < (b - umin) ^ τ := Real.rpow_pos_of_pos (by linarith [hc2, humin.2]) _
  have hcont_r : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ η) (Set.Icc c b) := fun u hu ↦
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (show 1 + u ≠ 0 by linarith [hc1, hu.1]))).continuousWithinAt
  have hcont_b_uIcc : ContinuousOn (fun u : ℝ ↦ (b - u) ^ τ) (Set.uIcc (-1) c) :=
    (Set.uIcc_of_le hc1.le).symm ▸ hcont_b
  have hint_l : ∀ t, IntervalIntegrable (g t) volume (-1) c := fun t ↦
    ((intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl hc1.le (hc2.le.trans hb_lt.le) t
      ).mul_continuousOn hcont_b_uIcc).congr_ae (ae_of_all _ fun u ↦ by dsimp [g]; ring)
  have hcont_r_uIcc : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ η) (Set.uIcc c b) :=
    (Set.uIcc_of_le hc2.le).symm ▸ hcont_r
  have hint_r : ∀ t, IntervalIntegrable (g t) volume c b := fun t ↦
    ((TauCeti.intervalIntegrable_sub_rpow hτ c b).mul_continuousOn
      (hcont_r_uIcc.mul ((J t).continuous.pow 2).continuousOn)).congr_ae
      (ae_of_all _ fun u ↦ by dsimp [g]; ring)
  have hL_nn : ∀ t, 0 ≤ ∫ u in (-1 : ℝ)..c, g t u := fun t ↦
    intervalIntegral.integral_nonneg hc1.le fun u hu ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hc2, hu.2]) _)
        (Real.rpow_nonneg (by linarith [hu.1]) _)) (sq_nonneg _)
  have hR_nn : ∀ t, 0 ≤ ∫ u in c..b, g t u := fun t ↦
    intervalIntegral.integral_nonneg hc2.le fun u hu ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
        (Real.rpow_nonneg (by linarith [hc1, hu.1]) _)) (sq_nonneg _)
  have hL0_nn : ∀ t, 0 ≤ ∫ u in (-1 : ℝ)..c, (1 + u) ^ η * ((J t).eval u) ^ 2 := fun t ↦
    intervalIntegral.integral_nonneg hc1.le fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (sq_nonneg _)
  have hL_theta : (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..c, g t u) =Θ[atTop]
      _root_.Polynomial.jacobiWeightedL2Rate β η := by
    have hL0 := integral_one_add_rpow_mul_jacobiPoly_sq_Icc_of_lt_one_isTheta hα hβ hη hc1
      (hc2.trans hb_lt)
    refine Asymptotics.IsTheta.trans ⟨Asymptotics.IsBigO.of_bound ((b - umax) ^ τ)
        (Eventually.of_forall fun t ↦ ?_),
      Asymptotics.IsBigO.of_bound ((b - umin) ^ τ)⁻¹ (Eventually.of_forall fun t ↦ ?_)⟩ hL0
    · rw [Real.norm_of_nonneg (hL_nn t), Real.norm_of_nonneg (hL0_nn t),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hc1.le (hint_l t)
        ((intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl hc1.le
          (hc2.le.trans hb_lt.le) t).const_mul _) fun u hu ↦ ?_
      dsimp [g]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hmax_b hu)
        (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (sq_nonneg _))
    · rw [Real.norm_of_nonneg (hL0_nn t), Real.norm_of_nonneg (hL_nn t),
        le_inv_mul_iff₀ hm_pos, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hc1.le
        ((intervalIntegrable_one_add_rpow_mul_jacobiPoly_sq hη le_rfl hc1.le
          (hc2.le.trans hb_lt.le) t).const_mul _) (hint_l t) fun u hu ↦ ?_
      dsimp [g]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hmin_b hu)
        (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (sq_nonneg _))
  obtain ⟨K, hK, hbd_r⟩ := jacobiPoly_sq_uniform_le_on_Icc hα hβ hc1 hc2.le hb_lt
  have hint_weight_r : IntervalIntegrable (fun u : ℝ ↦ (b - u) ^ τ * (1 + u) ^ η) volume c b :=
    (TauCeti.intervalIntegrable_sub_rpow hτ c b).mul_continuousOn hcont_r_uIcc
  have hI_r_nn : 0 ≤ ∫ u in c..b, (b - u) ^ τ * (1 + u) ^ η :=
    intervalIntegral.integral_nonneg hc2.le fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
        (Real.rpow_nonneg (by linarith [hc1, hu.1]) _)
  have hR_bigO_inv : (fun t : ℕ ↦ ∫ u in c..b, g t u) =O[atTop] fun t : ℕ ↦ ((t : ℝ))⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (K * ∫ u in c..b, (b - u) ^ τ * (1 + u) ^ η) ?_
    filter_upwards [hbd_r, eventually_ge_atTop (1 : ℕ)] with t htu ht1
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_of_nonneg (hR_nn t), Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc ∫ u in c..b, g t u
        ≤ ∫ u in c..b, (K * ((t : ℝ))⁻¹) * ((b - u) ^ τ * (1 + u) ^ η) :=
          intervalIntegral.integral_mono_on hc2.le (hint_r t) (hint_weight_r.const_mul _)
            fun u hu ↦ by
              dsimp [g]
              rw [mul_comm (K * ((t : ℝ))⁻¹)]
              exact mul_le_mul_of_nonneg_left (htu u hu)
                (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
                  (Real.rpow_nonneg (by linarith [hc1, hu.1]) _))
      _ = (K * ∫ u in c..b, (b - u) ^ τ * (1 + u) ^ η) * ((t : ℝ))⁻¹ := by
          rw [intervalIntegral.integral_const_mul]; ring
  have hinv_le_rate : (fun t : ℕ ↦ ((t : ℝ))⁻¹) =O[atTop]
      _root_.Polynomial.jacobiWeightedL2Rate β η := by
    rcases lt_trichotomy β (η + 1 / 2) with hlt | heq | hgt
    · rw [show _root_.Polynomial.jacobiWeightedL2Rate β η = fun t : ℕ ↦ ((t : ℝ))⁻¹ from
          funext (_root_.Polynomial.jacobiWeightedL2Rate_of_lt hlt)]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr
        (Real.exp_one_lt_three.le.trans (by exact_mod_cast ht))
      rw [_root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half heq, one_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (zero_le_one.trans hlog1))]
      exact le_mul_of_one_le_right (inv_nonneg.mpr ht_pos.le) hlog1
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
      rw [_root_.Polynomial.jacobiWeightedL2Rate_of_lt_add_half hgt, one_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hsplit : (fun t : ℕ ↦ ∫ u in (-1 : ℝ)..b, g t u) =
      fun t : ℕ ↦ (∫ u in (-1 : ℝ)..c, g t u) + ∫ u in c..b, g t u := funext fun t ↦
    (intervalIntegral.integral_add_adjacent_intervals (hint_l t) (hint_r t)).symm
  rw [hsplit]
  refine ⟨hL_theta.1.add (hR_bigO_inv.trans hinv_le_rate), ?_⟩
  refine hL_theta.2.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_))
  rw [one_mul, Real.norm_of_nonneg (hL_nn t), Real.norm_of_nonneg (add_nonneg (hL_nn t) (hR_nn t))]
  linarith [hR_nn t]

/-- Two-sided `Θ`-asymptotics on `betaSpectralDist L τ ξ` when GCM(`α, β`) strictly overestimates
the upper eigenvalue bound (`L < L'`). -/
theorem integral_betaSpectralDist_shiftedResidualJacobiPoly_overestimate_isTheta
    {L L' τ ξ α β : ℝ} (hL : 0 < L) (hLL' : L < L') (hτ : -1 < τ) (hξ : -1 < ξ)
    (hα : -1 < α) (hβ : -1 < β) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly L' α β t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) =Θ[Filter.atTop]
      gcmOverestimateRate β ξ l := by
  have hL' : 0 < L' := hL.trans hLL'
  set cL' : ℝ := L' / 2; have hcL' : 0 < cL' := by positivity
  set b' : ℝ := 2 * L / L' - 1
  have hb'_gt : -1 < b' := by dsimp [b']; linarith [div_pos (mul_pos two_pos hL) hL']
  have hb'_lt : b' < 1 := by
    dsimp [b']
    have : 2 * L / L' < 2 := (div_lt_iff₀ hL').mpr (by linarith)
    linarith
  set Z : ℝ := L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1)
  have hZ : 0 < Z := mul_pos (Real.rpow_pos_of_pos hL _)
    (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith))
  set K : ℝ := cL' ^ (ξ + (l : ℝ) + τ + 1) / Z
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos hcL' _) hZ
  let φ : ℝ → ℝ := fun u ↦ cL' * (1 + u)
  have hφ_img : φ '' Set.Ioo (-1 : ℝ) b' = Set.Ioo 0 L := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, φ, cL', b']
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦ hux ▸ ⟨by nlinarith, ?_⟩, fun ⟨hx0, hxL⟩ ↦ ?_⟩
    · have h2L : (L' / 2) * (1 + (2 * L / L' - 1)) = L := by field_simp [hL'.ne']; ring
      nlinarith
    · refine ⟨2 * x / L' - 1, ⟨?_, ?_⟩, by field_simp [hL'.ne']; ring⟩
      · linarith [div_pos (mul_pos two_pos hx0) hL']
      · linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxL two_pos) hL']
  have hφ_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) b', HasDerivWithinAt φ cL' (Set.Ioo (-1) b') u :=
    fun u _ ↦ (((hasDerivAt_id u).const_add 1).const_mul cL').hasDerivWithinAt.congr_deriv (by ring)
  have hφ_inj : Set.InjOn φ (Set.Ioo (-1 : ℝ) b') := fun _ _ _ _ h ↦ by
    linarith [mul_left_cancel₀ hcL'.ne' h]
  have hB_eq : (fun t : ℕ ↦ ∫ x,
        ((Polynomial.shiftedResidualJacobiPoly L' α β t).eval x) ^ 2 * x ^ l
          ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) =
      fun t : ℕ ↦ K * (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2 *
        ∫ u in (-1 : ℝ)..b', (b' - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) *
          ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2 := funext fun t ↦ by
    let P := Polynomial.shiftedResidualJacobiPoly L' α β t
    let J := _root_.Polynomial.jacobiPoly ℝ α β t
    rw [ProbabilityTheory.integral_betaSpectralDist_eq hL hτ hξ, smul_eq_mul, ← hφ_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj,
      intervalIntegral.integral_of_le hb'_gt.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hbu : 0 < b' - u := sub_pos.mpr hu.2
    have hφ_pow : φ u ^ ξ * φ u ^ l = cL' ^ (ξ + (l : ℝ)) * (1 + u) ^ (ξ + (l : ℝ)) := by
      rw [← Real.rpow_natCast (φ u) l, ← Real.rpow_add (mul_pos hcL' h1u),
        Real.mul_rpow hcL'.le h1u.le]
    have hLφ : (L - φ u) ^ τ = cL' ^ τ * (b' - u) ^ τ := by
      rw [show L - φ u = cL' * (b' - u) by dsimp [φ, cL', b']; field_simp [hL'.ne']; ring,
        Real.mul_rpow hcL'.le hbu.le]
    have hP : P.eval (φ u) = (J.eval (-1))⁻¹ * J.eval u := by
      dsimp [P, J]; rw [Polynomial.shiftedResidualJacobiPoly_def, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_comp]; congr 2
      simp only [φ, cL', _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, _root_.Polynomial.eval_one]
      field_simp [hL'.ne']; ring
    have hcL_pow : cL' * (cL' ^ (ξ + (l : ℝ)) * cL' ^ τ) = cL' ^ (ξ + (l : ℝ) + τ + 1) := by
      nth_rw 1 [← Real.rpow_one cL']; rw [← mul_assoc, ← Real.rpow_add hcL', ← Real.rpow_add hcL']
      congr 1; ring
    rw [smul_eq_mul, abs_of_pos hcL']
    change Z⁻¹ * (cL' * (φ u ^ ξ * (L - φ u) ^ τ * ((P.eval (φ u)) ^ 2 * φ u ^ l))) = _
    rw [hLφ, hP, mul_pow,
      show Z⁻¹ * (cL' * (φ u ^ ξ * (cL' ^ τ * (b' - u) ^ τ) *
          (((J.eval (-1))⁻¹) ^ 2 * (J.eval u) ^ 2 * φ u ^ l))) =
        Z⁻¹ * ((cL' * ((φ u ^ ξ * φ u ^ l) * cL' ^ τ)) * ((J.eval (-1))⁻¹) ^ 2 *
          ((b' - u) ^ τ * (J.eval u) ^ 2)) by ring,
      hφ_pow, show cL' * ((cL' ^ (ξ + (l : ℝ)) * (1 + u) ^ (ξ + (l : ℝ))) * cL' ^ τ) =
        (cL' * (cL' ^ (ξ + (l : ℝ)) * cL' ^ τ)) * (1 + u) ^ (ξ + (l : ℝ)) by ring,
      hcL_pow]
    dsimp only [K, J]; rw [div_eq_mul_inv]; ring
  rw [hB_eq]
  have hξl : -1 < ξ + (l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hJ := integral_sub_rpow_mul_one_add_rpow_mul_jacobiPoly_sq_isTheta hα hβ hτ hξl
    hb'_gt hb'_lt
  have hN := (isTheta_inv_eval_neg_one_sq (α := α) hβ).const_mul_left hK.ne'
  exact (hN.mul hJ).trans (gcmOverestimateRate_isTheta_mul_weightedL2Rate β ξ l).symm

/-- Two-sided `Θ`-asymptotics on general edge-concentrated spectral measures `ν` when GCM(`α, β`)
strictly overestimates the upper eigenvalue parameter (`L < L'`). -/
theorem integral_shiftedResidualJacobiPoly_overestimate_isTheta {L L' τ ξ α β : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (hLL' : L < L')
    (hα : -1 < α) (hβ : -1 < β) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly L' α β t).eval x) ^ 2 * x ^ l ∂ν)
      =Θ[Filter.atTop] gcmOverestimateRate β ξ l :=
  ProbabilityTheory.isTheta_of_betaSpectralDist hν
    (fun t ↦ ((Polynomial.shiftedResidualJacobiPoly L' α β t).continuous.pow 2).mul
      (continuous_pow l))
    (fun _ _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 l))
    (integral_betaSpectralDist_shiftedResidualJacobiPoly_overestimate_isTheta
      hν.L_pos hLL' hν.τ_gt hν.ξ_gt hα hβ l)

/-- Universal overestimation robustness (`L ≤ L'`): for any edge-concentrated spectral measure `ν`,
overestimating `L` by any `L' ≥ L` preserves the upper bound `=O[atTop] (gcmAverageRate α β τ ξ l)`.
-/
theorem integral_shiftedResidualJacobiPoly_overestimate_isBigO {L L' τ ξ α β : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (hLL' : L ≤ L')
    (hα : -1 < α) (hβ : -1 < β) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly L' α β t).eval x) ^ 2 * x ^ l ∂ν)
      =O[Filter.atTop] gcmAverageRate α β τ ξ l := by
  rcases hLL'.lt_or_eq with hlt | rfl
  · exact (integral_shiftedResidualJacobiPoly_overestimate_isTheta hν hlt hα hβ l).1.trans
      (gcmOverestimateRate_isBigO_gcmAverageRate α β τ ξ l)
  · exact (integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta hν hα hβ l).1

/-- Optimal-rate preservation under strict overestimation (`L < L'`): for **any** `-1 < τ'`,
GCM(`τ', ξ + l + 1`) with overestimated `L' > L` achieves `Θ(t ^ (-2 * (ξ + l + 1)))`,
regardless of `τ` and `τ'`. -/
theorem integral_shiftedResidualJacobiPoly_optimal_strict_overestimate_isTheta
    {L L' τ ξ τ' : ℝ} {ν : Measure ℝ} (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν)
    (hLL' : L < L') (hτ' : -1 < τ') (l : ℕ) :
    (fun t : ℕ ↦ ∫ x,
        ((Polynomial.shiftedResidualJacobiPoly L' τ' (ξ + (l : ℝ) + 1) t).eval x) ^ 2 * x ^ l ∂ν)
      =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := by
  have hβ : -1 < ξ + (l : ℝ) + 1 := by linarith [hν.ξ_gt, Nat.cast_nonneg (α := ℝ) l]
  have hrate : gcmOverestimateRate (ξ + (l : ℝ) + 1) ξ l =
      fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := funext fun t ↦ by
    rw [gcmOverestimateRate_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_right_iff.mpr fun h ↦ by linarith]
  simpa only [hrate] using
    integral_shiftedResidualJacobiPoly_overestimate_isTheta hν hLL' hτ' hβ l

/-- Optimal-rate preservation under overestimation (`L ≤ L'`): for any `-1 < τ'` with
`L < L' ∨ τ' ≤ τ + 1` (in particular `τ' = τ`), GCM(`τ', ξ + l + 1`) achieves
`Θ(t ^ (-2 * (ξ + l + 1)))`. -/
theorem integral_shiftedResidualJacobiPoly_optimal_overestimate_isTheta
    {L L' τ ξ τ' : ℝ} {ν : Measure ℝ} (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν)
    (hLL' : L ≤ L') (hτ' : -1 < τ') (hdom : L < L' ∨ τ' ≤ τ + 1) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x,
        ((Polynomial.shiftedResidualJacobiPoly L' τ' (ξ + (l : ℝ) + 1) t).eval x) ^ 2 * x ^ l ∂ν)
      =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := by
  rcases hLL'.lt_or_eq with hlt | rfl
  · exact integral_shiftedResidualJacobiPoly_optimal_strict_overestimate_isTheta hν hlt hτ' l
  · have hτ'_le : τ' ≤ τ + 1 := hdom.resolve_left (lt_irrefl L)
    have hβ : -1 < ξ + (l : ℝ) + 1 := by linarith [hν.ξ_gt, Nat.cast_nonneg (α := ℝ) l]
    have hrate : gcmAverageRate τ' (ξ + (l : ℝ) + 1) τ ξ l =
        fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := funext fun t ↦ by
      rw [gcmAverageRate_of_supercritical (Or.inr (by linarith)),
        max_eq_right (by linarith)]; ring_nf
    exact hrate ▸ integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta hν hτ' hβ l

/-- End-to-end random quadratic robustness under any overestimation `L ≤ L'` (Remark 3.3):
expected objective gap (`l = 1`), squared gradient norm (`l = 2`), and squared iterate distance
(`l = 0`) remain `=O[Filter.atTop] (gcmAverageRate α β τ ξ l)`. -/
theorem expected_gcmIter_overestimate_rates_isBigO {Ω : Type*} [MeasureSpace Ω] {d : ℕ}
    (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef)
    (hH_meas : AEMeasurable H ℙ) {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L L' τ ξ α β : ℝ} (hLL' : L ≤ L') (hα : -1 < α) (hβ : -1 < β)
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ gcmIter (H ω) (xStar ω) L' α β (x₀ ω) t
    ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
        =O[Filter.atTop] gcmAverageRate α β τ ξ 1) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ)
        =O[Filter.atTop] gcmAverageRate α β τ ξ 2) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ)
        =O[Filter.atTop] gcmAverageRate α β τ ξ 0) := by
  intro x
  let P : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly L' α β
  let ν := ProbabilityTheory.expectedSpectralDist hd H hH
  have hL' : 0 < L' := hν.L_pos.trans_le hLL'
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  have hx_poly : ∀ t ω, x t ω - xStar ω =
      _root_.Polynomial.aeval (H ω).toEuclideanLin (P t) (x₀ ω - xStar ω) := fun t ω ↦
    gcmIter_eq_aeval_shiftedResidualJacobiPoly (H ω) (xStar ω) hL' hα hβ (x₀ ω) t
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2 / 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 1 ∂ν from
      funext fun t ↦ by
        simp only [quadObj_at_xStar, sub_zero, pow_one]
        exact ProbabilityTheory.expected_quadObj_eq hd hH hH_meas x t (P t) (hx_poly t) hv_meas
          hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_overestimate_isBigO hν hLL' hα hβ 1).const_mul_left
      ((d : ℝ) * R ^ 2 / 2)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 2 ∂ν from
      funext fun t ↦ ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas x t (P t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_overestimate_isBigO hν hLL' hα hβ 2).const_mul_left
      ((d : ℝ) * R ^ 2)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 0 ∂ν from
      funext fun t ↦ by
        simp only [pow_zero, mul_one]
        exact ProbabilityTheory.expected_sq_norm_sub_eq hd hH hH_meas x t (P t) (hx_poly t)
          hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_overestimate_isBigO hν hLL' hα hβ 0).const_mul_left
      ((d : ℝ) * R ^ 2)

/-- End-to-end exact `=Θ[Filter.atTop]` rates for random SPD quadratics when GCM(`α, β`) strictly
overestimates the upper eigenvalue parameter (`L < L'`). -/
theorem expected_gcmIter_strict_overestimate_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ}
    (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef)
    (hH_meas : AEMeasurable H ℙ) {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ} (hR : R ≠ 0)
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L L' τ ξ α β : ℝ} (hLL' : L < L') (hα : -1 < α) (hβ : -1 < β)
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ gcmIter (H ω) (xStar ω) L' α β (x₀ ω) t
    ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
        =Θ[Filter.atTop] gcmOverestimateRate β ξ 1) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] gcmOverestimateRate β ξ 2) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] gcmOverestimateRate β ξ 0) := by
  intro x
  let P : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly L' α β
  let ν := ProbabilityTheory.expectedSpectralDist hd H hH
  have hL' : 0 < L' := hν.L_pos.trans hLL'
  have hdR_ne : (d : ℝ) * R ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero 2 hR)
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  have hx_poly : ∀ t ω, x t ω - xStar ω =
      _root_.Polynomial.aeval (H ω).toEuclideanLin (P t) (x₀ ω - xStar ω) := fun t ω ↦
    gcmIter_eq_aeval_shiftedResidualJacobiPoly (H ω) (xStar ω) hL' hα hβ (x₀ ω) t
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2 / 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 1 ∂ν from
      funext fun t ↦ by
        simp only [quadObj_at_xStar, sub_zero, pow_one]
        exact ProbabilityTheory.expected_quadObj_eq hd hH hH_meas x t (P t) (hx_poly t) hv_meas
          hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_overestimate_isTheta hν hLL' hα hβ 1).const_mul_left
      (div_ne_zero hdR_ne two_ne_zero)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 2 ∂ν from
      funext fun t ↦ ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas x t (P t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_overestimate_isTheta hν hLL' hα hβ 2).const_mul_left
      hdR_ne
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 0 ∂ν from
      funext fun t ↦ by
        simp only [pow_zero, mul_one]
        exact ProbabilityTheory.expected_sq_norm_sub_eq hd hH hH_meas x t (P t) (hx_poly t)
          hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_overestimate_isTheta hν hLL' hα hβ 0).const_mul_left
      hdR_ne

/-- End-to-end optimal-rate preservation under overestimation `L ≤ L'`: for `-1 < τ'` with
`τ' ≤ τ + 1` (or for **any** `-1 < τ'` when `L < L'`), GCM(`τ', ξ + 2`) and GCM(`τ', ξ + 3`)
attain `Θ(t ^ (-2 * (ξ + 2)))` and `Θ(t ^ (-2 * (ξ + 3)))`. -/
theorem expected_optimal_averageCase_overestimate_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ}
    (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef)
    (hH_meas : AEMeasurable H ℙ) {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ} (hR : R ≠ 0)
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L L' τ ξ τ' : ℝ} (hLL' : L ≤ L') (hτ' : -1 < τ') (hdom : L < L' ∨ τ' ≤ τ + 1)
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    ((fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) L' τ' (ξ + 2) (x₀ ω) t) -
          quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =Θ[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2))) ∧
    ((fun t : ℕ ↦
        ∫ ω, ‖quadGrad (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) L' τ' (ξ + 3) (x₀ ω) t)‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 3))) := by
  have hL' : 0 < L' := hν.L_pos.trans_le hLL'
  have hdR_ne : (d : ℝ) * R ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero 2 hR)
  have hξ2 : -1 < ξ + 2 := by linarith [hν.ξ_gt]
  have hξ3 : -1 < ξ + 3 := by linarith [hν.ξ_gt]
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  let ν := ProbabilityTheory.expectedSpectralDist hd H hH
  let P₁ : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly L' τ' (ξ + 2)
  let P₂ : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly L' τ' (ξ + 3)
  let x₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ gcmIter (H ω) (xStar ω) L' τ' (ξ + 2) (x₀ ω) t
  let x₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ gcmIter (H ω) (xStar ω) L' τ' (ξ + 3) (x₀ ω) t
  have h1_thm : (fun t : ℕ ↦ ∫ x, ((P₁ t).eval x) ^ 2 * x ^ 1 ∂ν) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2)) := by
    simpa only [P₁, Nat.cast_one, show ξ + (1 : ℝ) + 1 = ξ + 2 by ring] using
      integral_shiftedResidualJacobiPoly_optimal_overestimate_isTheta hν hLL' hτ' hdom 1
  have h2_thm : (fun t : ℕ ↦ ∫ x, ((P₂ t).eval x) ^ 2 * x ^ 2 ∂ν) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 3)) := by
    simpa only [P₂, Nat.cast_ofNat, show ξ + (2 : ℝ) + 1 = ξ + 3 by ring] using
      integral_shiftedResidualJacobiPoly_optimal_overestimate_isTheta hν hLL' hτ' hdom 2
  have hp1 : ∀ t ω, x₁ t ω - xStar ω =
      _root_.Polynomial.aeval (H ω).toEuclideanLin (P₁ t) (x₀ ω - xStar ω) := fun t ω ↦
    gcmIter_eq_aeval_shiftedResidualJacobiPoly (H ω) (xStar ω) hL' hτ' hξ2 (x₀ ω) t
  have hp2 : ∀ t ω, x₂ t ω - xStar ω =
      _root_.Polynomial.aeval (H ω).toEuclideanLin (P₂ t) (x₀ ω - xStar ω) := fun t ω ↦
    gcmIter_eq_aeval_shiftedResidualJacobiPoly (H ω) (xStar ω) hL' hτ' hξ3 (x₀ ω) t
  have h_eq1 : (fun t : ℕ ↦
      ∫ ω, (quadObj (H ω) (xStar ω) (x₁ t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
      fun t : ℕ ↦ ((d : ℝ) * R ^ 2 / 2) * ∫ lam, ((P₁ t).eval lam) ^ 2 * lam ^ 1 ∂ν :=
    funext fun t ↦ by
      simp only [quadObj_at_xStar, sub_zero, pow_one]
      exact ProbabilityTheory.expected_quadObj_eq hd hH hH_meas x₁ t (P₁ t) (hp1 t) hv_meas
        hv_int hIndep hcov fun m _ ↦ hH_int m
  have h_eq2 : (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x₂ t ω)‖ ^ 2 ∂ℙ) =
      fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P₂ t).eval lam) ^ 2 * lam ^ 2 ∂ν :=
    funext fun t ↦ ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas x₂ t (P₂ t)
      (hp2 t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m
  refine ⟨?_, ?_⟩
  · change (fun t : ℕ ↦
      ∫ ω, (quadObj (H ω) (xStar ω) (x₁ t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =Θ[atTop] _
    rw [h_eq1]
    exact h1_thm.const_mul_left (div_ne_zero hdR_ne two_ne_zero)
  · change (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x₂ t ω)‖ ^ 2 ∂ℙ) =Θ[atTop] _
    rw [h_eq2]
    exact h2_thm.const_mul_left hdR_ne

/-- Strict rate improvement under `L < L'` when right-edge `α` is slow (`τ + 1 / 2 < α` and
`-ξ - l < α - β - τ`): `gcmOverestimateRate β ξ l` is strictly `o` compared to
`gcmAverageRate α β τ ξ l`. -/
theorem gcmOverestimateRate_isLittleO_of_slow_alpha {α β τ ξ : ℝ} {l : ℕ}
    (hα : τ + 1 / 2 < α) (hξ : -ξ - (l : ℝ) < α - β - τ) :
    gcmOverestimateRate β ξ l =o[Filter.atTop] gcmAverageRate α β τ ξ l := by
  have hsup : gcmAverageRate α β τ ξ l =
      fun t : ℕ ↦ (t : ℝ) ^ (2 * (max (α - β - τ) (-ξ - (l : ℝ)) - 1)) :=
    funext (gcmAverageRate_of_supercritical (Or.inl hα))
  have hmax : max (α - β - τ) (-ξ - (l : ℝ)) = α - β - τ := max_eq_left hξ.le
  rw [hsup, hmax]
  have hrpow_o : ∀ a b : ℝ, a < b →
      (fun t : ℕ ↦ (t : ℝ) ^ a) =o[atTop] fun t : ℕ ↦ (t : ℝ) ^ b := fun a b hab ↦ by
    rw [Asymptotics.isLittleO_iff_tendsto' ((eventually_ge_atTop (1 : ℕ)).mono
      fun t ht h0 ↦ absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne')]
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab) |>.comp tendsto_natCast_atTop_atTop).congr'
      ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; congr 1; ring
  have hlt1 : -1 - 2 * β < 2 * (α - β - τ - 1) := by linarith
  rcases lt_trichotomy β (ξ + (l : ℝ) + 1 / 2) with hlt | heq | hgt
  · rw [show gcmOverestimateRate β ξ l = fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β) from
        funext fun t ↦ by rw [gcmOverestimateRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]]
    exact hrpow_o _ _ hlt1
  · rw [show gcmOverestimateRate β ξ l = fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β) * Real.log t from
        funext fun t ↦ by
          rw [gcmOverestimateRate_def, ite_eq_right_iff.mpr fun h ↦ absurd heq h.ne,
            ite_eq_left_iff.mpr fun h ↦ absurd heq h]]
    have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (2 * (α - β - τ - 1) - (-1 - 2 * β)) /
        2 by linarith)).comp_tendsto tendsto_natCast_atTop_atTop
    have h2 : (fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β) *
        (t : ℝ) ^ ((2 * (α - β - τ - 1) - (-1 - 2 * β)) / 2)) =o[atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (2 * (α - β - τ - 1)) := by
      refine (hrpow_o (-1 - 2 * β + (2 * (α - β - τ - 1) - (-1 - 2 * β)) / 2)
        (2 * (α - β - τ - 1)) (by linarith)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    exact ((Asymptotics.isBigO_refl (fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β)) atTop).mul_isLittleO
      hlog).trans h2
  · rw [show gcmOverestimateRate β ξ l = fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) from
        funext fun t ↦ by
          rw [gcmOverestimateRate_def, ite_eq_right_iff.mpr fun h ↦ absurd hgt h.asymm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']]
    exact hrpow_o _ _ (by linarith)

end Optimization

end Papers.arxiv_2206_09901

end
