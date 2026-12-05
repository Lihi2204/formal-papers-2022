/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14151.APriori

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Step 1 Window Lower Bound, Norm Inflation (Theorem 1.1), and Hadamard Ill-Posedness

This module completes the proof of Theorem 1.1 and Remark 1.1 in `arXiv:2204.14151`:

1. **Step 1 (window lower bound for `u`)**: `exists_step1_window_lower_bound`, combining the
   Duhamel formula `\eqref{l6}`, the commutator bound `\eqref{g2}`, the `F`-block bound
   `\eqref{g3}`, and Step 2 (`exists_step2_dpNonlinE_diff_le`) to lower-bound
   `‖u(t)‖_{B^1_{∞, 1}}` by `t ∑_{j ∈ ℕ(n)} 2^j ‖Δ_{j+1} E(ρ₀)‖_{L^∞}` minus higher-order error
   terms.
2. **Universal-solution norm inflation (standard axioms)**:
   `norm_inflation_twoComponentDP_velocity_forall`,
   `norm_inflation_twoComponentDP_hamiltonian_forall`, and
   `norm_inflation_twoComponentDP_forall`, proving norm inflation for every solution
   `(u, ρ) ∈ C([0, 1]; H³ × H²)` under standard Lean axioms alone.
3. **Theorem 1.1 and Remark 1.1 (Hadamard ill-posedness)**:
   `norm_inflation_twoComponentDP_velocity`, `norm_inflation_twoComponentDP_hamiltonian`,
   `norm_inflation_twoComponentDP`, `hadamard_illPosedness_twoComponentDP_hamiltonian`, and
   `hadamard_illPosedness_twoComponentDP`, establishing both
   existence and uniqueness of the solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` on `[0, 1]` and norm
   inflation / discontinuity of the data-to-solution map at `(0, 0)` in
   `B^1_{∞, 1}(ℝ) × B^0_{∞, 1}(ℝ)`.

## Main declarations

* `Papers.arxiv_2204_14151.exists_step1_window_lower_bound`
* `Papers.arxiv_2204_14151.norm_inflation_twoComponentDP_velocity_forall`,
  `Papers.arxiv_2204_14151.norm_inflation_twoComponentDP_hamiltonian_forall`,
  `Papers.arxiv_2204_14151.norm_inflation_twoComponentDP_forall`
* `Papers.arxiv_2204_14151.norm_inflation_twoComponentDP_velocity`,
  `Papers.arxiv_2204_14151.norm_inflation_twoComponentDP_hamiltonian`,
  `Papers.arxiv_2204_14151.norm_inflation_twoComponentDP`,
  `Papers.arxiv_2204_14151.hadamard_illPosedness_twoComponentDP_hamiltonian`,
  `Papers.arxiv_2204_14151.hadamard_illPosedness_twoComponentDP`

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 1 Theorem 1.1
  `\label{th1}` and Remark 1.1, Section 3.2 `\eqref{m}`, `\eqref{m1}`, and Step 1).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff ENNReal NNReal Real SchwartzMap

private lemma lp_eq_of_toDistr_eq'' {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure ℝ)} (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

/-! ### 1. Step 1: Lower Bound for `‖u(t)‖_{B^1_{∞, 1}}` -/

private lemma continuous_realHkToLinfty {k : ℕ} (hk : 1 ≤ k) :
    Continuous (realHkToLinfty hk) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have hsub : realHkToLinfty hk u - realHkToLinfty hk v = realHkToLinfty hk (u - v) :=
    lp_eq_of_toDistr_eq'' <| by
      rw [Lp.toTemperedDistribution_sub, toTempDist_realHkToLinfty, toTempDist_realHkToLinfty,
        toTempDist_realHkToLinfty, map_sub]
  rw [hsub]
  exact (norm_realHkToLinfty_le hk (u - v)).trans (lInftyNormHk_le_norm hk (u - v))

private lemma continuous_besov_block {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (k : ℕ) :
    Continuous (fun f : TauCeti.BesovSpace ℂ paperChi s p q ↦ f.block k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (s * (k : ℝ)) := by positivity
  refine LipschitzWith.continuous (K := ⟨((2 : ℝ) ^ (s * (k : ℝ)))⁻¹, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖f.block k - g.block k‖ ≤ ((2 : ℝ) ^ (s * (k : ℝ)))⁻¹ * ‖f - g‖
  rw [← TauCeti.BesovSpace.block_sub, inv_mul_eq_div, le_div_iff₀' hpos]
  exact TauCeti.BesovSpace.rpow_mul_norm_block_le (f - g) k

private def commLp (k : ℕ) (u : RealHk 3) : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) :=
  (realHkToBesovInf 1
    (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
      (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u)))).block k -
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
    (realHkToLinfty (by omega) u)
    ((realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))).block k)

private lemma continuous_commLp (k : ℕ) : Continuous (commLp k) := by
  have hmul : Continuous fun u : RealHk 3 ↦
      wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
        (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u)) := by
    have hfn : (fun u : RealHk 3 ↦
          wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
            (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))) =
        fun u : RealHk 3 ↦
          wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 (TauCeti.Wkp.lowerOrderL 2 u))
            (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrderL 2 u)) := by
      funext u
      rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact continuous_wkpMulH1.comp
      (((TauCeti.Wkp.lowerOrderL 1).continuous.comp (TauCeti.Wkp.lowerOrderL 2).continuous).prodMk
        ((TauCeti.wkpDeriv1D 1).continuous.comp (TauCeti.Wkp.lowerOrderL 2).continuous))
  have h1 : Continuous fun u : RealHk 3 ↦
      (realHkToBesovInf 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
          (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u)))).block k :=
    (continuous_besov_block k).comp ((realHkToBesovInf 1).continuous.comp hmul)
  have h2 : Continuous fun u : RealHk 3 ↦
      (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
        (realHkToLinfty (by omega) u)
        ((realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))).block k) := by
    have hdv : Continuous fun u : RealHk 3 ↦
        (realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))).block k := by
      have hfn : (fun u : RealHk 3 ↦
            (realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))).block k) =
          fun u : RealHk 3 ↦
            (realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrderL 2 u))).block k := by
        funext u; rw [TauCeti.Wkp.lowerOrderL_apply]
      rw [hfn]
      exact (continuous_besov_block k).comp
        ((realHkToBesovInf 1).continuous.comp
          ((TauCeti.wkpDeriv1D 1).continuous.comp (TauCeti.Wkp.lowerOrderL 2).continuous))
    exact (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
      (∞ : ℝ≥0∞)).continuous₂).comp ((continuous_realHkToLinfty (by omega)).prodMk hdv)
  exact h1.sub h2

private lemma norm_lpCommutatorEval_self_le (k : ℕ) (u : RealHk 3) (x : ℝ) :
    ‖lpCommutatorEval k u (TauCeti.Wkp.lowerOrder 2 u) x‖ ≤ ‖commLp k u‖ := by
  refine norm_lpCommutatorEval_le k u (TauCeti.Wkp.lowerOrder 2 u) ?_ x
  dsimp only [commLp]
  rw [Lp.toTemperedDistribution_sub, TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf,
    ← toTempDist_realHkToLinfty le_rfl, realHkToLinfty_wkpMulH1, realHkToLinfty_lowerOrder,
    realHkToLinfty_lowerOrder]

private lemma commLp_eq_of_commutator_distr {k : ℕ} {u : RealHk 3}
    {w : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)}
    (hw : (w : 𝓢'(ℝ, ℂ)) =
      littlewoodPaleyBlock ℂ paperChi k
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
            (realHkToLinfty (by omega) u)
            (realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 u)) :
            Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
          (realHkToLinfty (by omega) u)
          ((realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 u)).block k) :
          Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ))) :
    commLp k u = w := by
  refine lp_eq_of_toDistr_eq'' ?_
  dsimp only [commLp]
  rw [hw, Lp.toTemperedDistribution_sub, TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf,
    ← toTempDist_realHkToLinfty le_rfl, realHkToLinfty_wkpMulH1, realHkToLinfty_lowerOrder,
    realHkToLinfty_lowerOrder]
  have hd_eq : TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u) =
      TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u) :=
    (TauCeti.lowerOrder_wkpDeriv1D 1 u).symm
  have hlinf_eq : realHkToLinfty le_rfl (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u)) =
      realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 u) := by
    rw [hd_eq, realHkToLinfty_lowerOrder]
  have hblk_eq : (realHkToBesovInf 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))).block k =
      (realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 u)).block k :=
    TauCeti.BesovSpace.block_eq_of_toDistr_eq (by
      rw [toDistr_realHkToBesovInf, toDistr_realHk2ToBesov0, hd_eq, realHkToTempDist_lowerOrder]) k
  rw [hlinf_eq, hblk_eq]

private lemma sum_window_le_half_besov1 (n : ℕ) (u : RealHk 3) :
    ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖(realHk3ToBesov1 u).block (j + 1)‖ ≤
      (1 / 2 : ℝ) * ‖realHk3ToBesov1 u‖ := by
  have hsumm : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ) * ‖(realHk3ToBesov1 u).block k‖) := by
    have h1 := (lp.memℓp (realHk3ToBesov1 u).weightedBlocks).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    refine h1.congr fun k ↦ ?_
    rw [ENNReal.toReal_one, Real.rpow_one, TauCeti.BesovSpace.norm_weightedBlocks_apply, one_mul]
  have hnorm_eq : ‖realHk3ToBesov1 u‖ =
      ∑' k : ℕ, (2 : ℝ) ^ (k : ℝ) * ‖(realHk3ToBesov1 u).block k‖ := by
    rw [TauCeti.BesovSpace.norm_eq_tsum_rpow (by norm_num : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))]
    simp only [ENNReal.toReal_one, one_mul, Real.rpow_one, one_div, inv_one]
  have hsum_img : ∑ j ∈ indexSetN n,
        (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) * ‖(realHk3ToBesov1 u).block (j + 1)‖ ≤
      ‖realHk3ToBesov1 u‖ := by
    rw [hnorm_eq]
    have h1 : ∑ j ∈ indexSetN n,
          (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) * ‖(realHk3ToBesov1 u).block (j + 1)‖ =
        ∑ k ∈ (indexSetN n).image Nat.succ,
          (2 : ℝ) ^ (k : ℝ) * ‖(realHk3ToBesov1 u).block k‖ :=
      (Finset.sum_image (f := fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ) * ‖(realHk3ToBesov1 u).block k‖)
        fun _ _ _ _ h ↦ Nat.succ.inj h).symm
    rw [h1]
    exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
  have hhalf : ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖(realHk3ToBesov1 u).block (j + 1)‖ =
      (1 / 2 : ℝ) * ∑ j ∈ indexSetN n,
        (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) * ‖(realHk3ToBesov1 u).block (j + 1)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_natCast, pow_succ']; ring
  rw [hhalf]
  exact mul_le_mul_of_nonneg_left hsum_img (by norm_num)

/-- **Combined frequency-window lower bound**: there exist universal constants `C₁, C₂, C₃ > 0`
such that for any nonlocal hyperbolic solution `(u, ρ)` on `[0, 1]` with `u₀ = 0` and
`‖ρ₀‖_{L^∞} ≤ 1 / 48`, any `n : ℕ`, any `t ∈ [0, 1]`, and any `B ≥ 0` bounding
`‖u(τ)‖_{B^1_{∞, 1}}` on `[0, t]`,
`t ∑_{j ∈ ℕ(n)} 2^j ‖Δ_{j+1} E(ρ₀)‖_{L^∞} ≤ (1 / 2) ‖u(t)‖_{B^1_{∞, 1}} + C₁ t ‖ρ₀‖_{L^∞} B +
C₂ n ‖ρ₀‖_{L^∞}⁴ + C₃ n ‖ρ₀‖_{L^∞}³`. -/
theorem exists_step1_window_lower_bound :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2},
        IsTwoComponentDPHamiltonianSolutionOn 0 ρ₀ u ρ →
        lInftyNormHk (by omega) ρ₀ ≤ 1 / 48 →
        ∀ (n : ℕ) {t B : ℝ}, t ∈ Icc (0 : ℝ) 1 → 0 ≤ B →
          (∀ τ ∈ Icc (0 : ℝ) t, ‖realHk3ToBesov1 (u τ)‖ ≤ B) →
          t * (∑ j ∈ indexSetN n,
              (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinE ρ₀)).block (j + 1)‖) ≤
            (1 / 2 : ℝ) * ‖realHk3ToBesov1 (u t)‖ +
              C₁ * t * lInftyNormHk (by omega) ρ₀ * B +
              C₂ * (n : ℝ) * (lInftyNormHk (by omega) ρ₀) ^ 4 +
              C₃ * (n : ℝ) * (lInftyNormHk (by omega) ρ₀) ^ 3 := by
  obtain ⟨C_cm1, hCcm1, hcm1⟩ := exists_realHk_commutator_l1_le
  obtain ⟨C_F, hCF, hF⟩ := exists_block_dpNonlinF_le
  obtain ⟨C_E2, hCE2, hE2⟩ := exists_step2_dpNonlinE_diff_le
  refine ⟨2 * C_cm1, 64 * C_F + 1, C_E2, by positivity, by positivity, hCE2,
    fun {ρ₀ u ρ} hsol hsmall n {t B} ht hB_nn hB ↦ ?_⟩
  have hsmall' : w1InftyNormH3 0 + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48 := by
    rwa [w1InftyNormH3_zero, zero_add]
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  let v : ℝ → RealHk 2 := fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u τ)
  let P : ℝ → RealHk 1 := fun τ ↦
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))) +
      TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ)))
  have hv_c : ContinuousOn v (Icc 0 1) := by
    have hfn : v = fun τ ↦ TauCeti.Wkp.lowerOrderL 2 (u τ) := by
      funext τ; dsimp only [v]; rw [TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]; exact (TauCeti.Wkp.lowerOrderL 2).continuous.comp_continuousOn hsol.1
  have hP_c : ContinuousOn P (Icc 0 1) := by
    have hfn : P = fun τ ↦
        TauCeti.Wkp.lowerOrderL 1 (TauCeti.Wkp.lowerOrderL 2 (dpNonlinF (u τ))) +
          TauCeti.Wkp.lowerOrderL 1 (TauCeti.Wkp.lowerOrderL 2 (dpNonlinE (ρ τ))) := by
      funext τ; dsimp only [P]
      rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
        TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact (((TauCeti.Wkp.lowerOrderL 1).continuous.comp
      (TauCeti.Wkp.lowerOrderL 2).continuous).comp_continuousOn
      (continuous_dpNonlinF.comp_continuousOn hsol.1)).add
      (((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        (TauCeti.Wkp.lowerOrderL 2).continuous).comp_continuousOn
        (continuous_dpNonlinE.comp_continuousOn hsol.2.1))
  have hPDE (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ TauCeti.Wkp.lowerOrder 1 (v s))
        (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u τ)))
            (TauCeti.wkpDeriv1D 1 (v τ)) + P τ) (Icc 0 1) τ := by
    have hF_eq : PDE.TwoComponentDP.dpNonlinF (u τ) = dpNonlinF (u τ) := by
      rw [PDE.TwoComponentDP.dpNonlinF_def, dpNonlinF_def]
    have hE_eq : PDE.TwoComponentDP.dpNonlinE (ρ τ) = dpNonlinE (ρ τ) := by
      rw [PDE.TwoComponentDP.dpNonlinE_def, dpNonlinE_def]
    have hcomp := (TauCeti.Wkp.lowerOrderL 1).hasFDerivAt.comp_hasDerivWithinAt τ
      (hsol.2.2.2.2.1 τ hτ)
    have hfun : (fun s ↦ TauCeti.Wkp.lowerOrderL 1 (TauCeti.Wkp.lowerOrder 2 (u s))) =
        fun s ↦ TauCeti.Wkp.lowerOrder 1 (v s) := by
      funext s; dsimp only [v]; rw [TauCeti.Wkp.lowerOrderL_apply]
    rw [Function.comp_def, hfun] at hcomp
    convert hcomp using 1
    dsimp only [v, P]
    rw [map_add, map_add, map_neg, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply, lowerOrder_wkpMulH2, ← TauCeti.lowerOrder_wkpDeriv1D 1 (u τ),
      hF_eq, hE_eq]
    abel
  set M₀ : ℝ := lInftyNormHk (by omega) ρ₀
  have hM₀_nn : 0 ≤ M₀ := lInftyNormHk_nonneg _ ρ₀
  have hterm (j : ℕ) (_hj : j ∈ indexSetN n) :
      t * ((2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinE ρ₀)).block (j + 1)‖) ≤
        (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (u t)).block (j + 1)‖ +
          (∫ τ in (0 : ℝ)..t, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖) +
          (64 * C_F + 1) * M₀ ^ 4 + C_E2 * M₀ ^ 3 := by
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
    have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_succ']; linarith
    have hsup_E0 : (⨆ x : ℝ, ‖lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₀))) x‖) =
        ‖(realHk3ToBesov1 (dpNonlinE ρ₀)).block (j + 1)‖ :=
      iSup_norm_lpBlockEval_eq_norm_block (j + 1) _ (by
        rw [TauCeti.BesovSpace.coe_block, toDistr_realHk3ToBesov1, realHkToTempDist_lowerOrder,
          realHkToTempDist_lowerOrder])
    rw [← hsup_E0, ← mul_assoc]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [zero_mul, intervalIntegral.integral_same, add_zero]
      positivity
    have hfac_pos : 0 < t * (2 : ℝ) ^ j := mul_pos ht_pos h2j_pos
    rw [← le_div_iff₀' hfac_pos]
    refine ciSup_le fun x ↦ ?_
    rw [le_div_iff₀' hfac_pos]
    have hduh := lpBlockEval_comp_lagrangianFlow_eq_integral (j + 1) hsol.1 hv_c hP_c hPDE x ht
    dsimp only [v, P] at hduh
    have hu0_blk : lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u 0))) x = 0 := by
      rw [hsol.2.2.1, ← TauCeti.Wkp.lowerOrderL_apply 2, map_zero,
        ← TauCeti.Wkp.lowerOrderL_apply 1, map_zero]
      have := lpBlockEval_smul (j + 1) 0 0 x
      simpa using this
    have hF_c : ContinuousOn (fun τ ↦ lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
        (lagrangianFlow u τ x)) (Icc 0 t) := by
      have hF1 : ContinuousOn (fun τ ↦
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ)))) (Icc 0 1) := by
        have hfn : (fun τ ↦ TauCeti.Wkp.lowerOrder 1
              (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ)))) =
            fun τ ↦ TauCeti.Wkp.lowerOrderL 1
              (TauCeti.Wkp.lowerOrderL 2 (dpNonlinF (u τ))) := by
          funext τ; rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
        rw [hfn]
        exact ((TauCeti.Wkp.lowerOrderL 1).continuous.comp
          (TauCeti.Wkp.lowerOrderL 2).continuous).comp_continuousOn
          (continuous_dpNonlinF.comp_continuousOn hsol.1)
      exact ((continuousOn_lpBlockEval_uncurry (j + 1) hF1).comp
        (continuousOn_id.prodMk (continuousOn_lagrangianFlow hsol.1 x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
    have hE_c : ContinuousOn (fun τ ↦ lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
        (lagrangianFlow u τ x)) (Icc 0 t) := by
      have hE1 : ContinuousOn (fun τ ↦
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ)))) (Icc 0 1) := by
        have hfn : (fun τ ↦ TauCeti.Wkp.lowerOrder 1
              (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ)))) =
            fun τ ↦ TauCeti.Wkp.lowerOrderL 1
              (TauCeti.Wkp.lowerOrderL 2 (dpNonlinE (ρ τ))) := by
          funext τ; rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
        rw [hfn]
        exact ((TauCeti.Wkp.lowerOrderL 1).continuous.comp
          (TauCeti.Wkp.lowerOrderL 2).continuous).comp_continuousOn
          (continuous_dpNonlinE.comp_continuousOn hsol.2.1)
      exact ((continuousOn_lpBlockEval_uncurry (j + 1) hE1).comp
        (continuousOn_id.prodMk (continuousOn_lagrangianFlow hsol.1 x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
    set E0_x : ℂ := lpBlockEval (j + 1)
      (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₀))) x
    have hP_split :
        (∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))) +
            TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
          (lagrangianFlow u τ x)) =
        (∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
          (lagrangianFlow u τ x)) +
        (∫ τ in (0 : ℝ)..t, (lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
          (lagrangianFlow u τ x) - E0_x)) + t • E0_x := by
      have hadd : (fun τ ↦ lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))) +
            TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
          (lagrangianFlow u τ x)) =
        fun τ ↦ lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
          (lagrangianFlow u τ x) +
        lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
          (lagrangianFlow u τ x) := funext fun τ ↦ lpBlockEval_add _ _ _ _
      rw [hadd, intervalIntegral.integral_add (hF_c.intervalIntegrable_of_Icc ht.1)
        (hE_c.intervalIntegrable_of_Icc ht.1)]
      have hE_split :
          (∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
            (lagrangianFlow u τ x)) =
          (∫ τ in (0 : ℝ)..t, (lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
            (lagrangianFlow u τ x) - E0_x)) + t • E0_x := by
        rw [intervalIntegral.integral_sub (hE_c.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, sub_add_cancel]
      rw [hE_split, add_assoc]
    have hE0_eq : t • E0_x =
        lpBlockEval (j + 1) (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
            (lagrangianFlow u t x) -
          (∫ τ in (0 : ℝ)..t, lpCommutatorEval (j + 1) (u τ) (TauCeti.Wkp.lowerOrder 2 (u τ))
            (lagrangianFlow u τ x)) -
          (∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
            (lagrangianFlow u τ x)) -
          (∫ τ in (0 : ℝ)..t, (lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
            (lagrangianFlow u τ x) - E0_x)) := by
      rw [hu0_blk, zero_add, hP_split] at hduh
      linear_combination -hduh
    have hnorm_u : ‖lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t))) (lagrangianFlow u t x)‖ ≤
        ‖(realHk3ToBesov1 (u t)).block (j + 1)‖ :=
      norm_le_norm_lp_of_continuous_ae_eq (continuous_lpBlockEval (j + 1) _)
        (lpBlockEval_ae_eq_block _ (by
          rw [TauCeti.BesovSpace.coe_block, toDistr_realHk3ToBesov1, realHkToTempDist_lowerOrder,
            realHkToTempDist_lowerOrder])) _
    have hR_cont : ContinuousOn (fun τ ↦
        lpCommutatorEval (j + 1) (u τ) (TauCeti.Wkp.lowerOrder 2 (u τ))
          (lagrangianFlow u τ x)) (Icc 0 t) :=
      ((continuousOn_lpCommutatorEval_uncurry (j + 1) hsol.1 hv_c).comp
        (continuousOn_id.prodMk (continuousOn_lagrangianFlow hsol.1 x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
    have hcomm_c : ContinuousOn (fun τ ↦ ‖commLp (j + 1) (u τ)‖) (Icc 0 t) :=
      ((continuous_commLp (j + 1)).norm.comp_continuousOn hsol.1).mono hsub
    have hnorm_R : ‖∫ τ in (0 : ℝ)..t,
        lpCommutatorEval (j + 1) (u τ) (TauCeti.Wkp.lowerOrder 2 (u τ))
          (lagrangianFlow u τ x)‖ ≤
        ∫ τ in (0 : ℝ)..t, ‖commLp (j + 1) (u τ)‖ := by
      calc _ ≤ ∫ τ in (0 : ℝ)..t, ‖lpCommutatorEval (j + 1) (u τ)
            (TauCeti.Wkp.lowerOrder 2 (u τ)) (lagrangianFlow u τ x)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ τ in (0 : ℝ)..t, ‖commLp (j + 1) (u τ)‖ :=
            intervalIntegral.integral_mono_on ht.1
              (hR_cont.norm.intervalIntegrable_of_Icc ht.1)
              (hcomm_c.intervalIntegrable_of_Icc ht.1)
              fun τ _ ↦ norm_lpCommutatorEval_self_le (j + 1) (u τ) _
    have hnorm_F : (2 : ℝ) ^ j * ‖∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
        (lagrangianFlow u τ x)‖ ≤ (64 * C_F + 1) * M₀ ^ 4 := by
      have hF_pt : ∀ τ ∈ uIoc (0 : ℝ) t,
          ‖lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
            (lagrangianFlow u τ x)‖ ≤ ((2 : ℝ) ^ j)⁻¹ * ((64 * C_F + 1) * M₀ ^ 4) := by
        intro τ hτ
        rw [uIoc_of_le ht.1] at hτ
        have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        have hpt : ‖lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
            (lagrangianFlow u τ x)‖ ≤ ‖(realHk3ToBesov1 (dpNonlinF (u τ))).block (j + 1)‖ :=
          norm_le_norm_lp_of_continuous_ae_eq (continuous_lpBlockEval (j + 1) _)
            (lpBlockEval_ae_eq_block _ (by
              rw [TauCeti.BesovSpace.coe_block, toDistr_realHk3ToBesov1,
                realHkToTempDist_lowerOrder, realHkToTempDist_lowerOrder])) _
        have hu_le := apriori_u_linfty_le_of_u0_zero hsol hsmall hτ1
        have hFb : (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinF (u τ))).block (j + 1)‖ ≤
            (64 * C_F + 1) * M₀ ^ 4 := by
          calc (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinF (u τ))).block (j + 1)‖
              ≤ (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) *
                  ‖(realHk3ToBesov1 (dpNonlinF (u τ))).block (j + 1)‖ :=
                mul_le_mul_of_nonneg_right h2j_le (norm_nonneg _)
            _ ≤ C_F * (lInftyNormHk (by omega) (u τ)) ^ 2 := hF (u τ) (j + 1)
            _ ≤ C_F * (8 * M₀ ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (lInftyNormHk_nonneg _ _) hu_le 2) hCF
            _ = 64 * C_F * M₀ ^ 4 := by ring
            _ ≤ (64 * C_F + 1) * M₀ ^ 4 := by nlinarith [pow_nonneg hM₀_nn 4]
        rw [inv_mul_eq_div, le_div_iff₀' h2j_pos]
        exact (mul_le_mul_of_nonneg_left hpt h2j_pos.le).trans hFb
      have hintF : ‖∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
          (lagrangianFlow u τ x)‖ ≤ ((2 : ℝ) ^ j)⁻¹ * ((64 * C_F + 1) * M₀ ^ 4) := by
        calc _ ≤ ((2 : ℝ) ^ j)⁻¹ * ((64 * C_F + 1) * M₀ ^ 4) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hF_pt
          _ ≤ ((2 : ℝ) ^ j)⁻¹ * ((64 * C_F + 1) * M₀ ^ 4) * 1 := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = ((2 : ℝ) ^ j)⁻¹ * ((64 * C_F + 1) * M₀ ^ 4) := mul_one _
      calc (2 : ℝ) ^ j * ‖∫ τ in (0 : ℝ)..t, _‖
          ≤ (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * ((64 * C_F + 1) * M₀ ^ 4)) :=
            mul_le_mul_of_nonneg_left hintF h2j_pos.le
        _ = (64 * C_F + 1) * M₀ ^ 4 := by field_simp [h2j_pos.ne']
    have hnorm_E : (2 : ℝ) ^ j * ‖∫ τ in (0 : ℝ)..t, (lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
        (lagrangianFlow u τ x) - E0_x)‖ ≤ C_E2 * M₀ ^ 3 := by
      have hE_pt : ∀ τ ∈ uIoc (0 : ℝ) t,
          ‖lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
            (lagrangianFlow u τ x) - E0_x‖ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_E2 * M₀ ^ 3) := by
        intro τ hτ
        rw [uIoc_of_le ht.1] at hτ
        have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        rw [inv_mul_eq_div, le_div_iff₀' h2j_pos]
        simpa only [w1InftyNormH3_zero, zero_add] using hE2 hsol hsmall' j hτ1 x
      have hintE : ‖∫ τ in (0 : ℝ)..t, (lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
          (lagrangianFlow u τ x) - E0_x)‖ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_E2 * M₀ ^ 3) := by
        calc _ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_E2 * M₀ ^ 3) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hE_pt
          _ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_E2 * M₀ ^ 3) * 1 := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = ((2 : ℝ) ^ j)⁻¹ * (C_E2 * M₀ ^ 3) := mul_one _
      calc (2 : ℝ) ^ j * ‖∫ τ in (0 : ℝ)..t, _‖
          ≤ (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * (C_E2 * M₀ ^ 3)) :=
            mul_le_mul_of_nonneg_left hintE h2j_pos.le
        _ = C_E2 * M₀ ^ 3 := by field_simp [h2j_pos.ne']
    have htri : ‖t • E0_x‖ ≤
        ‖lpBlockEval (j + 1) (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
            (lagrangianFlow u t x)‖ +
          ‖∫ τ in (0 : ℝ)..t, lpCommutatorEval (j + 1) (u τ) (TauCeti.Wkp.lowerOrder 2 (u τ))
            (lagrangianFlow u τ x)‖ +
          ‖∫ τ in (0 : ℝ)..t, lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))))
            (lagrangianFlow u τ x)‖ +
          ‖∫ τ in (0 : ℝ)..t, (lpBlockEval (j + 1)
            (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
            (lagrangianFlow u τ x) - E0_x)‖ := by
      rw [hE0_eq]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    rw [norm_smul, Real.norm_of_nonneg ht.1] at htri
    have hmul_tri := mul_le_mul_of_nonneg_left htri h2j_pos.le
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ j) t, mul_add, mul_add, mul_add] at hmul_tri
    have hR_scaled : (2 : ℝ) ^ j * ‖∫ τ in (0 : ℝ)..t, lpCommutatorEval (j + 1) (u τ)
        (TauCeti.Wkp.lowerOrder 2 (u τ)) (lagrangianFlow u τ x)‖ ≤
        ∫ τ in (0 : ℝ)..t, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hnorm_R h2j_pos.le
    have hu_scaled : (2 : ℝ) ^ j * ‖lpBlockEval (j + 1)
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t))) (lagrangianFlow u t x)‖ ≤
        (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (u t)).block (j + 1)‖ :=
      mul_le_mul_of_nonneg_left hnorm_u h2j_pos.le
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    at hsum
  have hterm1 := sum_window_le_half_besov1 n (u t)
  have hterm2 : ∑ j ∈ indexSetN n,
        (∫ τ in (0 : ℝ)..t, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖) ≤
      (2 * C_cm1) * t * M₀ * B := by
    have hint_j (j : ℕ) (_hj : j ∈ indexSetN n) :
        IntervalIntegrable (fun τ ↦ (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖) volume 0 t :=
      ((continuousOn_const.mul
        (((continuous_commLp (j + 1)).norm.comp_continuousOn hsol.1).mono hsub))
        ).intervalIntegrable_of_Icc ht.1
    have hswap : ∑ j ∈ indexSetN n, (∫ τ in (0 : ℝ)..t, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖) =
        ∫ τ in (0 : ℝ)..t, ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖ :=
      (intervalIntegral.integral_finsetSum hint_j).symm
    rw [hswap]
    have hsum_int : IntervalIntegrable
        (fun τ ↦ ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖) volume 0 t :=
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
        (((continuous_commLp (j + 1)).norm.comp_continuousOn hsol.1).mono hsub)
        ).intervalIntegrable_of_Icc ht.1
    calc ∫ τ in (0 : ℝ)..t, ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖
        ≤ ∫ _τ in (0 : ℝ)..t, (2 * C_cm1 * M₀ * B) := by
          refine intervalIntegral.integral_mono_on ht.1 hsum_int intervalIntegrable_const
            fun τ hτ ↦ ?_
          have hτ1 : τ ∈ Icc (0 : ℝ) 1 := hsub hτ
          obtain ⟨w, hw_d, hw_sum, hw_le⟩ := hcm1 (u τ)
          have hux_le : lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ)) ≤ 2 * M₀ := by
            have hap := apriori_w1Infty_add_linfty_le hsol hsmall' hτ1
            rw [w1InftyNormH3_zero, zero_add] at hap
            exact ((lInftyNormHk_deriv_le_w1InftyNormH3 (u τ)).trans
              (le_add_of_nonneg_right (lInftyNormHk_nonneg _ _))).trans hap
          calc ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖commLp (j + 1) (u τ)‖
              ≤ ∑ j ∈ indexSetN n, (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) * ‖w (j + 1)‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [commLp_eq_of_commutator_distr (hw_d (j + 1))]
                have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := by
                  rw [Real.rpow_natCast, pow_succ']; linarith [pow_pos (two_pos : (0 : ℝ) < 2) j]
                exact mul_le_mul_of_nonneg_right h2j_le (norm_nonneg _)
            _ = ∑ k ∈ (indexSetN n).image Nat.succ, (2 : ℝ) ^ (k : ℝ) * ‖w k‖ :=
                (Finset.sum_image (f := fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ) * ‖w k‖)
                  fun _ _ _ _ h ↦ Nat.succ.inj h).symm
            _ ≤ ∑' k : ℕ, (2 : ℝ) ^ (k : ℝ) * ‖w k‖ :=
                hw_sum.sum_le_tsum _ fun _ _ ↦ by positivity
            _ ≤ C_cm1 * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ)) *
                  ‖realHk3ToBesov1 (u τ)‖ := hw_le
            _ ≤ C_cm1 * (2 * M₀) * B := by
                have h1 := mul_le_mul hux_le (hB τ hτ) (norm_nonneg _) (by positivity)
                have h2 := mul_le_mul_of_nonneg_left h1 hCcm1.le
                linarith
            _ = 2 * C_cm1 * M₀ * B := by ring
      _ = t * (2 * C_cm1 * M₀ * B) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ = (2 * C_cm1) * t * M₀ * B := by ring
  have hcard : ((indexSetN n).card : ℝ) ≤ (n : ℝ) := card_indexSetN_le n
  have hterm3 : ∑ _j ∈ indexSetN n, (64 * C_F + 1) * M₀ ^ 4 ≤
      (64 * C_F + 1) * (n : ℝ) * M₀ ^ 4 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((indexSetN n).card : ℝ) * ((64 * C_F + 1) * M₀ ^ 4)
        ≤ (n : ℝ) * ((64 * C_F + 1) * M₀ ^ 4) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (64 * C_F + 1) * (n : ℝ) * M₀ ^ 4 := by ring
  have hterm4 : ∑ _j ∈ indexSetN n, C_E2 * M₀ ^ 3 ≤ C_E2 * (n : ℝ) * M₀ ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((indexSetN n).card : ℝ) * (C_E2 * M₀ ^ 3)
        ≤ (n : ℝ) * (C_E2 * M₀ ^ 3) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_E2 * (n : ℝ) * M₀ ^ 3 := by ring
  linarith

/-! ### 2. Asymptotic Limits and Theorem 1.1 -/

private lemma realHk2ToBesov0_rhoZeroWkp (n : ℕ) :
    realHk2ToBesov0 (rhoZeroWkp n) = rhoZeroBesov n := by
  refine TauCeti.BesovSpace.ext ?_
  rw [toDistr_realHk2ToBesov0, toDistr_rhoZeroBesov, ← toTempDist_realHkToLinfty (k :=
    2) (by omega)]
  ext ψ
  rw [Lp.toTemperedDistribution_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realHkToLinfty_ae (k := 2) (by omega) (rhoZeroWkp n)] with x hx
  rw [hx, wkpEval1D_rhoZeroWkp]
  congr 1
  exact Complex.ext rfl (rhoZeroSchwartz_im n x).symm

private lemma tendsto_log_div_rpow_nat (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  simp only [Function.comp_def, Real.rpow_one]

private lemma tendsto_rpow_neg_half_mul_log_pow_nat (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ k) atTop (𝓝 0) := by
  rcases k with _ | k
  · simp only [pow_zero, mul_one]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  · have h1 := (tendsto_log_div_rpow_nat (1 / (2 * ((k + 1 : ℕ) : ℝ))) (by positivity)).pow (k + 1)
    rw [zero_pow (Nat.succ_ne_zero k)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : 1 / (2 * ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = 1 / 2 := by
      field_simp [hk_ne]
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (k + 1), ← Real.rpow_mul hn_pos.le, hexp,
      Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_comm]

private lemma tendsto_inv_mul_log_pow_four_nat :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 4) atTop (𝓝 0) := by
  have h1 := (tendsto_log_div_rpow_nat (1 / 4 : ℝ) (by norm_num)).pow 4
  rw [zero_pow (by norm_num)] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hn_pos.le,
    show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, div_eq_inv_mul]

private lemma exists_norm_inflation_data :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48 ∧
        ∀ (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2),
          IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ →
            ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
              2 * Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ := by
  obtain ⟨C_ρ, hCρ, hρ_le⟩ := exists_rhoZero_linfty_and_besov_le
  obtain ⟨c_E, N_E, hcE, hNE_16, hE_ge⟩ := exists_window_dpNonlinE_rhoZero_ge
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hstep1⟩ := exists_step1_window_lower_bound
  have hlim_init : Tendsto (fun n : ℕ ↦
      C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ 2) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_rpow_neg_half_mul_log_pow_nat 2).const_mul C_ρ
  have hlim_small : Tendsto (fun n : ℕ ↦
      C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_rpow_neg_half_mul_log_pow_nat 1).const_mul C_ρ
  have hlim_err1 : Tendsto (fun n : ℕ ↦
      (2 * C₁ * C_ρ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_half_mul_log_pow_nat 1).const_mul (2 * C₁ * C_ρ)
  have hlim_err2 : Tendsto (fun n : ℕ ↦
      (C₂ * C_ρ ^ 4) * ((n : ℝ)⁻¹ * (Real.log n) ^ 4)) atTop (𝓝 0) := by
    simpa using tendsto_inv_mul_log_pow_four_nat.const_mul (C₂ * C_ρ ^ 4)
  have hlim_err3 : Tendsto (fun n : ℕ ↦
      (C₃ * C_ρ ^ 3) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ 3)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_half_mul_log_pow_nat 3).const_mul (C₃ * C_ρ ^ 3)
  have hlim_ll : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := tendsto_log_log_div_log_nat
  have hlim_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim_init.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hlim_small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
    (hlim_err1.eventually (gt_mem_nhds (by positivity : 0 < c_E / 4)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.1
    (hlim_err2.eventually (gt_mem_nhds (by positivity : 0 < c_E / 4)))
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.1
    (hlim_err3.eventually (gt_mem_nhds (by positivity : 0 < c_E / 4)))
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.1
    (hlim_ll.eventually (gt_mem_nhds (by positivity : 0 < c_E / 4)))
  obtain ⟨N₇, hN₇⟩ := eventually_atTop.1 (hlim_log.eventually (eventually_ge_atTop (3 : ℝ)))
  let N : ℕ := max (max (max N_E 16) (max N₁ N₂)) (max (max N₃ N₄) (max N₅ (max N₆ N₇)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNE_le : N_E ≤ n :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn
  have hn16 : 16 ≤ n :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn
  have hN1_le : N₁ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hN2_le : N₂ ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hN3_le : N₃ ≤ n :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hn
  have hN4_le : N₄ ≤ n :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hn
  have hN5_le : N₅ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hN6_le : N₆ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hN7_le : N₇ ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hlog_ge : 3 ≤ Real.log (n : ℝ) := hN₇ n hN7_le
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hll_le_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hρ_inf_eq : lInftyNormHk (by omega) (rhoZeroWkp n) = ‖(rhoZeroSchwartz n).toLp ∞‖ :=
    norm_wkpEval1D_rhoZeroWkp n
  have hρ_bds := hρ_le hn16
  have hρ_inf_le : lInftyNormHk (by omega) (rhoZeroWkp n) ≤
      C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n := by
    rw [hρ_inf_eq]; exact hρ_bds.1
  have hρ_small : lInftyNormHk (by omega) (rhoZeroWkp n) ≤ 1 / 48 :=
    hρ_inf_le.trans (hN₂ n hN2_le).le
  refine ⟨0, rhoZeroWkp n, ?_, ?_, fun u ρ hsol ↦ ?_⟩
  · rw [map_zero, norm_zero, zero_add, realHk2ToBesov0_rhoZeroWkp, le_div_iff₀ hll_pos]
    calc ‖rhoZeroBesov n‖ * Real.log (Real.log n)
        ≤ (C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) * Real.log n :=
          mul_le_mul hρ_bds.2.2 hll_le_log hll_pos.le (by positivity)
      _ = C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ 2 := by ring
      _ ≤ 1 := (hN₁ n hN1_le).le
  · rw [w1InftyNormH3_zero, zero_add]
    exact hρ_small
  · by_contra hnot
    push Not at hnot
    set t₀ : ℝ := 1 / Real.log n
    have ht₀_pos : 0 < t₀ := one_div_pos.mpr hlog_pos
    have ht₀_le1 : t₀ ≤ 1 := by
      dsimp only [t₀]; rw [div_le_one hlog_pos]; linarith
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, ht₀_le1⟩
    have hB : ∀ τ ∈ Icc (0 : ℝ) t₀, ‖realHk3ToBesov1 (u τ)‖ ≤ 2 * Real.log (Real.log n) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · rw [hsol.2.2.1, map_zero, norm_zero]; positivity
      · exact (hnot τ ⟨hτ_pos, hτ.2⟩).le
    have hlow := hstep1 hsol hρ_small n ht₀_Icc (by positivity) hB
    have hE0_ge : c_E * Real.log n ≤
        t₀ * ∑ j ∈ indexSetN n,
          (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinE (rhoZeroWkp n))).block (j + 1)‖ := by
      calc c_E * Real.log n
          = t₀ * (c_E * (Real.log n) ^ 2) := by dsimp only [t₀]; field_simp [hlog_pos.ne']
        _ ≤ t₀ * ∑ j ∈ indexSetN n,
              (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinE (rhoZeroWkp n))).block (j + 1)‖ :=
            mul_le_mul_of_nonneg_left (hE_ge hNE_le) ht₀_pos.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hErr1 : C₁ * t₀ * lInftyNormHk (by omega) (rhoZeroWkp n) *
          (2 * Real.log (Real.log n)) ≤ (c_E / 4) * Real.log n := by
      calc C₁ * t₀ * lInftyNormHk (by omega) (rhoZeroWkp n) * (2 * Real.log (Real.log n))
          ≤ C₁ * t₀ * (C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) * (2 * Real.log n) := by
            gcongr
        _ = (2 * C₁ * C_ρ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) := by
            dsimp only [t₀]; field_simp [hlog_pos.ne']
        _ ≤ c_E / 4 := (hN₃ n hN3_le).le
        _ ≤ (c_E / 4) * Real.log n := by nlinarith
    have hErr2 : C₂ * (n : ℝ) * (lInftyNormHk (by omega) (rhoZeroWkp n)) ^ 4 ≤
        (c_E / 4) * Real.log n := by
      have hpow4 : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hn_pos.le,
          show -(1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -2 by norm_num,
          ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        norm_num
        exact Real.rpow_neg_one (n : ℝ)
      calc C₂ * (n : ℝ) * (lInftyNormHk (by omega) (rhoZeroWkp n)) ^ 4
          ≤ C₂ * (n : ℝ) * (C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) ^ 4 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (lInftyNormHk_nonneg _ _) hρ_inf_le 4) (by positivity)
        _ = (C₂ * C_ρ ^ 4) * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 * (Real.log n) ^ 4) := by
            ring
        _ = (C₂ * C_ρ ^ 4) * ((n : ℝ)⁻¹ * (Real.log n) ^ 4) := by rw [hpow4]
        _ ≤ c_E / 4 := (hN₄ n hN4_le).le
        _ ≤ (c_E / 4) * Real.log n := by nlinarith
    have hErr3 : C₃ * (n : ℝ) * (lInftyNormHk (by omega) (rhoZeroWkp n)) ^ 3 ≤
        (c_E / 4) * Real.log n := by
      have hpow3 : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 3, ← Real.rpow_mul hn_pos.le,
          show -(1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num,
          ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        congr 1; norm_num
      calc C₃ * (n : ℝ) * (lInftyNormHk (by omega) (rhoZeroWkp n)) ^ 3
          ≤ C₃ * (n : ℝ) * (C_ρ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) ^ 3 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (lInftyNormHk_nonneg _ _) hρ_inf_le 3) (by positivity)
        _ = (C₃ * C_ρ ^ 3) * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 * (Real.log n) ^ 3) := by
            ring
        _ = (C₃ * C_ρ ^ 3) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ 3) := by rw [hpow3]
        _ ≤ c_E / 4 := (hN₅ n hN5_le).le
        _ ≤ (c_E / 4) * Real.log n := by nlinarith
    have hll_small : Real.log (Real.log n) < (c_E / 4) * Real.log n := by
      have hdiv := hN₆ n hN6_le
      rwa [div_lt_iff₀ hlog_pos] at hdiv
    have hlt_t0 : ‖realHk3ToBesov1 (u t₀)‖ < 2 * Real.log (Real.log n) :=
      hnot t₀ ⟨ht₀_pos, le_rfl⟩
    linarith

/-- **Universal-solution velocity norm inflation (standard Lean axioms)**:
for all sufficiently large `n : ℕ`, there exist `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} ≤ 1 / log (log n)` such that any nonlocal hyperbolic
solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` with initial data `(u₀, ρ₀)` satisfies
`‖u(t₀)‖_{B^1_{∞, 1}} ≥ 2 log (log n)` at some `t₀ ∈ (0, 1 / log n]`. -/
theorem norm_inflation_twoComponentDP_velocity_forall :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        ∀ (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2),
          IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ →
            ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
              2 * Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ := by
  obtain ⟨N, hN⟩ := exists_norm_inflation_data
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨u₀, ρ₀, hinit, _, hforall⟩ := hN hn
  exact ⟨u₀, ρ₀, hinit, hforall⟩

/-- **Universal-solution norm inflation for the nonlocal hyperbolic system (standard Lean axioms)**:
for all sufficiently large `n : ℕ`, there exist `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} ≤ 1 / log (log n)` such that any nonlocal hyperbolic
solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` with initial data `(u₀, ρ₀)` satisfies
`‖u(t₀)‖_{B^1_{∞, 1}} + ‖ρ(t₀)‖_{B^0_{∞, 1}} ≥ log (log n)` at some `t₀ ∈ (0, 1 / log n]`. -/
theorem norm_inflation_twoComponentDP_hamiltonian_forall :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        ∀ (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2),
          IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ →
            ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
              Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ + ‖realHk2ToBesov0 (ρ t₀)‖ := by
  obtain ⟨N, hN⟩ := norm_inflation_twoComponentDP_velocity_forall
  refine ⟨max N 3, fun n hn ↦ ?_⟩
  obtain ⟨u₀, ρ₀, hinit, hsol⟩ := hN ((le_max_left _ _).trans hn)
  refine ⟨u₀, ρ₀, hinit, fun u ρ h ↦ ?_⟩
  obtain ⟨t₀, ht₀, hu⟩ := hsol u ρ h
  have hlog_ge : 1 < Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (3 : ℝ) := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog_ge.le
  exact ⟨t₀, ht₀, by linarith [norm_nonneg (realHk2ToBesov0 (ρ t₀))]⟩

/-- **Universal-solution norm inflation for the momentum-form system (standard Lean axioms)**:
for all sufficiently large `n : ℕ`, there exist `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} ≤ 1 / log (log n)` such that any momentum-form solution
`(u, ρ) ∈ C([0, 1]; H³ × H²)` with `(k₁, k₂, k₃) = (1, 1, 1)` and initial data `(u₀, ρ₀)`
satisfies `‖u(t₀)‖_{B^1_{∞, 1}} + ‖ρ(t₀)‖_{B^0_{∞, 1}} ≥ log (log n)` at some
`t₀ ∈ (0, 1 / log n]`. -/
theorem norm_inflation_twoComponentDP_forall :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        ∀ (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2),
          IsTwoComponentDPSolutionOn u₀ ρ₀ u ρ →
            ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
              Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ + ‖realHk2ToBesov0 (ρ t₀)‖ := by
  obtain ⟨N, hN⟩ := norm_inflation_twoComponentDP_hamiltonian_forall
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨u₀, ρ₀, hinit, hsol⟩ := hN hn
  exact ⟨u₀, ρ₀, hinit, fun u ρ h ↦ hsol u ρ ((isTwoComponentDPSolutionOn_iff u₀ ρ₀ u ρ).1 h)⟩

/-- **Velocity norm inflation for the nonlocal hyperbolic two-component Degasperis–Procesi
system**: for all sufficiently large `n : ℕ`, there exist `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} ≤ 1 / log (log n)` admitting a unique nonlocal hyperbolic
solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` on `[0, 1]`, and this solution satisfies
`‖u(t₀)‖_{B^1_{∞, 1}} ≥ 2 log (log n)` at some `t₀ ∈ (0, 1 / log n]`. -/
theorem norm_inflation_twoComponentDP_velocity :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
          IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ ∧
          (∀ u' ρ', IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u' ρ' →
            Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) ∧
          ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
            2 * Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ := by
  obtain ⟨N, hN⟩ := exists_norm_inflation_data
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨u₀, ρ₀, hinit, hsmall, hforall⟩ := hN hn
  obtain ⟨u, ρ, hsol, huniq⟩ :=
    existsUnique_twoComponentDPHamiltonianSolutionOn_of_small_w1Infty hsmall
  obtain ⟨t₀, ht₀, hinf⟩ := hforall u ρ hsol
  exact ⟨u₀, ρ₀, hinit, u, ρ, hsol, huniq, t₀, ht₀, hinf⟩

/-- **Norm inflation for the nonlocal hyperbolic two-component Degasperis–Procesi system**:
for all sufficiently large `n : ℕ`, there exist initial data `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} ≤ 1 / log (log n)` admitting a unique nonlocal hyperbolic
solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` on `[0, 1]`, and this solution satisfies
`‖u(t₀)‖_{B^1_{∞, 1}} + ‖ρ(t₀)‖_{B^0_{∞, 1}} ≥ log (log n)` at some `t₀ ∈ (0, 1 / log n]`. -/
theorem norm_inflation_twoComponentDP_hamiltonian :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
          IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ ∧
          (∀ u' ρ', IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u' ρ' →
            Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) ∧
          ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
            Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ + ‖realHk2ToBesov0 (ρ t₀)‖ := by
  obtain ⟨N, hN⟩ := norm_inflation_twoComponentDP_velocity
  refine ⟨max N 3, fun n hn ↦ ?_⟩
  obtain ⟨u₀, ρ₀, hinit, u, ρ, hsol, huniq, t₀, ht₀, hu⟩ := hN ((le_max_left _ _).trans hn)
  have hlog_ge : 1 < Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (3 : ℝ) := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog_ge.le
  exact ⟨u₀, ρ₀, hinit, u, ρ, hsol, huniq, t₀, ht₀,
    by linarith [norm_nonneg (realHk2ToBesov0 (ρ t₀))]⟩

/-- **Norm inflation for the momentum-form two-component Degasperis–Procesi system (Theorem 1.1)**:
for all sufficiently large `n : ℕ`, there exist initial data `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} ≤ 1 / log (log n)` admitting a unique solution
`(u, ρ) ∈ C([0, 1]; H³ × H²)` on `[0, 1]` of the momentum-form system with
`(k₁, k₂, k₃) = (1, 1, 1)`, and this solution satisfies
`‖u(t₀)‖_{B^1_{∞, 1}} + ‖ρ(t₀)‖_{B^0_{∞, 1}} ≥ log (log n)` at some `t₀ ∈ (0, 1 / log n]`. -/
theorem norm_inflation_twoComponentDP :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ ≤ 1 / Real.log (Real.log n) ∧
        ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
          IsTwoComponentDPSolutionOn u₀ ρ₀ u ρ ∧
          (∀ u' ρ', IsTwoComponentDPSolutionOn u₀ ρ₀ u' ρ' →
            Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) ∧
          ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / Real.log n),
            Real.log (Real.log n) ≤ ‖realHk3ToBesov1 (u t₀)‖ + ‖realHk2ToBesov0 (ρ t₀)‖ := by
  obtain ⟨N, hN⟩ := norm_inflation_twoComponentDP_hamiltonian
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨u₀, ρ₀, hinit, u, ρ, hsol, huniq, t₀, ht₀, hinf⟩ := hN hn
  exact ⟨u₀, ρ₀, hinit, u, ρ, (isTwoComponentDPSolutionOn_iff u₀ ρ₀ u ρ).2 hsol,
    fun u' ρ' h' ↦ huniq u' ρ' ((isTwoComponentDPSolutionOn_iff u₀ ρ₀ u' ρ').1 h'),
    t₀, ht₀, hinf⟩

/-- **Hadamard ill-posedness of the nonlocal hyperbolic two-component Degasperis–Procesi
equation `\eqref{dp}` in `B^1_{∞, 1}(ℝ) × B^0_{∞, 1}(ℝ)` (Remark 1.1)**: for any `ε > 0` and
`M > 0`, there exist initial data `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with
`‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} < ε` admitting a unique nonlocal hyperbolic solution
`(u, ρ) ∈ C([0, 1]; H³ × H²)` on `[0, 1]` whose critical Besov norm exceeds `M` at some
`t₀ ∈ (0, 1]`. -/
theorem hadamard_illPosedness_twoComponentDP_hamiltonian :
    ∀ {ε M : ℝ}, 0 < ε → 0 < M →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ < ε ∧
        ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
          IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ ∧
          (∀ u' ρ', IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u' ρ' →
            Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) ∧
          ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
            M < ‖realHk3ToBesov1 (u t₀)‖ + ‖realHk2ToBesov0 (ρ t₀)‖ := by
  intro ε M hε hM
  obtain ⟨N, hN⟩ := norm_inflation_twoComponentDP_hamiltonian
  have hlim_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim_ll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlim_log
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim_log.eventually (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hlim_ll.eventually (eventually_gt_atTop (max (1 / ε) M)))
  let n : ℕ := max N (max N₁ N₂)
  have hn_N : N ≤ n := le_max_left _ _
  have hn_N1 : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_N2 : N₂ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨u₀, ρ₀, hinit, u, ρ, hsol, huniq, t₀, ht₀, hinf⟩ := hN hn_N
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := hN₁ n hn_N1
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_gt : max (1 / ε) M < Real.log (Real.log (n : ℝ)) := hN₂ n hn_N2
  have hinv_lt : 1 / ε < Real.log (Real.log (n : ℝ)) :=
    lt_of_le_of_lt (le_max_left _ _) hll_gt
  have hM_lt : M < Real.log (Real.log (n : ℝ)) :=
    lt_of_le_of_lt (le_max_right _ _) hll_gt
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans (one_div_pos.mpr hε) hinv_lt
  have h_small : ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ < ε := by
    refine hinit.trans_lt ?_
    rw [one_div_lt hll_pos hε]
    exact hinv_lt
  have ht₀_Ioc : t₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨ht₀.1, ht₀.2.trans ?_⟩
    rw [div_le_one hlog_pos]
    exact hlog_ge
  exact ⟨u₀, ρ₀, h_small, u, ρ, hsol, huniq, t₀, ht₀_Ioc, hM_lt.trans_le hinf⟩

/-- **Hadamard ill-posedness of the two-component Degasperis–Procesi equation in
`B^1_{∞, 1}(ℝ) × B^0_{∞, 1}(ℝ)` (Remark 1.1)**: for any `ε > 0` and `M > 0`, there exist initial
data `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with `‖u₀‖_{B^1_{∞, 1}} + ‖ρ₀‖_{B^0_{∞, 1}} < ε` admitting a
unique solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` on `[0, 1]` whose critical Besov norm exceeds `M`
at some `t₀ ∈ (0, 1]`. -/
theorem hadamard_illPosedness_twoComponentDP :
    ∀ {ε M : ℝ}, 0 < ε → 0 < M →
      ∃ u₀ : RealHk 3, ∃ ρ₀ : RealHk 2,
        ‖realHk3ToBesov1 u₀‖ + ‖realHk2ToBesov0 ρ₀‖ < ε ∧
        ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
          IsTwoComponentDPSolutionOn u₀ ρ₀ u ρ ∧
          (∀ u' ρ', IsTwoComponentDPSolutionOn u₀ ρ₀ u' ρ' →
            Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) ∧
          ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
            M < ‖realHk3ToBesov1 (u t₀)‖ + ‖realHk2ToBesov0 (ρ t₀)‖ := by
  intro ε M hε hM
  obtain ⟨u₀, ρ₀, hsmall, u, ρ, hsol, huniq, t₀, ht₀, hinf⟩ :=
    hadamard_illPosedness_twoComponentDP_hamiltonian hε hM
  exact ⟨u₀, ρ₀, hsmall, u, ρ, (isTwoComponentDPSolutionOn_iff u₀ ρ₀ u ρ).2 hsol,
    fun u' ρ' h' ↦ huniq u' ρ' ((isTwoComponentDPSolutionOn_iff u₀ ρ₀ u' ρ').1 h'),
    t₀, ht₀, hinf⟩

end Papers.arxiv_2204_14151
