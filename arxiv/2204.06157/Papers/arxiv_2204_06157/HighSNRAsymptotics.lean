module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2204_06157.OutageExpressions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-SNR Asymptotics, Diversity Order, and Benchmark Comparison

This module formalizes the high-SNR asymptotic expansions, diversity-order analysis, QoS-SIC
error floor, and high-SNR vanishing of `ΔP_out^(II)` from Remarks 1, 2, and 3 of Liu et al.,
`arXiv:2204.06157v1` under standard Lean axioms.

## Main declarations

* Remark 1 (`RS_CR_NOMA-arxiv.tex:290`):
  * `Papers.arxiv_2204_06157.pOutIExpr_isEquivalent`,
    `Papers.arxiv_2204_06157.pOutExpr_isEquivalent` (and `_diag` at `κ = 1`): `P⁻¹` leading
    asymptotics `~ η₁ = ε₁ / P`.
  * `Papers.arxiv_2204_06157.pOutIIExpr_isEquivalent`,
    `Papers.arxiv_2204_06157.pOutIIExpr_diag_isEquivalent`,
    `Papers.arxiv_2204_06157.pOutIIExpr_isLittleO_inv`: repaired `P⁻²` asymptotics for Case II
    (`ε₀ ε₁² (1 + ε₀) / (2 κ P²)`).
  * `Papers.arxiv_2204_06157.pOutIIIExpr_isEquivalent`,
    `Papers.arxiv_2204_06157.pOutIIIExpr_diag_isEquivalent`,
    `Papers.arxiv_2204_06157.pOutIIIExpr_isLittleO_inv`: repaired `P⁻²` asymptotics for Case III
    (`ε₀ ε₁ (1 + ε₀ / 2) / (κ P²)`).
* Remark 2 (`RS_CR_NOMA-arxiv.tex:292,312`):
  * `Papers.arxiv_2204_06157.diversityGain_pOutExpr`,
    `Papers.arxiv_2204_06157.diversityGain_pOutExpr_diag`: diversity gain 1 for all
    `Rhat₀, Rhat₁ > 0` without any `ε₀ ε₁ < 1` restriction.
  * `Papers.arxiv_2204_06157.pOutIIQoSSICAboveExpr_eq_asymp_sub`,
    `Papers.arxiv_2204_06157.tendsto_pOutIIQoSSICAboveExpr`,
    `Papers.arxiv_2204_06157.pOutIIQoSSICAsympExpr_pos_of_one_lt`,
    `Papers.arxiv_2204_06157.diversityGain_pOutIIQoSSICAboveExpr_zero`: positive error floor
    and diversity gain 0 for QoS-SIC when `1 < ε₀ ε₁`.
* Remark 3 (`RS_CR_NOMA-arxiv.tex:324`):
  * `Papers.arxiv_2204_06157.deltaPOutIIExpr_isEquivalent`,
    `Papers.arxiv_2204_06157.deltaPOutIIExpr_diag_isEquivalent`,
    `Papers.arxiv_2204_06157.deltaPOutIIExpr_isBigO_invSq`,
    `Papers.arxiv_2204_06157.tendsto_deltaPOutIIExpr_zero`,
    `Papers.arxiv_2204_06157.tendsto_deltaPOutIIExpr_diag_zero`,
    `Papers.arxiv_2204_06157.tendsto_pOutIINHSICExpr_sub_pOutIIExpr_zero`:
    `ΔP_out^(II) = O(P⁻²)` and convergence to `0` at high SNR.

## Source correspondence

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`:
  * Section III (`RS_CR_NOMA-arxiv.tex:290-292`): Remark 1 and Remark 2.
  * Section IV (`RS_CR_NOMA-arxiv.tex:312,324`): QoS-SIC error floor (`ε₀ ε₁ ≥ 1`) and Remark 3.

## Formalization Notes

* Remark 1 (`RS_CR_NOMA-arxiv.tex:290`) printed incorrect quadratic coefficients for
  `P_out^(II)` and `P_out^(III)`. The exact repaired quadratic terms are proved here; formal
  disproofs of the printed expressions appear in `Errata.lean`.
-/

public section

noncomputable section

open Asymptotics Filter Real
open scoped Topology

namespace Papers.arxiv_2204_06157

/-! ### Private Taylor Expansion Helpers -/

private lemma tendsto_one_div_atTop_nhds_zero :
    Tendsto (fun P : ℝ ↦ 1 / P) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

private lemma isLittleO_one_div_one :
    (fun P : ℝ ↦ 1 / P) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (isLittleO_one_iff ℝ).mpr tendsto_one_div_atTop_nhds_zero

private lemma isLittleO_invSq_inv :
    (fun P : ℝ ↦ (1 / P) ^ 2) =o[atTop] (fun P : ℝ ↦ 1 / P) := by
  simpa only [sq, one_mul] using
    isLittleO_one_div_one.mul_isBigO (isBigO_refl (fun P : ℝ ↦ 1 / P) atTop)

private lemma isLittleO_invCube_invSq :
    (fun P : ℝ ↦ (1 / P) ^ 3) =o[atTop] (fun P : ℝ ↦ (1 / P) ^ 2) := by
  have hpow : (fun P : ℝ ↦ (1 / P) ^ 3) = fun P ↦ (1 / P) * (1 / P) ^ 2 := by
    ext P; ring
  rw [hpow]
  simpa only [one_mul] using
    isLittleO_one_div_one.mul_isBigO (isBigO_refl (fun P : ℝ ↦ (1 / P) ^ 2) atTop)

private lemma isBigO_const_div_sq_invSq (c : ℝ) :
    (fun P : ℝ ↦ c / P ^ 2) =O[atTop] (fun P : ℝ ↦ (1 / P) ^ 2) := by
  have h : (fun P : ℝ ↦ c / P ^ 2) = (fun P : ℝ ↦ c * (1 / P) ^ 2) := by
    ext P; ring
  rw [h]
  exact (isBigO_refl (fun P : ℝ ↦ (1 / P) ^ 2) atTop).const_mul_left c

private lemma isLittleO_const_div_sq_inv (c : ℝ) :
    (fun P : ℝ ↦ c / P ^ 2) =o[atTop] (fun P : ℝ ↦ 1 / P) :=
  (isBigO_const_div_sq_invSq c).trans_isLittleO isLittleO_invSq_inv

private lemma exp_mul_taylor_two (c : ℝ) :
    (fun x : ℝ ↦ Real.exp (c * x) - (1 + c * x + (c * x) ^ 2 / 2)) =o[𝓝 0] (· ^ 2) := by
  have hexp0 :
      (fun x : ℝ ↦ Real.exp x - (1 + x + x ^ 2 / 2)) =o[𝓝 0] (· ^ 2) := by
    convert Real.exp_sub_sum_range_succ_isLittleO_pow 2 using 2 with x
    simp [Finset.sum_range_succ, Nat.factorial]
  have hcomp := hexp0.comp_tendsto
    ((continuous_const_mul c).tendsto' 0 0 (mul_zero c))
  have hsq : (fun x : ℝ ↦ (c * x) ^ 2) =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
    have hfun : (fun x : ℝ ↦ (c * x) ^ 2) = fun x : ℝ ↦ c ^ 2 * x ^ 2 := by
      ext x; ring
    rw [hfun]
    exact (isBigO_refl (fun x : ℝ ↦ x ^ 2) (𝓝 0)).const_mul_left (c ^ 2)
  simpa only [Function.comp_def] using hcomp.trans_isBigO hsq

private lemma exp_div_taylor_two (c : ℝ) :
    (fun P : ℝ ↦ Real.exp (c / P) - (1 + c / P + (c / P) ^ 2 / 2)) =o[atTop]
      (fun P : ℝ ↦ (1 / P) ^ 2) := by
  have hcomp := (exp_mul_taylor_two c).comp_tendsto tendsto_one_div_atTop_nhds_zero
  simpa only [Function.comp_def, mul_one_div] using hcomp

private lemma exp_div_sub_linear_isBigO (c : ℝ) :
    (fun P : ℝ ↦ Real.exp (c / P) - (1 + c / P)) =O[atTop] (fun P : ℝ ↦ (1 / P) ^ 2) := by
  have hdecom :
      (fun P : ℝ ↦ Real.exp (c / P) - (1 + c / P)) =
        (fun P : ℝ ↦ (Real.exp (c / P) - (1 + c / P + (c / P) ^ 2 / 2)) +
          (c ^ 2 / 2) / P ^ 2) := by
    ext P; ring
  rw [hdecom]
  exact (exp_div_taylor_two c).isBigO.add (isBigO_const_div_sq_invSq (c ^ 2 / 2))

private lemma exp_div_taylor_one (c : ℝ) :
    (fun P : ℝ ↦ Real.exp (c / P) - (1 + c / P)) =o[atTop] (fun P : ℝ ↦ 1 / P) :=
  (exp_div_sub_linear_isBigO c).trans_isLittleO isLittleO_invSq_inv

private lemma tendsto_exp_div_one (c : ℝ) :
    Tendsto (fun P : ℝ ↦ Real.exp (c / P)) atTop (𝓝 1) := by
  have h : Tendsto (fun P : ℝ ↦ c * (1 / P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero.const_mul c
  simpa only [mul_one_div, Real.exp_zero] using h.rexp

private lemma muRepaired_div_taylor_two (a ε₁ ν : ℝ) :
    (fun P : ℝ ↦ muRepaired (a / P) ε₁ ν -
        (a * ε₁ / P - a ^ 2 * (ν + 1) * ε₁ * (2 + ε₁) / (2 * P ^ 2))) =o[atTop]
      (fun P : ℝ ↦ (1 / P) ^ 2) := by
  by_cases hν : ν = -1
  · subst hν
    have hzero :
        (fun P : ℝ ↦ muRepaired (a / P) ε₁ (-1) -
          (a * ε₁ / P - a ^ 2 * (-1 + 1) * ε₁ * (2 + ε₁) / (2 * P ^ 2))) = 0 := by
      ext P
      simp only [muRepaired_neg_one, Pi.zero_apply]
      ring
    rw [hzero]
    exact isLittleO_zero _ _
  · have ht : ν + 1 ≠ 0 := by intro h; apply hν; linarith
    have hdiff :=
      (exp_div_taylor_two (-a * (ν + 1))).sub
        (exp_div_taylor_two (-a * (ν + 1) * (1 + ε₁)))
    have hscaled := hdiff.const_mul_left (ν + 1)⁻¹
    refine hscaled.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [muRepaired_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]
    have hexp1 : -a * (ν + 1) / P = -(a / P) * (ν + 1) := by ring
    have hexp2 : -a * (ν + 1) * (1 + ε₁) / P = -(a / P) * (ν + 1) * (1 + ε₁) := by ring
    rw [hexp1, hexp2]
    field_simp [ht, hP.ne']
    ring

private lemma mul_inv_quad_taylor {f g : ℝ → ℝ} {c d₁ d₂ : ℝ}
    (hf : (fun P ↦ f P - (1 + c / P)) =O[atTop] (fun P ↦ (1 / P) ^ 2))
    (hg : (fun P ↦ g P - (d₁ / P + d₂ / P ^ 2)) =o[atTop] (fun P ↦ (1 / P) ^ 2)) :
    (fun P ↦ f P * g P - (d₁ / P + (c * d₁ + d₂) / P ^ 2)) =o[atTop]
      (fun P ↦ (1 / P) ^ 2) := by
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have herr : Tendsto (fun P ↦ g P - (d₁ / P + d₂ / P ^ 2)) atTop (𝓝 0) :=
      hg.trans_tendsto (by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
        tendsto_one_div_atTop_nhds_zero.pow 2)
    have hlin : Tendsto (fun P ↦ d₁ / P + d₂ / P ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P : ℝ ↦ d₁ * (1 / P)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero.const_mul d₁
      have h2 : Tendsto (fun P : ℝ ↦ d₂ * (1 / P) ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
          (tendsto_one_div_atTop_nhds_zero.pow 2).const_mul d₂
      have hsum : Tendsto (fun P : ℝ ↦ d₁ * (1 / P) + d₂ * (1 / P) ^ 2) atTop (𝓝 (0 + 0)) :=
        h1.add h2
      simpa only [add_zero, mul_one_div, one_div_pow] using hsum
    have hadd := herr.add hlin
    simpa only [Pi.add_apply, add_zero, sub_add_cancel] using hadd
  have hg_o : g =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := (isLittleO_one_iff ℝ).mpr hg0
  have hlin_O : (fun P : ℝ ↦ 1 + c / P) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hlim : Tendsto (fun P : ℝ ↦ 1 + c * (1 / P)) atTop (𝓝 (1 + c * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero.const_mul c)
    simp only [mul_zero, add_zero, mul_one_div] at hlim
    exact hlim.isBigO_one ℝ
  have h1 : (fun P ↦ (f P - (1 + c / P)) * g P) =o[atTop] (fun P ↦ (1 / P) ^ 2) := by
    simpa only [mul_one] using hf.mul_isLittleO hg_o
  have h2 : (fun P ↦ (1 + c / P) * (g P - (d₁ / P + d₂ / P ^ 2))) =o[atTop]
      (fun P ↦ (1 / P) ^ 2) := by
    simpa only [one_mul] using hlin_O.mul_isLittleO hg
  have h3 : (fun P : ℝ ↦ (c * d₂) * (1 / P) ^ 3) =o[atTop] (fun P ↦ (1 / P) ^ 2) :=
    isLittleO_invCube_invSq.const_mul_left (c * d₂)
  refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
  dsimp only
  ring

private lemma exp_div_mul_muRepaired_taylor_two (c a ε₁ ν : ℝ) :
    (fun P : ℝ ↦ Real.exp (c / P) * muRepaired (a / P) ε₁ ν -
        (a * ε₁ / P + (c * a * ε₁ - a ^ 2 * (ν + 1) * ε₁ * (2 + ε₁) / 2) / P ^ 2))
      =o[atTop] (fun P : ℝ ↦ (1 / P) ^ 2) := by
  have hg :
      (fun P : ℝ ↦ muRepaired (a / P) ε₁ ν -
          (a * ε₁ / P + (-(a ^ 2 * (ν + 1) * ε₁ * (2 + ε₁) / 2)) / P ^ 2)) =o[atTop]
        (fun P ↦ (1 / P) ^ 2) := by
    refine (muRepaired_div_taylor_two a ε₁ ν).congr'
      (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
    ring
  have hmul := mul_inv_quad_taylor (exp_div_sub_linear_isBigO c) hg
  refine hmul.congr' (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
  ring

private lemma exp_div_mul_muRepaired_sub_taylor_two (c₁ c₂ a ε₁ ν₁ ν₂ : ℝ) :
    (fun P : ℝ ↦
        (Real.exp (c₁ / P) * muRepaired (a / P) ε₁ ν₁ -
          Real.exp (c₂ / P) * muRepaired (a / P) ε₁ ν₂) -
        ((c₁ - c₂) * a * ε₁ - a ^ 2 * (ν₁ - ν₂) * ε₁ * (2 + ε₁) / 2) / P ^ 2)
      =o[atTop] (fun P ↦ (1 / P) ^ 2) := by
  have hsub :=
    (exp_div_mul_muRepaired_taylor_two c₁ a ε₁ ν₁).sub
      (exp_div_mul_muRepaired_taylor_two c₂ a ε₁ ν₂)
  refine hsub.congr' (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
  ring

private lemma exp_div_mul_muRepaired_taylor_one (c a ε₁ ν : ℝ) :
    (fun P : ℝ ↦ Real.exp (c / P) * muRepaired (a / P) ε₁ ν - a * ε₁ / P) =o[atTop]
      (fun P : ℝ ↦ 1 / P) := by
  let d := c * a * ε₁ - a ^ 2 * (ν + 1) * ε₁ * (2 + ε₁) / 2
  have h1 : (fun P : ℝ ↦ Real.exp (c / P) * muRepaired (a / P) ε₁ ν -
      (a * ε₁ / P + d / P ^ 2)) =o[atTop] (fun P : ℝ ↦ 1 / P) :=
    (exp_div_mul_muRepaired_taylor_two c a ε₁ ν).trans isLittleO_invSq_inv
  have h2 := isLittleO_const_div_sq_inv d
  refine (h1.add h2).congr' (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
  ring

private lemma isEquivalent_const_div_mul_sq {f : ℝ → ℝ} {num den : ℝ}
    (hnum : num ≠ 0) (hden : den ≠ 0)
    (hf : (fun P ↦ f P - num / (den * P ^ 2)) =o[atTop] (fun P ↦ (1 / P) ^ 2)) :
    f ~[atTop] (fun P ↦ num / (den * P ^ 2)) := by
  have hO : (fun P : ℝ ↦ (1 / P) ^ 2) =O[atTop] (fun P : ℝ ↦ num / (den * P ^ 2)) := by
    have heq : (fun P : ℝ ↦ (1 / P) ^ 2) =
        (fun P : ℝ ↦ (den / num) * (num / (den * P ^ 2))) := by
      ext P; field_simp [hnum, hden]
    rw [heq]
    exact (isBigO_refl (fun P : ℝ ↦ num / (den * P ^ 2)) atTop).const_mul_left (den / num)
  exact (hf.trans_isBigO hO).isEquivalent

private lemma isEquivalent_div_of_sub_isLittleO {f : ℝ → ℝ} {C : ℝ} (hC : C ≠ 0)
    (hf : (fun P ↦ f P - C / P) =o[atTop] (fun P ↦ 1 / P)) :
    f ~[atTop] (fun P ↦ C / P) := by
  have hO : (fun P : ℝ ↦ 1 / P) =O[atTop] (fun P : ℝ ↦ C / P) := by
    have heq : (fun P : ℝ ↦ 1 / P) = (fun P : ℝ ↦ C⁻¹ * (C / P)) := by
      ext P; field_simp [hC]
    rw [heq]
    exact (isBigO_refl (fun P : ℝ ↦ C / P) atTop).const_mul_left C⁻¹
  exact (hf.trans_isBigO hO).isEquivalent

private lemma isLittleO_inv_of_isEquivalent_div_mul_sq {f : ℝ → ℝ} {num den : ℝ}
    (hf : f ~[atTop] (fun P ↦ num / (den * P ^ 2))) :
    f =o[atTop] (fun P ↦ 1 / P) := by
  have hO : (fun P ↦ num / (den * P ^ 2)) =o[atTop] (fun P ↦ 1 / P) := by
    refine (isLittleO_const_div_sq_inv (num / den)).congr'
      (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
    ring
  exact hf.isBigO.trans_isLittleO hO

private lemma isBigO_invSq_of_isEquivalent_div_mul_sq {f : ℝ → ℝ} {num den : ℝ}
    (hf : f ~[atTop] (fun P ↦ num / (den * P ^ 2))) :
    f =O[atTop] (fun P ↦ (1 / P) ^ 2) := by
  refine hf.isBigO.trans ((isBigO_const_div_sq_invSq (num / den)).congr'
    (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl)
  ring

private lemma pOutIIExpr_sub_asymp_isLittleO {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) :
    (fun P ↦ pOutIIExpr (κ * P) P Rhat₀ Rhat₁ -
        targetSnr Rhat₀ * targetSnr Rhat₁ ^ 2 * (1 + targetSnr Rhat₀) / (2 * κ * P ^ 2))
      =o[atTop] (fun P ↦ (1 / P) ^ 2) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  have hε₀ : 0 < ε₀ := targetSnr_pos hR₀
  have hsub := exp_div_mul_muRepaired_sub_taylor_two
    1 (-(ε₀ + ε₁ + ε₀ * ε₁)) (ε₀ / κ) ε₁ (κ / ε₀) (-κ)
  have heq : (fun P ↦ pOutIIExpr (κ * P) P Rhat₀ Rhat₁ -
      ε₀ * ε₁ ^ 2 * (1 + ε₀) / (2 * κ * P ^ 2)) =ᶠ[atTop]
      (fun P ↦
        (Real.exp (1 / P) * muRepaired ((ε₀ / κ) / P) ε₁ (κ / ε₀) -
          Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P) * muRepaired ((ε₀ / κ) / P) ε₁ (-κ)) -
        ((1 - -(ε₀ + ε₁ + ε₀ * ε₁)) * (ε₀ / κ) * ε₁ -
          (ε₀ / κ) ^ 2 * (κ / ε₀ - -κ) * ε₁ * (2 + ε₁) / 2) / P ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [pOutIIExpr_def, etaParam_def]
    dsimp only [ε₀, ε₁]
    have hε₀' : targetSnr Rhat₀ ≠ 0 := hε₀.ne'
    have hν₁ : 1 / (P * (targetSnr Rhat₀ / (κ * P))) = κ / targetSnr Rhat₀ := by
      field_simp [hκ.ne', hε₀', hP.ne']
    have hν₂ : -(κ * P) / P = -κ := by field_simp [hP.ne']
    have hη₀ : targetSnr Rhat₀ / (κ * P) = (targetSnr Rhat₀ / κ) / P := by
      field_simp [hκ.ne', hP.ne']
    rw [hν₁, hν₂, hη₀]
    have hcoeff :
        targetSnr Rhat₀ * targetSnr Rhat₁ ^ 2 * (1 + targetSnr Rhat₀) / (2 * κ * P ^ 2) =
        ((1 - -(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁)) *
            (targetSnr Rhat₀ / κ) * targetSnr Rhat₁ -
          (targetSnr Rhat₀ / κ) ^ 2 * (κ / targetSnr Rhat₀ - -κ) * targetSnr Rhat₁ *
            (2 + targetSnr Rhat₁) / 2) / P ^ 2 := by
      field_simp [hκ.ne', hε₀', hP.ne']
      ring
    rw [hcoeff]
  exact hsub.congr' heq.symm EventuallyEq.rfl

private lemma pOutIIIExpr_sub_asymp_isLittleO {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIIExpr (κ * P) P Rhat₀ Rhat₁ -
        targetSnr Rhat₀ * targetSnr Rhat₁ * (1 + targetSnr Rhat₀ / 2) / (κ * P ^ 2))
      =o[atTop] (fun P ↦ (1 / P) ^ 2) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let a := ε₀ / κ
  let m := 1 + κ * ε₁
  have hε₁ : 0 < ε₁ := targetSnr_pos hR₁
  have hm : 0 < m := by positivity
  have hleft :
      (fun P : ℝ ↦ (1 - Real.exp (-a / P)) - (a / P + (-a ^ 2 / 2) / P ^ 2)) =o[atTop]
        (fun P : ℝ ↦ (1 / P) ^ 2) := by
    refine (exp_div_taylor_two (-a)).neg_left.congr'
      (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl
    ring
  have hright_inner :
      (fun P : ℝ ↦ (1 - Real.exp (-(a * m) / P)) / m - (a / P + (-a ^ 2 * m / 2) / P ^ 2))
        =o[atTop] (fun P : ℝ ↦ (1 / P) ^ 2) := by
    have h1 := ((exp_div_taylor_two (-(a * m))).const_mul_left m⁻¹).neg_left
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    field_simp [hm.ne', hP.ne']
    ring
  have hright := mul_inv_quad_taylor (exp_div_sub_linear_isBigO (-ε₁)) hright_inner
  have hsub := hleft.sub hright
  have heq : (fun P ↦ pOutIIIExpr (κ * P) P Rhat₀ Rhat₁ -
      ε₀ * ε₁ * (1 + ε₀ / 2) / (κ * P ^ 2)) =ᶠ[atTop]
      (fun P ↦ ((1 - Real.exp (-a / P)) - (a / P + (-a ^ 2 / 2) / P ^ 2)) -
        (Real.exp (-ε₁ / P) * ((1 - Real.exp (-(a * m) / P)) / m) -
          (a / P + (-ε₁ * a + (-a ^ 2 * m / 2)) / P ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [pOutIIIExpr_def, etaParam_def, etaParam_def]
    dsimp only [ε₀, ε₁, a, m]
    have hm_eq : κ * P * (targetSnr Rhat₁ / P) + 1 = 1 + κ * targetSnr Rhat₁ := by
      field_simp [hP.ne']; ring
    have hexp_in :
        -(targetSnr Rhat₀ / (κ * P)) * (κ * P * (targetSnr Rhat₁ / P) + 1) =
          -(targetSnr Rhat₀ / κ * (1 + κ * targetSnr Rhat₁)) / P := by
      rw [hm_eq]; field_simp [hκ.ne', hP.ne']
    have hη₀ : -(targetSnr Rhat₀ / (κ * P)) = -(targetSnr Rhat₀ / κ) / P := by
      field_simp [hκ.ne', hP.ne']
    rw [hexp_in, hm_eq, hη₀]
    have hcoeff :
        targetSnr Rhat₀ * targetSnr Rhat₁ * (1 + targetSnr Rhat₀ / 2) / (κ * P ^ 2) =
          (targetSnr Rhat₀ / κ / P + (-(targetSnr Rhat₀ / κ) ^ 2 / 2) / P ^ 2) -
            (targetSnr Rhat₀ / κ / P +
              (-targetSnr Rhat₁ * (targetSnr Rhat₀ / κ) +
                (-(targetSnr Rhat₀ / κ) ^ 2 * (1 + κ * targetSnr Rhat₁) / 2)) / P ^ 2) := by
      field_simp [hκ.ne', hP.ne']
      ring
    rw [hcoeff]
    simp only [neg_div]
    ring
  exact hsub.congr' heq.symm EventuallyEq.rfl

private lemma deltaPOutIIExpr_sub_asymp_isLittleO {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) :
    (fun P ↦ deltaPOutIIExpr (κ * P) P Rhat₀ Rhat₁ -
        targetSnr Rhat₀ ^ 2 * targetSnr Rhat₁ ^ 2 * (1 + targetSnr Rhat₁) / (2 * κ * P ^ 2))
      =o[atTop] (fun P ↦ (1 / P) ^ 2) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  have hsub := exp_div_mul_muRepaired_sub_taylor_two
    (-(ε₀ + ε₁ + ε₀ * ε₁)) (-ε₁) (ε₀ / κ) ε₁ (-κ) (κ * ε₁)
  have heq : (fun P ↦ deltaPOutIIExpr (κ * P) P Rhat₀ Rhat₁ -
      ε₀ ^ 2 * ε₁ ^ 2 * (1 + ε₁) / (2 * κ * P ^ 2)) =ᶠ[atTop]
      (fun P ↦
        (Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P) * muRepaired ((ε₀ / κ) / P) ε₁ (-κ) -
          Real.exp (-ε₁ / P) * muRepaired ((ε₀ / κ) / P) ε₁ (κ * ε₁)) -
        ((-(ε₀ + ε₁ + ε₀ * ε₁) - -ε₁) * (ε₀ / κ) * ε₁ -
          (ε₀ / κ) ^ 2 * (-κ - κ * ε₁) * ε₁ * (2 + ε₁) / 2) / P ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [deltaPOutIIExpr_def, etaParam_def, etaParam_def]
    dsimp only [ε₀, ε₁]
    have hη₀ : targetSnr Rhat₀ / (κ * P) = (targetSnr Rhat₀ / κ) / P := by
      field_simp [hκ.ne', hP.ne']
    have hν₁ : -(κ * P) / P = -κ := by field_simp [hP.ne']
    have hν₂ : κ * P * (targetSnr Rhat₁ / P) = κ * targetSnr Rhat₁ := by field_simp [hP.ne']
    rw [hη₀, hν₁, hν₂]
    have hcoeff :
        targetSnr Rhat₀ ^ 2 * targetSnr Rhat₁ ^ 2 * (1 + targetSnr Rhat₁) / (2 * κ * P ^ 2) =
          ((-(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁) -
              -targetSnr Rhat₁) * (targetSnr Rhat₀ / κ) * targetSnr Rhat₁ -
            (targetSnr Rhat₀ / κ) ^ 2 * (-κ - κ * targetSnr Rhat₁) * targetSnr Rhat₁ *
              (2 + targetSnr Rhat₁) / 2) / P ^ 2 := by
      field_simp [hκ.ne', hP.ne']
      ring
    rw [hcoeff]
    simp only [neg_div]
  exact hsub.congr' heq.symm EventuallyEq.rfl

/-! ### Remark 1: High-SNR Asymptotics of Cases I–III and Total Outage -/

/-- Remark 1 (`P_out^(I)`): `P_out^(I) ~ η₁ = ε₁ / P` as `P → ∞` for any power ratio `κ > 0`. -/
theorem pOutIExpr_isEquivalent {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIExpr (κ * P) P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let a := ε₀ / κ
  have hε₀ : 0 < ε₀ := targetSnr_pos hR₀
  have hε₁ : 0 < ε₁ := targetSnr_pos hR₁
  have h1 := exp_div_taylor_one (-a)
  have h2 := exp_div_mul_muRepaired_taylor_one 1 a ε₁ (κ / ε₀)
  have h3 := exp_div_taylor_one (-(a * (1 + ε₁) + ε₁))
  have hcomb := (h1.sub h2).sub h3
  have heq : (fun P ↦ pOutIExpr (κ * P) P Rhat₀ Rhat₁ - ε₁ / P) =ᶠ[atTop]
      (fun P ↦ (Real.exp (-a / P) - (1 + (-a) / P)) -
        (Real.exp (1 / P) * muRepaired (a / P) ε₁ (κ / ε₀) - a * ε₁ / P) -
        (Real.exp (-(a * (1 + ε₁) + ε₁) / P) - (1 + (-(a * (1 + ε₁) + ε₁)) / P))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [pOutIExpr_def, etaParam_def, etaParam_def]
    dsimp only [ε₀, ε₁, a]
    have hε₀' : targetSnr Rhat₀ ≠ 0 := hε₀.ne'
    have hν₁ : 1 / (P * (targetSnr Rhat₀ / (κ * P))) = κ / targetSnr Rhat₀ := by
      field_simp [hκ.ne', hε₀', hP.ne']
    have hexp3 : -(targetSnr Rhat₀ / (κ * P)) * (1 + targetSnr Rhat₁) - targetSnr Rhat₁ / P =
        -(targetSnr Rhat₀ / κ * (1 + targetSnr Rhat₁) + targetSnr Rhat₁) / P := by
      field_simp [hκ.ne', hP.ne']; ring
    have hη₀ : targetSnr Rhat₀ / (κ * P) = (targetSnr Rhat₀ / κ) / P := by
      field_simp [hκ.ne', hP.ne']
    rw [hν₁, hexp3, hη₀]
    simp only [neg_div]
    ring
  have hsub := hcomb.congr' heq.symm EventuallyEq.rfl
  simpa only [etaParam_def] using isEquivalent_div_of_sub_isLittleO hε₁.ne' hsub

/-- Diagonal (`P₀ = P₁ = P`) specialization of `pOutIExpr_isEquivalent`. -/
theorem pOutIExpr_diag_isEquivalent {Rhat₀ Rhat₁ : ℝ} (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIExpr P P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
  simpa only [one_mul] using pOutIExpr_isEquivalent zero_lt_one hR₀ hR₁

/-- Remark 1 (`P_out^(II)`, repaired):
`P_out^(II) ~ ε₀ ε₁² (1 + ε₀) / (2 κ P²)` as `P → ∞`. -/
theorem pOutIIExpr_isEquivalent {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIExpr (κ * P) P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ * targetSnr Rhat₁ ^ 2 *
        (1 + targetSnr Rhat₀) / (2 * κ * P ^ 2)) := by
  have hε₀ : 0 < targetSnr Rhat₀ := targetSnr_pos hR₀
  have hε₁ : 0 < targetSnr Rhat₁ := targetSnr_pos hR₁
  exact isEquivalent_const_div_mul_sq (by positivity) (by positivity)
    (pOutIIExpr_sub_asymp_isLittleO hκ hR₀ (Rhat₁ := Rhat₁))

/-- Diagonal (`P₀ = P₁ = P`) specialization of `pOutIIExpr_isEquivalent`:
`P_out^(II) ~ ε₀ ε₁² (1 + ε₀) / (2 P²)`. -/
theorem pOutIIExpr_diag_isEquivalent {Rhat₀ Rhat₁ : ℝ} (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIExpr P P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ * targetSnr Rhat₁ ^ 2 * (1 + targetSnr Rhat₀) / (2 * P ^ 2)) := by
  simpa only [one_mul, mul_one] using pOutIIExpr_isEquivalent zero_lt_one hR₀ hR₁

/-- Higher-order decay of Case II outage: `P_out^(II) = o(1 / P)` as `P → ∞`. -/
theorem pOutIIExpr_isLittleO_inv {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIExpr (κ * P) P Rhat₀ Rhat₁) =o[atTop] (fun P ↦ 1 / P) :=
  isLittleO_inv_of_isEquivalent_div_mul_sq (pOutIIExpr_isEquivalent hκ hR₀ hR₁)

/-- Remark 1 (`P_out^(III)`, repaired):
`P_out^(III) ~ ε₀ ε₁ (1 + ε₀ / 2) / (κ P²)` as `P → ∞`. -/
theorem pOutIIIExpr_isEquivalent {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIIExpr (κ * P) P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ * targetSnr Rhat₁ *
        (1 + targetSnr Rhat₀ / 2) / (κ * P ^ 2)) := by
  have hε₀ : 0 < targetSnr Rhat₀ := targetSnr_pos hR₀
  have hε₁ : 0 < targetSnr Rhat₁ := targetSnr_pos hR₁
  exact isEquivalent_const_div_mul_sq (by positivity) hκ.ne'
    (pOutIIIExpr_sub_asymp_isLittleO hκ hR₁ (Rhat₀ := Rhat₀))

/-- Diagonal (`P₀ = P₁ = P`) specialization of `pOutIIIExpr_isEquivalent`:
`P_out^(III) ~ ε₀ ε₁ (1 + ε₀ / 2) / P²`. -/
theorem pOutIIIExpr_diag_isEquivalent {Rhat₀ Rhat₁ : ℝ} (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIIExpr P P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ * targetSnr Rhat₁ * (1 + targetSnr Rhat₀ / 2) / P ^ 2) := by
  simpa only [one_mul] using pOutIIIExpr_isEquivalent zero_lt_one hR₀ hR₁

/-- Higher-order decay of Case III outage: `P_out^(III) = o(1 / P)` as `P → ∞`. -/
theorem pOutIIIExpr_isLittleO_inv {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutIIIExpr (κ * P) P Rhat₀ Rhat₁) =o[atTop] (fun P ↦ 1 / P) :=
  isLittleO_inv_of_isEquivalent_div_mul_sq (pOutIIIExpr_isEquivalent hκ hR₀ hR₁)

/-- Remark 1 (`P_out`): total outage probability satisfies `P_out ~ η₁ = ε₁ / P` as `P → ∞`
for all `κ > 0` and all `Rhat₀, Rhat₁ > 0`. -/
theorem pOutExpr_isEquivalent {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutExpr (κ * P) P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
  have hε₁ : 0 < targetSnr Rhat₁ := targetSnr_pos hR₁
  have hO : (fun P : ℝ ↦ 1 / P) =O[atTop] (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
    have heq : (fun P : ℝ ↦ 1 / P) =
        fun P ↦ (targetSnr Rhat₁)⁻¹ * etaParam (targetSnr Rhat₁) P := by
      ext P; rw [etaParam_def]; field_simp [hε₁.ne']
    rw [heq]
    exact (isBigO_refl (fun P ↦ etaParam (targetSnr Rhat₁) P) atTop).const_mul_left _
  have hI := (pOutIExpr_isEquivalent hκ hR₀ hR₁).isLittleO
  have hII := (pOutIIExpr_isLittleO_inv hκ hR₀ hR₁).trans_isBigO hO
  have hIII := (pOutIIIExpr_isLittleO_inv hκ hR₀ hR₁).trans_isBigO hO
  refine ((hI.add hII).add hIII).congr'
    (Eventually.of_forall fun P ↦ ?_) EventuallyEq.rfl |>.isEquivalent
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [← pOutIExpr_add_pOutIIExpr_add_pOutIIIExpr]
  ring

/-- Diagonal (`P₀ = P₁ = P`) specialization of `pOutExpr_isEquivalent`. -/
theorem pOutExpr_diag_isEquivalent {Rhat₀ Rhat₁ : ℝ} (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ pOutExpr P P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
  simpa only [one_mul] using pOutExpr_isEquivalent zero_lt_one hR₀ hR₁

/-! ### Remark 2: Diversity Gain 1 Without `ε₀ ε₁ < 1` and QoS-SIC Error Floor -/

/-- Remark 2: the proposed RS scheme achieves diversity gain `1` for ALL `κ > 0` and ALL
`Rhat₀, Rhat₁ > 0` (without requiring `ε₀ ε₁ < 1`). -/
theorem diversityGain_pOutExpr {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    Tendsto (fun P ↦ -Real.log (pOutExpr (κ * P) P Rhat₀ Rhat₁) / Real.log P)
      atTop (𝓝 1) := by
  let ε₁ := targetSnr Rhat₁
  have hε₁ : 0 < ε₁ := targetSnr_pos hR₁
  have heq := pOutExpr_isEquivalent hκ hR₀ hR₁
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := heq.exists_eq_mul
  have hφ_pos : ∀ᶠ P in atTop, 0 < φ P := hφ_lim.eventually_const_lt zero_lt_one
  have hlogφ : Tendsto (fun P ↦ Real.log (φ P)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log one_ne_zero
    simpa only [Real.log_one, Function.comp_def] using hcont.tendsto.comp hφ_lim
  have hnum : Tendsto (fun P ↦ Real.log (φ P) + Real.log ε₁) atTop (𝓝 (0 + Real.log ε₁)) :=
    hlogφ.add tendsto_const_nhds
  have hdiv : Tendsto (fun P ↦ (Real.log (φ P) + Real.log ε₁) / Real.log P) atTop (𝓝 0) :=
    hnum.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun P ↦ 1 - (Real.log (φ P) + Real.log ε₁) / Real.log P) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  refine hlim.congr' ?_
  filter_upwards [hφ_pos, hφ_eq, eventually_gt_atTop (1 : ℝ)] with P hφP hPeq hP1
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hlogP : Real.log P ≠ 0 := (Real.log_pos hP1).ne'
  have hPeq' : pOutExpr (κ * P) P Rhat₀ Rhat₁ = φ P * ε₁ / P := by
    have h1 := hPeq
    dsimp only [Pi.mul_apply] at h1
    rw [etaParam_def] at h1
    linarith [show φ P * (ε₁ / P) = φ P * ε₁ / P by ring]
  rw [hPeq', Real.log_div (mul_pos hφP hε₁).ne' hP0.ne',
    Real.log_mul hφP.ne' hε₁.ne']
  field_simp [hlogP]
  ring

/-- Diagonal (`P₀ = P₁ = P`) specialization of `diversityGain_pOutExpr`. -/
theorem diversityGain_pOutExpr_diag {Rhat₀ Rhat₁ : ℝ} (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    Tendsto (fun P ↦ -Real.log (pOutExpr P P Rhat₀ Rhat₁) / Real.log P) atTop (𝓝 1) := by
  simpa only [one_mul] using diversityGain_pOutExpr zero_lt_one hR₀ hR₁

/-- Algebraic identity equating the limiting QoS-SIC Case II difference with
`pOutIIQoSSICAsympExpr` when `0 < P₀, P₁, Rhat₀, Rhat₁`. -/
theorem pOutIIQoSSICAboveExpr_eq_asymp_sub {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    P₁ * targetSnr Rhat₀ / (P₀ + targetSnr Rhat₀ * P₁) -
        P₁ / (P₀ * targetSnr Rhat₁ + P₁) =
      pOutIIQoSSICAsympExpr P₀ P₁ Rhat₀ Rhat₁ := by
  have hε₀ : 0 < targetSnr Rhat₀ := targetSnr_pos hR₀
  have hε₁ : 0 < targetSnr Rhat₁ := targetSnr_pos hR₁
  have hd₁ : P₀ + targetSnr Rhat₀ * P₁ ≠ 0 := by positivity
  have hd₂ : P₀ * targetSnr Rhat₁ + P₁ ≠ 0 := by positivity
  rw [pOutIIQoSSICAsympExpr_def]
  field_simp [hd₁, hd₂]
  ring

/-- High-SNR limit of the exact QoS-SIC Case II outage probability (`ε₀ ε₁ ≥ 1`):
`pOutIIQoSSICAboveExpr (κ * P) P → pOutIIQoSSICAsympExpr κ 1`. -/
theorem tendsto_pOutIIQoSSICAboveExpr {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    Tendsto (fun P ↦ pOutIIQoSSICAboveExpr (κ * P) P Rhat₀ Rhat₁) atTop
      (𝓝 (pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁)) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  have hε₀ : 0 < ε₀ := targetSnr_pos hR₀
  have hε₁ : 0 < ε₁ := targetSnr_pos hR₁
  have hc₁ : κ + ε₀ * 1 ≠ 0 := by positivity
  have hc₂ : κ * ε₁ + 1 ≠ 0 := by positivity
  have ht₁ : Tendsto (fun P ↦ (1 * ε₀ / (κ + ε₀ * 1)) * Real.exp (-(ε₀ / κ) / P))
      atTop (𝓝 (1 * ε₀ / (κ + ε₀ * 1))) := by
    simpa only [mul_one] using
      tendsto_const_nhds.mul (tendsto_exp_div_one (-(ε₀ / κ)))
  have ht₂ : Tendsto (fun P ↦ (1 / (κ * ε₁ + 1)) * Real.exp (-(ε₁ * (1 + ε₀) + ε₀ / κ) / P))
      atTop (𝓝 (1 / (κ * ε₁ + 1))) := by
    simpa only [mul_one] using
      tendsto_const_nhds.mul (tendsto_exp_div_one (-(ε₁ * (1 + ε₀) + ε₀ / κ)))
  have hlim : Tendsto (fun P ↦
      (1 * ε₀ / (κ + ε₀ * 1)) * Real.exp (-(ε₀ / κ) / P) -
        (1 / (κ * ε₁ + 1)) * Real.exp (-(ε₁ * (1 + ε₀) + ε₀ / κ) / P))
      atTop (𝓝 (pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁)) := by
    rw [← pOutIIQoSSICAboveExpr_eq_asymp_sub hκ zero_lt_one hR₀ hR₁]
    exact ht₁.sub ht₂
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  rw [pOutIIQoSSICAboveExpr_def, etaParam_def, etaParam_def]
  dsimp only [ε₀, ε₁]
  have hd₁ : κ * P + targetSnr Rhat₀ * P ≠ 0 := by positivity
  have hd₂ : κ * P * targetSnr Rhat₁ + P ≠ 0 := by positivity
  have hexp₁ : -(targetSnr Rhat₀ / (κ * P)) = -(targetSnr Rhat₀ / κ) / P := by
    field_simp [hκ.ne', hP.ne']
  have hexp₂ : -(targetSnr Rhat₁ / P) * (1 + targetSnr Rhat₀) - targetSnr Rhat₀ / (κ * P) =
      -(targetSnr Rhat₁ * (1 + targetSnr Rhat₀) + targetSnr Rhat₀ / κ) / P := by
    field_simp [hκ.ne', hP.ne']; ring
  rw [hexp₁, hexp₂]
  have hfac₁ :
      P * targetSnr Rhat₀ * Real.exp (-(targetSnr Rhat₀ / κ) / P) /
          (κ * P + targetSnr Rhat₀ * P) =
        (1 * targetSnr Rhat₀ / (κ + targetSnr Rhat₀ * 1)) *
          Real.exp (-(targetSnr Rhat₀ / κ) / P) := by
    field_simp [hd₁, hc₁]
  have hfac₂ :
      P * Real.exp (-(targetSnr Rhat₁ * (1 + targetSnr Rhat₀) + targetSnr Rhat₀ / κ) / P) /
          (κ * P * targetSnr Rhat₁ + P) =
        (1 / (κ * targetSnr Rhat₁ + 1)) *
          Real.exp (-(targetSnr Rhat₁ * (1 + targetSnr Rhat₀) + targetSnr Rhat₀ / κ) / P) := by
    field_simp [hd₂, hc₂]
  rw [hfac₁, hfac₂]

/-- Whenever `1 < ε₀ ε₁`, the limiting QoS-SIC Case II outage floor is strictly positive. -/
theorem pOutIIQoSSICAsympExpr_pos_of_one_lt {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hprod : 1 < targetSnr Rhat₀ * targetSnr Rhat₁) :
    0 < pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁ := by
  have hgt_neg1₀ : -1 < targetSnr Rhat₀ := by
    rw [targetSnr_def, lt_sub_iff_add_lt']
    simpa only [add_neg_cancel] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) Rhat₀
  have hgt_neg1₁ : -1 < targetSnr Rhat₁ := by
    rw [targetSnr_def, lt_sub_iff_add_lt']
    simpa only [add_neg_cancel] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) Rhat₁
  have hε₀ : 0 < targetSnr Rhat₀ := by
    by_contra hle
    have hle' : targetSnr Rhat₀ ≤ 0 := not_lt.mp hle
    rcases le_or_gt (targetSnr Rhat₁) 0 with h₁ | h₁
    · have : targetSnr Rhat₀ * targetSnr Rhat₁ < 1 := by nlinarith
      linarith
    · have : targetSnr Rhat₀ * targetSnr Rhat₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' h₁.le
      linarith
  have hε₁ : 0 < targetSnr Rhat₁ := by
    by_contra hle
    have hle' : targetSnr Rhat₁ ≤ 0 := not_lt.mp hle
    have : targetSnr Rhat₀ * targetSnr Rhat₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε₀.le hle'
    linarith
  rw [pOutIIQoSSICAsympExpr_def]
  have hsub : 0 < targetSnr Rhat₀ * targetSnr Rhat₁ - 1 := sub_pos.mpr hprod
  positivity

/-- When `1 < ε₀ ε₁`, the QoS-SIC Case II outage floor yields diversity gain `0`. -/
theorem diversityGain_pOutIIQoSSICAboveExpr_zero {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 < targetSnr Rhat₀ * targetSnr Rhat₁) :
    Tendsto (fun P ↦ -Real.log (pOutIIQoSSICAboveExpr (κ * P) P Rhat₀ Rhat₁) / Real.log P)
      atTop (𝓝 0) := by
  let L := pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁
  have hL : 0 < L := pOutIIQoSSICAsympExpr_pos_of_one_lt hκ hprod
  have hcont : ContinuousAt Real.log L := Real.continuousAt_log hL.ne'
  have hlog : Tendsto (fun P ↦ -Real.log (pOutIIQoSSICAboveExpr (κ * P) P Rhat₀ Rhat₁))
      atTop (𝓝 (-Real.log L)) :=
    (hcont.tendsto.comp (tendsto_pOutIIQoSSICAboveExpr hκ hR₀ hR₁)).neg
  exact hlog.div_atTop Real.tendsto_log_atTop

/-! ### Remark 3: High-SNR Vanishing of `ΔP_out^(II)` -/

/-- Exact quadratic asymptotic of the NH-SIC vs. RS Case II gap `ΔP_out^(II)`:
`ΔP_out^(II) ~ ε₀² ε₁² (1 + ε₁) / (2 κ P²)` as `P → ∞`. -/
theorem deltaPOutIIExpr_isEquivalent {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ deltaPOutIIExpr (κ * P) P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ ^ 2 * targetSnr Rhat₁ ^ 2 *
        (1 + targetSnr Rhat₁) / (2 * κ * P ^ 2)) := by
  have hε₀ : 0 < targetSnr Rhat₀ := targetSnr_pos hR₀
  have hε₁ : 0 < targetSnr Rhat₁ := targetSnr_pos hR₁
  exact isEquivalent_const_div_mul_sq (by positivity) (by positivity)
    (deltaPOutIIExpr_sub_asymp_isLittleO hκ (Rhat₀ := Rhat₀) (Rhat₁ := Rhat₁))

/-- Diagonal (`P₀ = P₁ = P`) specialization of `deltaPOutIIExpr_isEquivalent`:
`ΔP_out^(II) ~ ε₀² ε₁² (1 + ε₁) / (2 P²)`. -/
theorem deltaPOutIIExpr_diag_isEquivalent {Rhat₀ Rhat₁ : ℝ}
    (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ deltaPOutIIExpr P P Rhat₀ Rhat₁) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ ^ 2 * targetSnr Rhat₁ ^ 2 *
        (1 + targetSnr Rhat₁) / (2 * P ^ 2)) := by
  simpa only [one_mul, mul_one] using deltaPOutIIExpr_isEquivalent zero_lt_one hR₀ hR₁

/-- Quadratic decay rate `ΔP_out^(II) = O(P⁻²)` as `P → ∞`. -/
theorem deltaPOutIIExpr_isBigO_invSq {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    (fun P ↦ deltaPOutIIExpr (κ * P) P Rhat₀ Rhat₁) =O[atTop] (fun P ↦ (1 / P) ^ 2) :=
  isBigO_invSq_of_isEquivalent_div_mul_sq (deltaPOutIIExpr_isEquivalent hκ hR₀ hR₁)

/-- Remark 3: `ΔP_out^(II) → 0` as `P → ∞` for any power ratio `κ > 0`. -/
theorem tendsto_deltaPOutIIExpr_zero {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    Tendsto (fun P ↦ deltaPOutIIExpr (κ * P) P Rhat₀ Rhat₁) atTop (𝓝 0) :=
  (deltaPOutIIExpr_isBigO_invSq hκ hR₀ hR₁).trans_tendsto
    (by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      tendsto_one_div_atTop_nhds_zero.pow 2)

/-- Diagonal (`P₀ = P₁ = P`) specialization of `tendsto_deltaPOutIIExpr_zero`. -/
theorem tendsto_deltaPOutIIExpr_diag_zero {Rhat₀ Rhat₁ : ℝ}
    (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    Tendsto (fun P ↦ deltaPOutIIExpr P P Rhat₀ Rhat₁) atTop (𝓝 0) := by
  simpa only [one_mul] using tendsto_deltaPOutIIExpr_zero zero_lt_one hR₀ hR₁

/-- Remark 3: the difference between NH-SIC and RS Case II outage probabilities vanishes at
high SNR: `P̃_out^(II) - P_out^(II) → 0` as `P → ∞`. -/
theorem tendsto_pOutIINHSICExpr_sub_pOutIIExpr_zero {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    Tendsto (fun P ↦ pOutIINHSICExpr (κ * P) P Rhat₀ Rhat₁ - pOutIIExpr (κ * P) P Rhat₀ Rhat₁)
      atTop (𝓝 0) := by
  simpa only [pOutIINHSICExpr_sub_pOutIIExpr] using tendsto_deltaPOutIIExpr_zero hκ hR₀ hR₁

end Papers.arxiv_2204_06157

end

end
