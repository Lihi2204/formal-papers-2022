module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.ProductEnsemble.SaddleBounds

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Tail Decays and Laplace Saddle-Point Step for Product Kernels

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the tail
decay bounds on `Iic V₀`, the rescaled change of variables on `Ioi V₀`, and the inductive step
for `prodLog (m + 1) u` (`ABEv2.tex`, unnumbered large-$N$ potential asymptotic, Section 1.3,
lines 608–613).

## Main declarations

- `Papers.arxiv_2206_08815.integrable_exp_neg_half_mul_pow_ker`
- `Papers.arxiv_2206_08815.tendsto_Iic_tail_zero`
- `Papers.arxiv_2206_08815.integral_Ioi_change_var`
- `Papers.arxiv_2206_08815.prodPhi_mul_scale_eq`
- `Papers.arxiv_2206_08815.prodLog_succ_limit_step`

## Source correspondence

- `ABEv2.tex`, Section 1.3 (`\eqref{Q products}`, lines 608–615)
  and Definition 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Tail integral decay on `Iic V₀` and change of variables on `Ioi V₀` -/

/-- Integrability of `v ↦ exp (-v / 2) * exp (u - v) ^ k * exp (-exp (u - v))` on `ℝ`. -/
theorem integrable_exp_neg_half_mul_pow_ker (u : ℝ) (k : ℕ) :
    Integrable (fun v : ℝ ↦ Real.exp (-v / 2) * Real.exp (u - v) ^ k *
      Real.exp (-Real.exp (u - v))) := by
  have hbase : Integrable (fun w : ℝ ↦ Real.exp ((k + 1 / 2 : ℝ) * w) *
      Real.exp (-Real.exp w)) := by
    refine ((integrable_comp_exp (fun x : ℝ ↦ Real.exp (-x) * x ^ ((k + 1 / 2 : ℝ) - 1))).mpr
      (Real.GammaIntegral_convergent (by positivity))).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [smul_eq_mul, ← Real.exp_mul, mul_comm w ((k + 1 / 2 : ℝ) - 1),
      mul_comm (Real.exp (-Real.exp w)), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ((hbase.comp_sub_left u).const_mul (Real.exp (-u / 2))).congr
    (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1; ring)

/-- Super-exponential decay of the lower-tail integral over `Iic V₀` relative to the
Laplace prefactor `exp ((m + 1) * R(u) + m / (2 * (m + 1)) * u)`. -/
theorem tendsto_Iic_tail_zero {m : ℕ} (hm : 1 ≤ m) (V₀ : ℝ) (p k : ℕ) :
    Tendsto (fun u : ℝ ↦
      Real.exp ((p : ℝ) * (u / ((m + 1 : ℕ) : ℝ))) *
        Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
          (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) *
        ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ k *
          Real.exp (-Real.exp (u - v))) atTop (𝓝 0) := by
  let gL : ℝ → ℝ := fun v ↦ Real.exp (-v / 2) * Real.exp (-(1 / 2 : ℝ) * Real.exp (V₀ - v))
  have hgL_int : Integrable gL := by
    have hbase : Integrable (fun w : ℝ ↦ Real.exp (1 / 2 * w) * Real.exp (-Real.exp w)) := by
      refine ((integrable_comp_exp (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1))).mpr
        (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2))).congr
        (Eventually.of_forall fun w ↦ ?_)
      dsimp only; rw [smul_eq_mul, ← Real.exp_mul, mul_comm w ((1 / 2 : ℝ) - 1),
        mul_comm (Real.exp (-Real.exp w)), ← mul_assoc, ← Real.exp_add]; congr 2; ring
    refine ((hbase.comp_neg.comp_sub_right (V₀ + Real.log (1 / 2))).const_mul
      (Real.exp (-(V₀ + Real.log (1 / 2)) / 2))).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp [gL]; rw [← mul_assoc, ← Real.exp_add, show -(V₀ + Real.log (1 / 2)) / 2 +
      1 / 2 * -(v - (V₀ + Real.log (1 / 2))) = -v / 2 by ring,
      show -(v - (V₀ + Real.log (1 / 2))) = Real.log (1 / 2) + (V₀ - v) by ring,
      Real.exp_add, Real.exp_log (by norm_num), ← neg_mul]
  let IL : ℝ := ∫ v in Iic V₀, gL v
  have hIL_nn : 0 ≤ IL := setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by dsimp [gL]; positivity
  let A : ℝ := (p : ℝ) / ((m + 1 : ℕ) : ℝ) * 2 + (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * 2 +
    ((m + 1 : ℕ) : ℝ)
  let B : ℝ := 1 / 2 * Real.exp (-V₀)
  let Ck : ℝ := (2 ^ k * (k.factorial : ℝ)) * Real.exp (1 / 2) * IL
  have hB : 0 < B := by dsimp [B]; positivity
  have hlim_exp : Tendsto (fun u : ℝ ↦ Ck * Real.exp (A * Real.exp (u / 2) -
      B * Real.exp (u / 2) ^ 2)) atTop (𝓝 0) := by
    have hX : Tendsto (fun u : ℝ ↦ Real.exp (u / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
    have hpoly : Tendsto (fun X : ℝ ↦ -(X * (B * X - A))) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_atTop₀
        ((tendsto_id.const_mul_atTop hB).atTop_add (tendsto_const_nhds (x := -A))))).congr
        (fun X ↦ by dsimp; ring)
    simpa using ((Real.tendsto_exp_atBot.comp (hpoly.comp hX)).const_mul Ck).congr
      (fun u ↦ congrArg (Ck * Real.exp ·) (by dsimp; ring))
  refine squeeze_zero' (Eventually.of_forall fun u ↦ ?_) ?_ hlim_exp
  · refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity)
  · filter_upwards [eventually_ge_atTop (max V₀ 0)] with u hu
    have huV : V₀ ≤ u := (le_max_left _ _).trans hu
    have hu0 : 0 ≤ u := (le_max_right _ _).trans hu
    have hint_le : ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ k *
        Real.exp (-Real.exp (u - v)) ≤
        (2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2) *
          Real.exp (-(1 / 2) * Real.exp (u - V₀))) * IL := by
      dsimp only [IL]; rw [← integral_const_mul]
      refine setIntegral_mono_on (integrable_exp_neg_half_mul_pow_ker u k).integrableOn
        (hgL_int.integrableOn.const_mul _) measurableSet_Iic fun v (hv : v ≤ V₀) ↦ ?_
      have hxk := Real.pow_div_factorial_le_exp (Real.exp (u - v) / 2) (by positivity) k
      have hpow : Real.exp (u - v) ^ k ≤
          2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2 * Real.exp (u - v)) := by
        rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hxk
        have h2 := mul_le_mul_of_nonneg_left hxk (pow_nonneg (two_pos.le : (0 : ℝ) ≤ 2) k)
        calc Real.exp (u - v) ^ k = (2 : ℝ) ^ k * (Real.exp (u - v) ^ k / (2 : ℝ) ^ k) := by
              rw [mul_div_cancel₀ _ (by positivity)]
          _ ≤ (2 : ℝ) ^ k * (Real.exp (Real.exp (u - v) / 2) * (k.factorial : ℝ)) := h2
          _ = 2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2 * Real.exp (u - v)) := by
              rw [show Real.exp (u - v) / 2 = 1 / 2 * Real.exp (u - v) by ring,
                mul_comm (Real.exp _), ← mul_assoc]
      have hab : 0 ≤ (Real.exp (u - V₀) - 1) * (Real.exp (V₀ - v) - 1) :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
          (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
      have hexp_uv : Real.exp (u - V₀) * Real.exp (V₀ - v) = Real.exp (u - v) := by
        rw [← Real.exp_add]; congr 1; ring
      have hker1 : Real.exp (u - v) ^ k * Real.exp (-(1 / 2) * Real.exp (u - v)) ≤
          2 ^ k * (k.factorial : ℝ) := by
        have hp := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(1 / 2) * Real.exp (u - v))).le
        have hcan : Real.exp (1 / 2 * Real.exp (u - v)) *
            Real.exp (-(1 / 2) * Real.exp (u - v)) = 1 := by rw [← Real.exp_add]; simp
        rwa [mul_assoc, hcan, mul_one] at hp
      have hker2 : Real.exp (-(1 / 2) * Real.exp (u - v)) ≤ Real.exp (1 / 2) *
          Real.exp (-(1 / 2) * Real.exp (u - V₀)) * Real.exp (-(1 / 2) * Real.exp (V₀ - v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hprod : Real.exp (u - v) ^ k * Real.exp (-Real.exp (u - v)) ≤
          (2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2) *
            Real.exp (-(1 / 2) * Real.exp (u - V₀))) *
            Real.exp (-(1 / 2) * Real.exp (V₀ - v)) := by
        have h_eq : Real.exp (-Real.exp (u - v)) =
            Real.exp (-(1 / 2) * Real.exp (u - v)) * Real.exp (-(1 / 2) * Real.exp (u - v)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h_eq, ← mul_assoc]
        exact (mul_le_mul hker1 hker2 (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      have hmul_le := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-v / 2)).le
      rw [← mul_assoc] at hmul_le
      exact hmul_le.trans_eq (by dsimp only [gL]; ring)
    have hpre_le : Real.exp ((p : ℝ) * (u / ((m + 1 : ℕ) : ℝ))) *
        Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
          (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) *
        Real.exp (-(1 / 2) * Real.exp (u - V₀)) ≤
        Real.exp (A * Real.exp (u / 2) - B * Real.exp (u / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hu_le : u ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hm1_ge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      have hR_le : Real.exp (u / ((m + 1 : ℕ) : ℝ)) ≤ Real.exp (u / 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hu0 zero_lt_two hm1_ge2)
      have hX2 : Real.exp (u - V₀) = Real.exp (-V₀) * Real.exp (u / 2) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      dsimp [A, B]; rw [hX2]
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
      have h1 : (p : ℝ) * (u / ((m + 1 : ℕ) : ℝ)) ≤
          ((p : ℝ) / ((m + 1 : ℕ) : ℝ) * 2) * Real.exp (u / 2) :=
        calc (p : ℝ) * (u / ((m + 1 : ℕ) : ℝ)) = ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) * u := by ring
          _ ≤ ((p : ℝ) / ((m + 1 : ℕ) : ℝ)) * (2 * Real.exp (u / 2)) :=
              mul_le_mul_of_nonneg_left hu_le hp_nn
          _ = ((p : ℝ) / ((m + 1 : ℕ) : ℝ) * 2) * Real.exp (u / 2) := by ring
      have h2 : (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u ≤
          ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * 2) * Real.exp (u / 2) :=
        (mul_le_mul_of_nonneg_left hu_le hm_nn).trans_eq (by ring)
      have h3 : ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) ≤
          ((m + 1 : ℕ) : ℝ) * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
      linarith
    calc Real.exp ((p : ℝ) * (u / ((m + 1 : ℕ) : ℝ))) *
          Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
            (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) *
          ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ k *
            Real.exp (-Real.exp (u - v))
        ≤ Real.exp ((p : ℝ) * (u / ((m + 1 : ℕ) : ℝ))) *
            Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
              (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) *
            ((2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2) *
              Real.exp (-(1 / 2) * Real.exp (u - V₀))) * IL) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Ck * (Real.exp ((p : ℝ) * (u / ((m + 1 : ℕ) : ℝ))) *
            Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
              (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) *
            Real.exp (-(1 / 2) * Real.exp (u - V₀))) := by dsimp [Ck]; ring
      _ ≤ Ck * Real.exp (A * Real.exp (u / 2) - B * Real.exp (u / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hpre_le (by dsimp [Ck]; positivity)

/-- Affine change of variables `v = v₀ + s / r` on `Ioi V₀`. -/
theorem integral_Ioi_change_var (F : ℝ → ℝ) (V₀ v₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ v in Ioi V₀, F v =
      ∫ s : ℝ, if V₀ < v₀ + s / r then r⁻¹ * F (v₀ + s / r) else 0 := by
  have hch : (∫ y : ℝ, (Ioi V₀).indicator F (v₀ + y)) =
      r⁻¹ * ∫ s : ℝ, (Ioi V₀).indicator F (v₀ + s / r) := by
    have hc := Measure.integral_comp_div (fun y ↦ (Ioi V₀).indicator F (v₀ + y)) r
    rw [smul_eq_mul, abs_of_pos hr] at hc
    rw [hc, inv_mul_cancel_left₀ hr.ne']
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun v ↦ (Ioi V₀).indicator F v) v₀, hch, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only; by_cases hs : V₀ < v₀ + s / r
  · simp [hs]
  · simp [hs]

/-- Exponential factorization of the rescaled saddle-point integrand `scale(u) * r(u)⁻¹ *
prodPhi m (v₀ + s / r) * exp (-exp (u - (v₀ + s / r)))`. -/
theorem prodPhi_mul_scale_eq {m : ℕ} (hm : 1 ≤ m) (u s : ℝ) :
    let R := Real.exp (u / ((m + 1 : ℕ) : ℝ))
    let r := Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
    let v₀ := (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u
    let err := prodLog m (v₀ + s / r) - (m : ℝ) * Real.exp ((v₀ + s / r) / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ + s / r)
    Real.exp (((m + 1 : ℕ) : ℝ) * R + (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) *
        (r⁻¹ * (prodPhi m (v₀ + s / r) * Real.exp (-Real.exp (u - (v₀ + s / r))))) =
      Real.exp (-err) *
        Real.exp (-R * prodSaddleF m (s / r) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r)) := by
  intro R r v₀ err
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlog : prodPhi m (v₀ + s / r) = Real.exp (-prodLog m (v₀ + s / r)) := by
    rw [prodLog_def, neg_neg, Real.exp_log (prodPhi_pos hm _)]
  have hinv : r⁻¹ = Real.exp (-(u / (2 * ((m + 1 : ℕ) : ℝ)))) := (Real.exp_neg _).symm
  have hys := young_prodSaddle hm u (v₀ + s / r)
  have hsub : v₀ + s / r - v₀ = s / r := by ring
  rw [hsub] at hys
  rw [hlog, hinv]
  simp only [← Real.exp_add]
  congr 1; dsimp [err, R]
  have halg : (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u - u / (2 * ((m + 1 : ℕ) : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * v₀ = 0 := by
    dsimp [v₀]; field_simp [hm_ne, hm1_ne]; ring
  linarith

/-! ### 2. Inductive step for `prodLog (m + 1)` -/

/-- Inductive step for the Laplace prefactor limit `scale(u) * prodPhi (m + 1) u → L_const` and
the unnumbered large-$N$ potential asymptotic (Section 1.3, lines 608–613) of
`prodLog (m + 1)`. -/
theorem prodLog_succ_limit_step {m : ℕ} (hm : 1 ≤ m)
    (ih₁ : Tendsto (fun u : ℝ ↦ prodLog m u - (m : ℝ) * Real.exp (u / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * u) atTop (𝓝 (prodLogAsympConst m))) :
    let L_const : ℝ := Real.exp (-prodLogAsympConst m) *
      Real.sqrt (2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ))
    Tendsto (fun u : ℝ ↦ Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
      (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) * prodPhi (m + 1) u) atTop (𝓝 L_const) ∧
    Tendsto (fun u : ℝ ↦ prodLog (m + 1) u - ((m + 1 : ℕ) : ℝ) *
      Real.exp (u / ((m + 1 : ℕ) : ℝ)) -
      (((m + 1 : ℕ) : ℝ) - 1) / (2 * ((m + 1 : ℕ) : ℝ)) * u)
      atTop (𝓝 (prodLogAsympConst (m + 1))) := by
  intro L_const
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL_pos : 0 < L_const := by dsimp [L_const]; positivity
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.mp (ih₁.eventually
    (Metric.closedBall_mem_nhds (prodLogAsympConst m) zero_lt_one))
  have hV0_err : ∀ v ≥ V₀, |prodLog m v - (m : ℝ) * Real.exp (v / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * v - prodLogAsympConst m| ≤ 1 := fun v hv ↦ by
    have h := hV₀ v hv
    rwa [Real.dist_eq] at h
  obtain ⟨hcd_m, ⟨C₀, hC₀, hbd₀⟩, _⟩ := prodPhi_contDiff_and_bounds hm
  let R : ℝ → ℝ := fun u ↦ Real.exp (u / ((m + 1 : ℕ) : ℝ))
  let r : ℝ → ℝ := fun u ↦ Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
  let v₀ : ℝ → ℝ := fun u ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u
  let scale : ℝ → ℝ := fun u ↦
    Real.exp (((m + 1 : ℕ) : ℝ) * R u + (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u)
  let I_fun : ℝ → ℝ := fun u ↦ scale u * prodPhi (m + 1) u
  have hv_tend : ∀ s : ℝ, Tendsto (fun u : ℝ ↦ v₀ u + s / r u) atTop atTop := fun s ↦ by
    have hr_tend : Tendsto (fun u ↦ s / r u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by positivity)))
    exact (tendsto_id.const_mul_atTop (by positivity : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ))).atTop_add
      hr_tend
  have hint_conv : ∀ u, Integrable (fun v ↦ prodPhi m v * Real.exp (-Real.exp (u - v))) :=
    fun u ↦ ((integrable_exp_neg_half_mul_pow_ker u 0).const_mul C₀).mono'
      (hcd_m.continuous.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (prodPhi_pos hm v).le (Real.exp_pos _).le)]
        exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbd₀ v))
          (Real.exp_pos (-Real.exp (u - v))).le).trans_eq (by ring))
  let I_L : ℝ → ℝ := fun u ↦ scale u * ∫ v in Iic V₀, prodPhi m v * Real.exp (-Real.exp (u - v))
  let I_R : ℝ → ℝ := fun u ↦ scale u * ∫ v in Ioi V₀, prodPhi m v * Real.exp (-Real.exp (u - v))
  have hIL_0 : Tendsto I_L atTop (𝓝 0) := by
    have ht_dom : Tendsto (fun u : ℝ ↦
        C₀ * (scale u * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (-Real.exp (u - v))))
        atTop (𝓝 0) := by
      simpa [scale, R, mul_zero] using (tendsto_Iic_tail_zero hm V₀ 0 0).const_mul C₀
    refine squeeze_zero (fun u ↦ mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Iic fun v _ ↦
        mul_nonneg (prodPhi_pos hm v).le (Real.exp_pos _).le)) (fun u ↦ ?_) ht_dom
    have hsub : ∫ v in Iic V₀, prodPhi m v * Real.exp (-Real.exp (u - v)) ≤
        C₀ * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (-Real.exp (u - v)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_conv u).integrableOn
        (((integrable_exp_neg_half_mul_pow_ker u 0).congr (Eventually.of_forall fun _ ↦ by
          simp only [pow_zero, mul_one])).integrableOn.const_mul C₀)
        measurableSet_Iic fun v _ ↦
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbd₀ v))
            (Real.exp_pos (-Real.exp (u - v))).le).trans_eq (by ring)
    dsimp only [I_L]
    exact (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le).trans_eq (by ring)
  let G : ℝ → ℝ → ℝ := fun u s ↦ if V₀ < v₀ u + s / r u then
    scale u * ((r u)⁻¹ * (prodPhi m (v₀ u + s / r u) *
      Real.exp (-Real.exp (u - (v₀ u + s / r u))))) else 0
  let a_g : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
  have ha_g : 0 < a_g := by positivity
  have hIR_eq : ∀ u, I_R u = ∫ s : ℝ, G u s := fun u ↦ by
    dsimp only [I_R, G]
    rw [integral_Ioi_change_var (fun v ↦ prodPhi m v * Real.exp (-Real.exp (u - v))) V₀ (v₀ u)
        (Real.exp_pos (u / (2 * ((m + 1 : ℕ) : ℝ)))), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only [r]
    by_cases hs : V₀ < v₀ u + s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte, mul_zero]
  have hG_lim : Tendsto (fun u : ℝ ↦ ∫ s : ℝ, G u s) atTop
      (𝓝 (∫ s : ℝ, Real.exp (-prodLogAsympConst m) * Real.exp (-a_g * s ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ (Real.exp (-prodLogAsympConst m + 1) * Real.exp (1 / 4)) *
        Real.exp (-s ^ 2 / (4 * (m : ℝ)))) ?_ ?_
      (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * (m : ℝ)))).const_mul
        (Real.exp (-prodLogAsympConst m + 1) * Real.exp (1 / 4))).congr
        (Eventually.of_forall fun s ↦ by dsimp only; congr 2; ring)) ?_
    · refine Eventually.of_forall fun u ↦ ?_
      have hmeas : MeasurableSet {s : ℝ | V₀ < v₀ u + s / r u} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hc : Continuous (fun s : ℝ ↦ scale u * ((r u)⁻¹ * (prodPhi m (v₀ u + s / r u) *
          Real.exp (-Real.exp (u - (v₀ u + s / r u)))))) :=
        continuous_const.mul (continuous_const.mul ((hcd_m.continuous.comp
          (by fun_prop)).mul (by fun_prop)))
      exact hc.aestronglyMeasurable.indicator hmeas |>.congr (Eventually.of_forall fun s ↦ by
        by_cases hs : V₀ < v₀ u + s / r u <;> simp [G, hs])
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      filter_upwards with s
      rw [Real.norm_eq_abs]
      by_cases hs : V₀ < v₀ u + s / r u
      · have heq := prodPhi_mul_scale_eq hm u s
        dsimp only [G]
        simp only [hs, ↓reduceIte]
        rw [heq, abs_of_nonneg (by positivity)]
        have herr := (neg_le_neg (abs_le.mp (hV0_err _ hs.le)).1)
        have hexp1 : Real.exp (-(prodLog m (v₀ u + s / r u) - (m : ℝ) * Real.exp
            ((v₀ u + s / r u) / (m : ℝ)) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u)))
            ≤ Real.exp (-prodLogAsympConst m + 1) := Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul hexp1 (exp_neg_saddle_mul_le hm hu).1 (Real.exp_pos _).le
          (by positivity)).trans_eq (by ring)
      · simp only [G, hs, ↓reduceIte, abs_zero]; positivity
    · filter_upwards with s
      have h1 : Tendsto (fun u ↦ Real.exp (-(prodLog m (v₀ u + s / r u) -
          (m : ℝ) * Real.exp ((v₀ u + s / r u) / (m : ℝ)) -
          ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u)))) atTop
          (𝓝 (Real.exp (-prodLogAsympConst m))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (ih₁.comp (hv_tend s)).neg
      have h2 : Tendsto (fun u ↦ Real.exp (-R u * prodSaddleF m (s / r u) -
          ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u))) atTop (𝓝 (Real.exp (-a_g * s ^ 2))) := by
        have hys : Tendsto (fun u ↦ s / r u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by positivity)))
        have hlin_lim := (hys.const_mul (((m : ℝ) - 1) / (2 * (m : ℝ)))).trans_eq
          (congrArg 𝓝 (mul_zero _))
        have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_saddleF_mul_exp hm s).neg.sub hlin_lim)
        rw [sub_zero, show -(((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * s ^ 2) = -a_g * s ^ 2 by
          dsimp [a_g]; ring] at hexp_lim
        exact hexp_lim.congr (fun u ↦ congrArg Real.exp (by dsimp only [R, r]; ring))
      refine ((h1.mul h2).congr' ?_)
      filter_upwards [(hv_tend s).eventually (eventually_gt_atTop V₀)] with u hu
      dsimp only [G]; simp only [hu, ↓reduceIte]; exact (prodPhi_mul_scale_eq hm u s).symm
  have hG_val : ∫ s : ℝ, Real.exp (-prodLogAsympConst m) * Real.exp (-a_g * s ^ 2) = L_const := by
    rw [integral_const_mul, integral_gaussian a_g]; dsimp [L_const, a_g]; congr 2
    field_simp [hm_pos.ne']
  have hI_split : ∀ u, I_fun u = I_L u + I_R u := fun u ↦ by
    dsimp [I_fun, I_L, I_R]; rw [← mul_add, prodPhi_succ_conv_exp hm u,
      ← integral_add_compl (s := Iic V₀) measurableSet_Iic (hint_conv u), compl_Iic]
  have hI_lim : Tendsto I_fun atTop (𝓝 L_const) := by
    rw [← hG_val, ← zero_add (∫ s, _)]
    exact (hIL_0.add (hG_lim.congr (fun u ↦ (hIR_eq u).symm))).congr (fun u ↦ (hI_split u).symm)
  refine ⟨hI_lim, ?_⟩
  rw [prodLogAsympConst_succ hm]
  have hl := (Real.continuousAt_log hL_pos.ne').tendsto.comp hI_lim |>.neg
  refine hl.congr (fun u ↦ ?_)
  dsimp [I_fun, scale, R]
  rw [Real.log_mul (Real.exp_pos _).ne' (prodPhi_pos (by omega) u).ne',
    Real.log_exp, prodLog_def]; push_cast; ring

end Papers.arxiv_2206_08815
