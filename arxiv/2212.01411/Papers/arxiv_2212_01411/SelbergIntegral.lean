module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Papers.arxiv_2212_01411.SelbergContour
import Papers.arxiv_2212_01411.SelbergIntegralOffDiag
import Papers.arxiv_2212_01411.SelbergIntegralPrep
import Papers.arxiv_2212_01411.SelbergIntegralWeights

/-!
# Selberg's Twisted Second Moment of the Riemann Zeta Function

This module proves Lemma 3 of Roberts (`arXiv:2212.01411`, after
Selberg, Lemma 6): for every `ε > 0`, there exists `C > 0` such that uniformly for `T ≥ 2`,
`1/2 < σ ≤ 1`, and positive integers `1 ≤ h, k ≤ T`,
```
‖∫_T^{2T} (h/k)^{it} ‖ζ(σ + it)‖² dt
  - ∫_T^{2T} (ζ(2σ) ((h,k)²/(hk))^σ + (t/(2π))^{1-2σ} ζ(2-2σ) ((h,k)²/(hk))^{1-σ}) dt‖
  ≤ C * T^{1 - σ + ε} * min h k.
```
Here `1 ≤ h` and `1 ≤ k` is the exact domain on which `(h/k)^{it}` and `((h,k)²/(hk))^σ` are
well-defined (and the sole range used in the mollifier expansion).

## Main declarations

- `RiemannZeta.selbergIntegral`: Lemma 3.

## Source correspondence

- `Selberg_Multivariate_Rate_of_Convergence.tex`, Lemma 3: `RiemannZeta.selbergIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

/-! ### Section 1: Elementary complex, conjugation, and pole helpers -/

private lemma norm_cexp_sq'' (z : ℂ) :
    ‖Complex.exp (z ^ 2)‖ = Real.exp (z.re ^ 2) * Real.exp (-(z.im ^ 2)) := by
  have hre : (z ^ 2).re = z.re ^ 2 + -(z.im ^ 2) := by simp [sq, Complex.mul_re]; ring
  rw [Complex.norm_exp, hre, Real.exp_add]

private lemma integrable_exp_neg_sq'' : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2))) := by
  simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)

private lemma riemannZeta_ofReal_conj (x : ℝ) :
    conj (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
  rw [← riemannZeta_conj, Complex.conj_ofReal]

private lemma cpow_natDiv_I_mul_eq_exp {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    ((a : ℂ) / (b : ℂ)) ^ (I * (t : ℂ)) =
      Complex.exp ((((Real.log (a : ℝ) - Real.log (b : ℝ)) * t : ℝ) : ℂ) * I) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  have hab : 0 < (a : ℝ) / (b : ℝ) := div_pos ha' hb'
  rw [show ((a : ℂ) / (b : ℂ)) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    ← Complex.ofReal_log hab.le, Real.log_div ha'.ne' hb'.ne']
  congr 1; push_cast; ring

private lemma conj_cpow_natDiv_I_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    conj (((a : ℂ) / (b : ℂ)) ^ (I * (t : ℂ))) = ((b : ℂ) / (a : ℂ)) ^ (I * (t : ℂ)) := by
  rw [cpow_natDiv_I_mul_eq_exp ha hb, cpow_natDiv_I_mul_eq_exp hb ha, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma norm_cpow_natDiv_I_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    ‖((a : ℂ) / (b : ℂ)) ^ (I * (t : ℂ))‖ = 1 := by
  rw [cpow_natDiv_I_mul_eq_exp ha hb]
  simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I ((Real.log (a : ℝ) - Real.log (b : ℝ)) * t)

private lemma rpow_div_two_pi_le {β T t : ℝ} (hβ1 : -1 ≤ β) (hβ2 : β ≤ 0)
    (hT : 1 ≤ T) (ht : T ≤ t) : (t / (2 * π)) ^ β ≤ (2 * π) * T ^ β := by
  calc (t / (2 * π)) ^ β ≤ (T / (2 * π)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hβ2
    _ = (2 * π) ^ (-β) * T ^ β := by
        rw [Real.div_rpow (by linarith) (by positivity), Real.rpow_neg (by positivity),
          div_eq_mul_inv, mul_comm]
    _ ≤ (2 * π) ^ (1 : ℝ) * T ^ β := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith))
        (by positivity)
    _ = (2 * π) * T ^ β := by rw [Real.rpow_one]

private lemma abs_one_sub_exp_le (x : ℝ) : |1 - Real.exp x| ≤ |x| * Real.exp |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr (Real.one_le_exp hx)), neg_sub]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos x]
  · push Not at hx
    rw [abs_of_neg hx, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx.le))]
    nlinarith [Real.add_one_le_exp x, Real.one_le_exp (by linarith : 0 ≤ -x)]

private lemma riemannZeta₁_one' : riemannZeta₁ 1 = 1 := by
  refine tendsto_nhds_unique (differentiable_riemannZeta₁.continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (riemannZeta_residue_one.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

private lemma riemannZeta_eq_inv_sub_add_dslope {z : ℂ} (hz : z ≠ 1) :
    riemannZeta z = (z - 1)⁻¹ + dslope riemannZeta₁ 1 z := by
  rw [riemannZeta_eq_inv_sub_mul hz, dslope_of_ne _ hz, slope_def_field, riemannZeta₁_one']
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hne]; ring

private lemma continuous_dslope_riemannZeta₁ : Continuous (dslope riemannZeta₁ 1) := by
  have hd : Differentiable ℂ (dslope riemannZeta₁ 1) := fun z ↦
    (((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      differentiable_riemannZeta₁.differentiableOn) z (Set.mem_univ z)).differentiableAt
      Filter.univ_mem
  exact hd.continuous

/-! ### Section 2: Uniform bound for `2 ≤ T ≤ 200` -/

private lemma exists_selbergIntegral_small_T :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T σ : ℝ) (u v : ℕ), 2 ≤ T → T ≤ 200 → (1 / 2 : ℝ) < σ → σ ≤ 1 →
        1 ≤ u → 1 ≤ v → (u : ℝ) ≤ T → (v : ℝ) ≤ T →
        ‖(∫ t in T..(2 * T),
            ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
              ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) -
          (∫ t in T..(2 * T),
            (riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
              (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
                riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
                ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ)))‖ ≤ C := by
  obtain ⟨Cs, As, hCs, hAs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 1
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (continuous_dslope_riemannZeta₁.comp Complex.continuous_ofReal).continuousOn
  set Mg' : ℝ := max 0 Mg
  have hMg' : ∀ x ∈ Set.Icc (0 : ℝ) 2, ‖dslope riemannZeta₁ 1 (x : ℂ)‖ ≤ Mg' :=
    fun x hx ↦ (hMg x hx).trans (le_max_right 0 Mg)
  set B₁ : ℝ := (Cs * (401 : ℝ) ^ As) ^ 2
  set B₂ : ℝ := 16000000 * Real.log 16000000 + (1 + π) * Mg'
  refine ⟨200 * (B₁ + B₂) + 1, by positivity, fun T σ u v hT2 hT200 hσ1 hσ2 hu hv huT hvT ↦ ?_⟩
  have hP_ge1 : (1 : ℝ) ≤ ((u * v : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hu hv)
  have hP_pos : (0 : ℝ) < ((u * v : ℕ) : ℝ) := by linarith
  have hP_le : ((u * v : ℕ) : ℝ) ≤ 40000 := by push_cast; nlinarith
  have hT_abs : |2 * T - T| = T := by
    rw [show 2 * T - T = T by ring, abs_of_pos (by linarith)]
  have hI1 : ‖∫ t in T..(2 * T),
      ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
        ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)‖ ≤ 200 * B₁ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
        ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ))
      (a := T) (b := 2 * T) (C := B₁) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [norm_mul, norm_cpow_natDiv_I_mul (by omega) (by omega), one_mul, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        have hζ := hζ_strip ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
          (by simp [abs_of_pos (by linarith [ht.1] : 0 < t)]; linarith [ht.1])
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          abs_of_pos (by linarith [ht.1] : 0 < t)] at hζ
        exact pow_le_pow_left₀ (norm_nonneg _) (hζ.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hAs) hCs.le)) 2
    rw [hT_abs] at h1; exact h1.trans (by nlinarith [show 0 ≤ B₁ by positivity])
  have hI2 : ‖∫ t in T..(2 * T),
      (riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
        (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
          riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
          ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ))‖ ≤ 200 * B₂ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
        (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
          ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ))
      (a := T) (b := 2 * T) (C := B₂) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        have ht_lo : 2 ≤ t := by linarith [ht.1]
        have ht_hi : t ≤ 400 := by linarith [ht.2]
        set X : ℝ := t / (2 * π)
        have hX_lo : 1 / π ≤ X := by
          dsimp only [X]; rw [div_le_div_iff₀ Real.pi_pos (by positivity)]; nlinarith [Real.pi_pos]
        have hX_pos : 0 < X := by positivity
        have hX_hi : X ≤ 400 :=
          (div_le_self (by linarith) (by linarith [Real.pi_gt_three])).trans ht_hi
        set P : ℝ := ((u * v : ℕ) : ℝ)
        set h : ℝ := 2 * σ - 1
        have hh_pos : 0 < h := by dsimp only [h]; linarith
        have hh_le1 : h ≤ 1 := by dsimp only [h]; linarith
        have hz1 : riemannZeta ((2 * σ : ℝ) : ℂ) =
            (((h : ℝ) : ℂ))⁻¹ + dslope riemannZeta₁ 1 ((2 * σ : ℝ) : ℂ) := by
          rw [riemannZeta_eq_inv_sub_add_dslope (fun heq ↦ by
            have := congrArg Complex.re heq; simp at this; linarith)]
          congr 2; dsimp only [h]; push_cast; ring
        have hz2 : riemannZeta ((2 - 2 * σ : ℝ) : ℂ) =
            -(((h : ℝ) : ℂ))⁻¹ + dslope riemannZeta₁ 1 ((2 - 2 * σ : ℝ) : ℂ) := by
          rw [riemannZeta_eq_inv_sub_add_dslope (fun heq ↦ by
            have := congrArg Complex.re heq; simp at this; linarith)]
          rw [show ((2 - 2 * σ : ℝ) : ℂ) - 1 = -((h : ℝ) : ℂ) by dsimp only [h]; push_cast; ring,
            inv_neg]
        have hXP : P ^ (-σ) * (X / P) ^ (-h) = X ^ (1 - 2 * σ) * P ^ (-(1 - σ)) := by
          rw [Real.div_rpow hX_pos.le hP_pos.le, div_eq_mul_inv, ← Real.rpow_neg hP_pos.le,
            ← mul_assoc, mul_comm (P ^ (-σ)), mul_assoc, ← Real.rpow_add hP_pos]
          congr 1 <;> congr 1 <;> dsimp only [h] <;> ring
        have hcast_main : (((P ^ (-σ) * ((1 - (X / P) ^ (-h)) / h) : ℝ) : ℂ)) =
            (((h : ℝ) : ℂ))⁻¹ * ((P ^ (-σ) : ℝ) : ℂ) -
              ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * (((h : ℝ) : ℂ))⁻¹ * ((P ^ (-(1 - σ)) : ℝ) : ℂ) := by
          have hr : P ^ (-σ) * ((1 - (X / P) ^ (-h)) / h) =
              h⁻¹ * P ^ (-σ) - X ^ (1 - 2 * σ) * h⁻¹ * P ^ (-(1 - σ)) := by
            rw [div_eq_mul_inv, ← mul_assoc, mul_sub, mul_one, hXP]; ring
          rw [hr]; push_cast; ring
        have hdecomp :
            riemannZeta ((2 * σ : ℝ) : ℂ) * ((P ^ (-σ) : ℝ) : ℂ) +
              ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
                ((P ^ (-(1 - σ)) : ℝ) : ℂ) =
            (((P ^ (-σ) * ((1 - (X / P) ^ (-h)) / h) : ℝ) : ℂ)) +
              dslope riemannZeta₁ 1 ((2 * σ : ℝ) : ℂ) * ((P ^ (-σ) : ℝ) : ℂ) +
              ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * dslope riemannZeta₁ 1 ((2 - 2 * σ : ℝ) : ℂ) *
                ((P ^ (-(1 - σ)) : ℝ) : ℂ) := by
          rw [hz1, hz2, hcast_main]; ring
        change ‖riemannZeta ((2 * σ : ℝ) : ℂ) * ((P ^ (-σ) : ℝ) : ℂ) +
          ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
            ((P ^ (-(1 - σ)) : ℝ) : ℂ)‖ ≤ B₂
        rw [hdecomp]
        have hP_mσ : P ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP_ge1 (by linarith)
        have hP_m1σ : P ^ (-(1 - σ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hP_ge1 (by linarith)
        have hX_pow : X ^ (1 - 2 * σ) ≤ π := by
          calc X ^ (1 - 2 * σ) ≤ (1 / π) ^ (1 - 2 * σ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hX_lo (by linarith)
            _ = π ^ h := by
                rw [one_div, Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le]
                congr 1; dsimp only [h]; ring
            _ ≤ π ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hh_le1
            _ = π := Real.rpow_one π
        have hterm1 : ‖((P ^ (-σ) * ((1 - (X / P) ^ (-h)) / h) : ℝ) : ℂ)‖ ≤
            16000000 * Real.log 16000000 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg hP_pos.le _), abs_div, abs_of_pos hh_pos]
          set a : ℝ := X / P
          have ha_pos : 0 < a := div_pos hX_pos hP_pos
          have ha_lo : (1 : ℝ) / 16000000 ≤ a := by
            have h1 : (1 / π) / 40000 ≤ a := div_le_div₀ (by positivity) hX_lo hP_pos hP_le
            have h2 : (1 : ℝ) / 16000000 ≤ (1 / π) / 40000 := by
              rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
              nlinarith [Real.pi_lt_four]
            exact h2.trans h1
          have ha_hi : a ≤ 16000000 :=
            (div_le_self hX_pos.le hP_ge1).trans (hX_hi.trans (by norm_num))
          have hlog_bd : |Real.log a| ≤ Real.log 16000000 := by
            rw [abs_le]; refine ⟨?_, Real.log_le_log ha_pos ha_hi⟩
            have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / 16000000) ha_lo
            rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
            linarith
          have hexp_bd : Real.exp |-(h * Real.log a)| ≤ 16000000 := by
            calc Real.exp |-(h * Real.log a)| = Real.exp (h * |Real.log a|) := by
                  rw [abs_neg, abs_mul, abs_of_pos hh_pos]
              _ ≤ Real.exp (1 * Real.log 16000000) := Real.exp_le_exp.mpr
                  (mul_le_mul hh_le1 hlog_bd (abs_nonneg _) zero_le_one)
              _ = 16000000 := by rw [one_mul, Real.exp_log (by norm_num)]
          have hquot : |1 - a ^ (-h)| / h ≤ 16000000 * Real.log 16000000 := by
            rw [Real.rpow_def_of_pos ha_pos, show Real.log a * -h = -(h * Real.log a) by ring]
            calc |1 - Real.exp (-(h * Real.log a))| / h
                ≤ (|-(h * Real.log a)| * Real.exp |-(h * Real.log a)|) / h :=
                  div_le_div_of_nonneg_right (abs_one_sub_exp_le _) hh_pos.le
              _ = |Real.log a| * Real.exp |-(h * Real.log a)| := by
                  rw [abs_neg, abs_mul, abs_of_pos hh_pos]; field_simp [hh_pos.ne']
              _ ≤ Real.log 16000000 * 16000000 := mul_le_mul hlog_bd hexp_bd
                  (Real.exp_pos _).le (Real.log_nonneg (by norm_num))
              _ = 16000000 * Real.log 16000000 := mul_comm _ _
          exact (mul_le_mul hP_mσ hquot (by positivity) zero_le_one).trans_eq (one_mul _)
        have hterm2 : ‖dslope riemannZeta₁ 1 ((2 * σ : ℝ) : ℂ) * ((P ^ (-σ) : ℝ) : ℂ)‖ ≤ Mg' := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
          exact (mul_le_mul (hMg' (2 * σ) ⟨by linarith, by linarith⟩) hP_mσ
            (Real.rpow_nonneg hP_pos.le _) (le_max_left 0 Mg)).trans_eq (mul_one _)
        have hterm3 : ‖((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
            dslope riemannZeta₁ 1 ((2 - 2 * σ : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ)‖ ≤
            π * Mg' := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _),
            Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
          exact (mul_le_mul (mul_le_mul hX_pow (hMg' (2 - 2 * σ) ⟨by linarith, by linarith⟩)
            (norm_nonneg _) Real.pi_pos.le) hP_m1σ (Real.rpow_nonneg hP_pos.le _)
            (mul_nonneg Real.pi_pos.le (le_max_left 0 Mg))).trans_eq (mul_one _)
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by dsimp only [B₂]; ring))
    rw [hT_abs] at h1; exact h1.trans (by nlinarith [show 0 ≤ B₂ by positivity])
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### Section 3: Cubic-decay oscillatory IBP and off-diagonal sums -/

private lemma continuousOn_deriv_selbergGaussWeight :
    ContinuousOn (deriv selbergGaussWeight) (Set.Ioi 0) := by
  refine ContinuousOn.congr (fun x hx ↦ ?_) (fun x hx ↦ (hasDerivAt_selbergGaussWeight hx).deriv)
  have hx_pos : 0 < x := hx
  have hcont_int : ContinuousAt
      (fun u : ℝ ↦ ∫ y : ℝ, (u : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2)) x := by
    refine continuousAt_of_dominated
      (bound := fun y ↦ (x / 2) ^ (-2 : ℝ) * Real.exp 4 * Real.exp (-(y ^ 2)))
      ?_ ?_ (integrable_exp_neg_sq''.const_mul _) ?_
    · filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < x / 2)] with u hu
      have hu_pos : 0 < u := by
        have := abs_lt.mp (Real.dist_eq u x ▸ Metric.mem_ball.mp hu); linarith
      exact (Continuous.mul (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))) (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < x / 2)] with u hu
      have hu_ge : x / 2 < u := by
        have := abs_lt.mp (Real.dist_eq u x ▸ Metric.mem_ball.mp hu); linarith
      exact Eventually.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_cexp_sq'']
        simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge.le (by norm_num)) (by positivity)
    · exact Eventually.of_forall fun y ↦ ContinuousAt.mul
        (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx_pos)))) continuousAt_const
  exact ((continuousAt_const.mul (continuous_ofReal.continuousAt.inv₀
    (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).mul hcont_int).continuousWithinAt

private lemma norm_osc_smooth_weight_integral_cube_le {C₀ C₁ : ℝ}
    (hC₀ : ∀ x : ℝ, 0 < x → ‖selbergGaussWeight x‖ ≤ C₀ * (1 + x) ^ (-3 : ℝ))
    (hC₁ : ∀ x : ℝ, 0 < x → ‖(x : ℂ) * deriv selbergGaussWeight x‖ ≤ C₁ * (1 + x) ^ (-3 : ℝ))
    {β M T ω : ℝ} (hβ1 : -1 ≤ β) (hβ2 : β ≤ 0) (hM : 0 < M) (hT : 1 ≤ T) (hω : ω ≠ 0) :
    ‖∫ t in T..(2 * T),
        (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergGaussWeight (M / (t / (2 * π))) *
          Complex.exp (((ω * t : ℝ) : ℂ) * I)‖ ≤
      (3 * (2 * π) * C₀ + (2 * π) * C₁) * T ^ β *
        (1 + M / (2 * T / (2 * π))) ^ (-3 : ℝ) / |ω| := by
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC₀ 1 zero_lt_one)) (by positivity : (0 : ℝ) < (1 + 1) ^ (-3 : ℝ))
  have hC₁_nn : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC₁ 1 zero_lt_one)) (by positivity : (0 : ℝ) < (1 + 1) ^ (-3 : ℝ))
  set u : ℝ → ℂ := fun t ↦
    (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergGaussWeight (M / (t / (2 * π)))
  set u' : ℝ → ℂ := fun t ↦
    ((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ) *
      selbergGaussWeight (M / (t / (2 * π))) +
    (((t / (2 * π)) ^ β : ℝ) : ℂ) *
      (deriv selbergGaussWeight (M / (t / (2 * π))) *
        ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))
  set v : ℝ → ℂ := fun t ↦ Complex.exp (((ω * t : ℝ) : ℂ) * I) / ((ω : ℂ) * I)
  set v' : ℝ → ℂ := fun t ↦ Complex.exp (((ω * t : ℝ) : ℂ) * I)
  have hωI_ne : ((ω : ℂ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hdu : ∀ t : ℝ, 0 < t → HasDerivAt u (u' t) t := fun t ht ↦ by
    have ht2pi : 0 < t / (2 * π) := by positivity
    have harg_pos : 0 < M / (t / (2 * π)) := div_pos hM ht2pi
    have hd1 : HasDerivAt (fun s : ℝ ↦ (((s / (2 * π)) ^ β : ℝ) : ℂ))
        (((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ)) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ (s / (2 * π)) ^ β)
          (β * (t / (2 * π)) ^ (β - 1) * (1 / (2 * π))) t := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id t).mul_const (2 * π)⁻¹).rpow_const (p := β) (Or.inl ht2pi.ne')
      simpa [mul_comm, mul_left_comm, mul_assoc] using hr.ofReal_comp
    have hd_arg : HasDerivAt (fun s : ℝ ↦ M / (s / (2 * π))) (-(M * (2 * π) / t ^ 2)) t := by
      rw [show (fun s : ℝ ↦ M / (s / (2 * π))) = fun s : ℝ ↦ (M * (2 * π)) * s⁻¹ from
        funext fun s ↦ by field_simp]
      simpa [div_eq_mul_inv, mul_assoc] using ((hasDerivAt_inv ht.ne').const_mul (M * (2 * π)))
    have hd2 : HasDerivAt (fun s : ℝ ↦ selbergGaussWeight (M / (s / (2 * π))))
        (deriv selbergGaussWeight (M / (t / (2 * π))) * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ)) t := by
      refine ((hasDerivAt_selbergGaussWeight harg_pos).scomp t hd_arg).congr_deriv ?_
      rw [Complex.real_smul, mul_comm, (hasDerivAt_selbergGaussWeight harg_pos).deriv]
    exact hd1.mul hd2
  have hdv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (((ω * s : ℝ) : ℂ) * I))
        (Complex.exp (((ω * t : ℝ) : ℂ) * I) * (((ω : ℂ) * I))) t := by
      simpa [mul_assoc] using ((((hasDerivAt_id t).const_mul ω).ofReal_comp).mul_const I).cexp
    simpa [v, v', mul_div_cancel_right₀ _ hωI_ne] using hd.div_const ((ω : ℂ) * I)
  have hu_cont : ContinuousOn u (Set.uIcc T (2 * T)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (hdu t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.uIcc T (2 * T)) := fun t _ ↦
    (hdv t).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.uIcc T (2 * T)) := by
    rw [Set.uIcc_of_le (by linarith)]
    have hpos_on : ∀ t ∈ Set.Icc T (2 * T), 0 < t := fun t ht ↦ by linarith [ht.1]
    have harg_on : Set.MapsTo (fun t : ℝ ↦ M / (t / (2 * π))) (Set.Icc T (2 * T)) (Set.Ioi 0) :=
      fun t ht ↦ div_pos hM (div_pos (hpos_on t ht) (by positivity))
    have harg_cont : ContinuousOn (fun t : ℝ ↦ M / (t / (2 * π))) (Set.Icc T (2 * T)) :=
      continuousOn_const.div (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (hpos_on t ht) (by positivity)).ne'
    have hc_p1 : ContinuousOn (fun t : ℝ ↦ ((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ))
        (Set.Icc T (2 * T)) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((continuousOn_id.div_const _).rpow_const fun t ht ↦
          Or.inl (div_pos (hpos_on t ht) (by positivity)).ne'))
    have hc_p2 : ContinuousOn (fun t : ℝ ↦ (((t / (2 * π)) ^ β : ℝ) : ℂ)) (Set.Icc T (2 * T)) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.div_const _).rpow_const
        fun t ht ↦ Or.inl (div_pos (hpos_on t ht) (by positivity)).ne')
    have hc_rat : ContinuousOn (fun t : ℝ ↦ ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))
        (Set.Icc T (2 * T)) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.div
        (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (hpos_on t ht).ne').neg)
    exact (hc_p1.mul (continuousOn_selbergGaussWeight.comp harg_cont harg_on)).add
      (hc_p2.mul ((continuousOn_deriv_selbergGaussWeight.comp harg_cont harg_on).mul hc_rat))
  have hv'_cont : ContinuousOn v' (Set.uIcc T (2 * T)) := by dsimp only [v']; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont
    (fun t ht ↦ hdu t (by rw [min_eq_left (by linarith)] at ht; linarith [ht.1]))
    (fun t _ ↦ hdv t) hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 / |ω| := fun t ↦ by
    dsimp only [v]
    have hexp : ‖Complex.exp (((ω * t : ℝ) : ℂ) * I)‖ = 1 := by
      simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (ω * t)
    rw [norm_div, hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  set D : ℝ := (1 + M / (2 * T / (2 * π))) ^ (-3 : ℝ)
  have hD_mono : ∀ t ∈ Set.Icc T (2 * T),
      (1 + M / (t / (2 * π))) ^ (-3 : ℝ) ≤ D := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact ht.2) (by norm_num)
  have hu_bd : ∀ t ∈ Set.Icc T (2 * T), ‖u t‖ ≤ (2 * π) * C₀ * T ^ β * D := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    dsimp only [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (rpow_div_two_pi_le hβ1 hβ2 hT ht.1)
      ((hC₀ _ (by positivity)).trans (mul_le_mul_of_nonneg_left (hD_mono t ht) hC₀_nn))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hu'_bd : ∀ t ∈ Set.Icc T (2 * T),
      ‖u' t‖ ≤ ((2 * π) * C₀ + (2 * π) * C₁) * T ^ (β - 1) * D := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht2pi : 0 < t / (2 * π) := by positivity
    set x : ℝ := M / (t / (2 * π))
    have hx_pos : 0 < x := div_pos hM ht2pi
    have hpow_m1 : (t / (2 * π)) ^ (β - 1) ≤ (2 * π) ^ (2 : ℝ) * T ^ (β - 1) := by
      rw [Real.rpow_sub ht2pi, Real.rpow_one, div_div_eq_mul_div]
      calc (t / (2 * π)) ^ β * (2 * π) / t
          ≤ ((2 * π) * T ^ β) * (2 * π) / T := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (rpow_div_two_pi_le hβ1 hβ2 hT ht.1) (by positivity))
              (by linarith) ht.1
        _ = (2 * π) ^ (2 : ℝ) * T ^ (β - 1) := by
            rw [Real.rpow_two, Real.rpow_sub (by linarith), Real.rpow_one]; ring
    have hterm1 : ‖((β * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) : ℝ) : ℂ) *
        selbergGaussWeight x‖ ≤ (2 * π) * C₀ * T ^ (β - 1) * D := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)),
        abs_of_pos (Real.rpow_pos_of_pos ht2pi _)]
      calc |β| * (1 / (2 * π)) * (t / (2 * π)) ^ (β - 1) * ‖selbergGaussWeight x‖
          ≤ 1 * (1 / (2 * π)) * ((2 * π) ^ (2 : ℝ) * T ^ (β - 1)) * (C₀ * D) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hβ1, by linarith⟩)
              (by positivity)) hpow_m1 (by positivity) (by positivity))
              ((hC₀ x hx_pos).trans (mul_le_mul_of_nonneg_left (hD_mono t ht) hC₀_nn))
              (norm_nonneg _) (by positivity)
        _ = (2 * π) * C₀ * T ^ (β - 1) * D := by
            rw [Real.rpow_two]; field_simp [Real.pi_pos.ne']
    have hterm2 : ‖(((t / (2 * π)) ^ β : ℝ) : ℂ) *
        (deriv selbergGaussWeight x * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ))‖ ≤
        (2 * π) * C₁ * T ^ (β - 1) * D := by
      have hrew : deriv selbergGaussWeight x * ((-(M * (2 * π) / t ^ 2) : ℝ) : ℂ) =
          ((x : ℂ) * deriv selbergGaussWeight x) * ((-t⁻¹ : ℝ) : ℂ) := by
        dsimp only [x]; push_cast; field_simp [ht_pos.ne', hM.ne', Real.pi_pos.ne']
      rw [hrew, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr ht_pos)]
      calc (t / (2 * π)) ^ β * (‖(x : ℂ) * deriv selbergGaussWeight x‖ * t⁻¹)
          ≤ ((2 * π) * T ^ β) * ((C₁ * D) * T⁻¹) :=
            mul_le_mul (rpow_div_two_pi_le hβ1 hβ2 hT ht.1) (mul_le_mul
              ((hC₁ x hx_pos).trans (mul_le_mul_of_nonneg_left (hD_mono t ht) hC₁_nn))
              (inv_anti₀ (by linarith) ht.1) (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (2 * π) * C₁ * T ^ (β - 1) * D := by
            rw [Real.rpow_sub (by linarith), Real.rpow_one, div_eq_mul_inv]; ring
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hbnd1 : ‖u (2 * T) * v (2 * T)‖ ≤ (2 * π) * C₀ * T ^ β * D / |ω| := by
    rw [norm_mul, hv_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hu_bd (2 * T) ⟨by linarith, le_rfl⟩) hω_pos.le
  have hbnd2 : ‖u T * v T‖ ≤ (2 * π) * C₀ * T ^ β * D / |ω| := by
    rw [norm_mul, hv_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hu_bd T ⟨le_rfl, by linarith⟩) hω_pos.le
  have hint_bd : ‖∫ t in T..(2 * T), u' t * v t‖ ≤
      ((2 * π) * C₀ + (2 * π) * C₁) * T ^ β * D / |ω| := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦ u' t * v t)
      (a := T) (b := 2 * T)
      (C := ((2 * π) * C₀ + (2 * π) * C₁) * T ^ (β - 1) * D / |ω|) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [norm_mul, hv_norm, mul_one_div]
        exact div_le_div_of_nonneg_right (hu'_bd t ⟨ht.1.le, ht.2⟩) hω_pos.le
    rw [show |2 * T - T| = T by rw [show 2 * T - T = T by ring, abs_of_pos (by linarith)]] at h1
    refine h1.trans_eq ?_
    have hTpow : T ^ (β - 1) * T = T ^ β := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one, div_mul_cancel₀ _ (by linarith)]
    calc ((2 * π) * C₀ + (2 * π) * C₁) * T ^ (β - 1) * D / |ω| * T
        = ((2 * π) * C₀ + (2 * π) * C₁) * (T ^ (β - 1) * T) * D / |ω| := by ring
      _ = ((2 * π) * C₀ + (2 * π) * C₁) * T ^ β * D / |ω| := by rw [hTpow]
  change ‖∫ t in T..(2 * T), u t * v' t‖ ≤ _
  rw [hibp]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hbnd1 hbnd2) hint_bd).trans_eq (by ring))

private lemma summable_pair_rpow_neg_three :
    Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else (p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ)) := by
  have h1 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-3 : ℝ)) := by
    refine (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
    · simp [hn, Real.rpow_neg (Nat.cast_nonneg n)]
  refine (h1.mul_of_nonneg h1 (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> positivity)).congr fun p ↦ ?_
  by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> simp [h1, h2]

/-- Diagonal contribution of `((u : ℂ) / (v : ℂ)) ^ (I * t) * (t / (2π)) ^ β * selbergDoubleSum α t`
for coprime positive integers `u, v`. -/
private noncomputable def selbergDiagTerm (u v : ℕ) (α β t : ℝ) : ℂ :=
  (((t / (2 * π)) ^ β : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) *
    ∑' r : ℕ, if r = 0 then (0 : ℂ)
      else ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) *
        selbergGaussWeight (((r : ℝ) ^ 2) / ((t / (2 * π)) / ((u * v : ℕ) : ℝ)))

private lemma norm_integral_twisted_doubleSum_sub_diag_le {C₀ C₁ : ℝ}
    (hC₀ : ∀ x : ℝ, 0 < x → ‖selbergGaussWeight x‖ ≤ C₀ * (1 + x) ^ (-3 : ℝ))
    (hC₁ : ∀ x : ℝ, 0 < x → ‖(x : ℂ) * deriv selbergGaussWeight x‖ ≤ C₁ * (1 + x) ^ (-3 : ℝ))
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u ≤ v) (hcop : Nat.Coprime u v)
    {α β δ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ1 : -1 ≤ β) (hβ2 : β ≤ 0)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 200 ≤ T) (hvT : (v : ℝ) ≤ T) :
    ContinuousOn
        (fun t : ℝ ↦ ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
          (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergDoubleSum α t) (Set.Icc T (2 * T)) ∧
      ContinuousOn (selbergDiagTerm u v α β) (Set.Icc T (2 * T)) ∧
      ‖(∫ t in T..(2 * T),
          ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
            (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergDoubleSum α t) -
        (∫ t in T..(2 * T), selbergDiagTerm u v α β t)‖ ≤
        (2 * (3 * (2 * π) * C₀ + (2 * π) * C₁) * (832 / δ ^ 2)) *
          T ^ (β + 1 - α + 2 * δ) * (u : ℝ) := by
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have huv_pos : (0 : ℝ) < ((u * v : ℕ) : ℝ) := by push_cast; positivity
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC₀ 1 zero_lt_one)) (by positivity : (0 : ℝ) < (1 + 1) ^ (-3 : ℝ))
  set X₂ : ℝ := 2 * T / (2 * π)
  have hX₂_pos : 0 < X₂ := by dsimp only [X₂]; positivity
  let F : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else (((t / (2 * π)) ^ β : ℝ) : ℂ) * ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) *
      (((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) * (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I))) *
      selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)))
  let Fd : ℕ × ℕ → ℝ → ℂ := fun p t ↦ if u * p.2 = v * p.1 then F p t else 0
  let Fo : ℕ × ℕ → ℝ → ℂ := fun p t ↦ if u * p.2 = v * p.1 then 0 else F p t
  let Mmaj : ℕ × ℕ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else ((2 * π) * T ^ β * C₀ * X₂ ^ (3 : ℝ)) *
      ((p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ))
  have hMmaj_sum : Summable Mmaj :=
    (summable_pair_rpow_neg_three.mul_left ((2 * π) * T ^ β * C₀ * X₂ ^ (3 : ℝ))).congr
      fun p ↦ by dsimp only [Mmaj]; split_ifs <;> ring
  have hF_cont : ∀ p : ℕ × ℕ, ContinuousOn (F p) (Set.Icc T (2 * T)) := fun p ↦ by
    dsimp only [F]; split_ifs with hp
    · exact continuousOn_const
    · push Not at hp
      have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.1)
      have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.2)
      have hmn_pos : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; positivity
      have hpos : ∀ t ∈ Set.Icc T (2 * T), 0 < t / (2 * π) :=
        fun t ht ↦ div_pos (by linarith [ht.1]) (by positivity)
      have hc1 : ContinuousOn (fun t : ℝ ↦ (((t / (2 * π)) ^ β : ℝ) : ℂ)) (Set.Icc T (2 * T)) :=
        Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.div_const _).rpow_const
          fun t ht ↦ Or.inl (hpos t ht).ne')
      have hc2 : ContinuousOn
          (fun t : ℝ ↦ ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
            (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I))) (Set.Icc T (2 * T)) :=
        ((Continuous.const_cpow (by fun_prop) (Or.inl (div_ne_zero (Nat.cast_ne_zero.mpr hu0)
          (Nat.cast_ne_zero.mpr hv0)))).mul (Continuous.const_cpow (by fun_prop)
          (Or.inl (div_ne_zero (Nat.cast_ne_zero.mpr hp.2)
            (Nat.cast_ne_zero.mpr hp.1))))).continuousOn
      have hcW : ContinuousOn
          (fun t : ℝ ↦ selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π))))
          (Set.Icc T (2 * T)) :=
        continuousOn_selbergGaussWeight.comp
          (continuousOn_const.div (continuousOn_id.div_const _) fun t ht ↦ (hpos t ht).ne')
          fun t ht ↦ div_pos hmn_pos (hpos t ht)
      exact ((hc1.mul continuousOn_const).mul hc2).mul hcW
  have hFd_cont : ∀ p, ContinuousOn (Fd p) (Set.Icc T (2 * T)) := fun p ↦ by
    dsimp only [Fd]; split_ifs
    · exact hF_cont p
    · exact continuousOn_const
  have hFo_cont : ∀ p, ContinuousOn (Fo p) (Set.Icc T (2 * T)) := fun p ↦ by
    dsimp only [Fo]; split_ifs
    · exact continuousOn_const
    · exact hF_cont p
  have hF_bd : ∀ p : ℕ × ℕ, ∀ t ∈ Set.Icc T (2 * T), ‖F p t‖ ≤ Mmaj p := fun p t ht ↦ by
    dsimp only [F, Mmaj]; split_ifs with hp
    · simp
    · push Not at hp
      have ht_pos : 0 < t := by linarith [ht.1]
      have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.1)
      have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.2)
      have hmn_pos : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; positivity
      have hmn_le1 : ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.1 hp.2)) (by linarith)
      have hosc : ‖((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
          (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I))‖ = 1 := by
        rw [norm_mul, mul_comm (t : ℂ) I, norm_cpow_natDiv_I_mul hu0 hv0,
          norm_cpow_natDiv_I_mul hp.2 hp.1, mul_one]
      have hW : ‖selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)))‖ ≤
          C₀ * X₂ ^ (3 : ℝ) * ((p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ)) := by
        have hx_ge : ((p.1 * p.2 : ℕ) : ℝ) / X₂ ≤ 1 + ((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)) := by
          have : ((p.1 * p.2 : ℕ) : ℝ) / X₂ ≤ ((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)) := by
            dsimp only [X₂]; gcongr; exact ht.2
          linarith
        calc ‖selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)))‖
            ≤ C₀ * (1 + ((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π))) ^ (-3 : ℝ) := hC₀ _ (by positivity)
          _ ≤ C₀ * (((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge (by norm_num)) hC₀_nn
          _ = C₀ * X₂ ^ (3 : ℝ) * ((p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ)) := by
              rw [Real.div_rpow hmn_pos.le hX₂_pos.le, Real.rpow_neg hX₂_pos.le, div_inv_eq_mul,
                Nat.cast_mul, Real.mul_rpow hm_pos.le hn_pos.le]; ring
      rw [norm_mul, norm_mul, norm_mul, hosc, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul (rpow_div_two_pi_le hβ1 hβ2 (by linarith) ht.1) hmn_le1
        (by positivity) (by positivity)) hW (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hFd_bd : ∀ p, ∀ t ∈ Set.Icc T (2 * T), ‖Fd p t‖ ≤ Mmaj p := fun p t ht ↦ by
    dsimp only [Fd]; split_ifs
    · exact hF_bd p t ht
    · rw [norm_zero]; dsimp only [Mmaj]; split_ifs <;> positivity
  have hFo_bd : ∀ p, ∀ t ∈ Set.Icc T (2 * T), ‖Fo p t‖ ≤ Mmaj p := fun p t ht ↦ by
    dsimp only [Fo]; split_ifs
    · rw [norm_zero]; dsimp only [Mmaj]; split_ifs <;> positivity
    · exact hF_bd p t ht
  have hF_eq : ∀ t : ℝ, ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
      (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergDoubleSum α t = ∑' p : ℕ × ℕ, F p t := fun t ↦ by
    rw [selbergDoubleSum_def, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by dsimp only [F]; split_ifs <;> ring
  have hosc_eq : ∀ {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (t : ℝ),
      ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) * (((n : ℂ) / (m : ℂ)) ^ ((t : ℂ) * I)) =
        Complex.exp ((((Real.log ((u * n : ℕ) : ℝ) - Real.log ((v * m : ℕ) : ℝ)) * t : ℝ) : ℂ) *
          I) := fun {m n} hm hn t ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [mul_comm (t : ℂ) I, cpow_natDiv_I_mul_eq_exp hu0 hv0,
      cpow_natDiv_I_mul_eq_exp hn hm, ← Complex.exp_add, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul hu_pos.ne' hn_pos.ne', Real.log_mul hv_pos.ne' hm_pos.ne']
    congr 1; push_cast; ring
  have hFd_eq_diag : ∀ t ∈ Set.Icc T (2 * T),
      (∑' p : ℕ × ℕ, Fd p t) = selbergDiagTerm u v α β t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    set φ : ℕ → ℕ × ℕ := fun r ↦ (u * r, v * r)
    have hφ_inj : Function.Injective φ := fun _ _ h ↦ mul_left_cancel₀ hu0 (congrArg Prod.fst h)
    have hsupp : Function.support (fun p ↦ Fd p t) ⊆ Set.range φ := fun p hp ↦ by
      rw [Function.mem_support] at hp
      have hcond : u * p.2 = v * p.1 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
        by_contra hc; apply hp; dsimp only [Fd, F]
        by_cases h1 : u * p.2 = v * p.1
        · by_cases h2 : p.1 = 0 ∨ p.2 = 0
          · simp [h1, h2]
          · exact absurd ⟨h1, (not_or.mp h2).1, (not_or.mp h2).2⟩ hc
        · simp [h1]
      rcases hcop.dvd_of_dvd_mul_left ⟨p.2, hcond.1.symm⟩ with ⟨r, hr⟩
      refine ⟨r, Prod.ext hr.symm (mul_left_cancel₀ hu0 ?_)⟩
      calc u * (v * r) = v * (u * r) := by ring
        _ = v * p.1 := by rw [← hr]
        _ = u * p.2 := hcond.1.symm
    rw [← hφ_inj.tsum_eq hsupp, selbergDiagTerm, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    dsimp only [φ, Fd, F]
    have hdiag : u * (v * r) = v * (u * r) := by ring
    simp only [hdiag, ↓reduceIte]
    by_cases hr : r = 0
    · subst hr; simp
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hne1 : u * r ≠ 0 := mul_ne_zero hu0 hr
      have hne2 : v * r ≠ 0 := mul_ne_zero hv0 hr
      simp only [hne1, hne2, hr, or_self, ↓reduceIte]
      have hosc1 : ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
          ((((v * r : ℕ) : ℂ) / ((u * r : ℕ) : ℂ)) ^ ((t : ℂ) * I)) = 1 := by
        rw [hosc_eq hne1 hne2, hdiag, sub_self, zero_mul, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero]
      have harg : (((u * r) * (v * r) : ℕ) : ℝ) / (t / (2 * π)) =
          (r : ℝ) ^ 2 / ((t / (2 * π)) / ((u * v : ℕ) : ℝ)) := by
        push_cast; field_simp [ht_pos.ne', hu_pos.ne', hv_pos.ne', Real.pi_pos.ne']
      have hpow : (((u * r) * (v * r) : ℕ) : ℝ) ^ (-α) =
          ((u * v : ℕ) : ℝ) ^ (-α) * (r : ℝ) ^ (-2 * α) := by
        rw [show (((u * r) * (v * r) : ℕ) : ℝ) = ((u * v : ℕ) : ℝ) * (r : ℝ) ^ 2 by
              push_cast; ring,
          Real.mul_rpow huv_pos.le (sq_nonneg _), ← Real.rpow_natCast (r : ℝ) 2,
          ← Real.rpow_mul hr_pos.le]
        congr 2; push_cast; ring
      rw [hosc1, mul_one, harg, hpow]; push_cast; ring
  have hcont_lhs : ContinuousOn
      (fun t : ℝ ↦ ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
        (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergDoubleSum α t) (Set.Icc T (2 * T)) :=
    (continuousOn_tsum hF_cont hMmaj_sum hF_bd).congr fun t _ ↦ hF_eq t
  have hcont_diag : ContinuousOn (selbergDiagTerm u v α β) (Set.Icc T (2 * T)) :=
    (continuousOn_tsum hFd_cont hMmaj_sum hFd_bd).congr fun t ht ↦ (hFd_eq_diag t ht).symm
  refine ⟨hcont_lhs, hcont_diag, ?_⟩
  have hsplit_pt : ∀ t ∈ Set.Icc T (2 * T),
      ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) * (((t / (2 * π)) ^ β : ℝ) : ℂ) *
          selbergDoubleSum α t - selbergDiagTerm u v α β t = ∑' p : ℕ × ℕ, Fo p t := fun t ht ↦ by
    rw [hF_eq t, ← hFd_eq_diag t ht]
    have hsum_d : Summable (fun p ↦ Fd p t) :=
      Summable.of_norm_bounded hMmaj_sum fun p ↦ hFd_bd p t ht
    have hsum_o : Summable (fun p ↦ Fo p t) :=
      Summable.of_norm_bounded hMmaj_sum fun p ↦ hFo_bd p t ht
    have hadd : (fun p ↦ F p t) = fun p ↦ Fd p t + Fo p t := funext fun p ↦ by
      dsimp only [Fd, Fo]; split_ifs <;> simp
    rw [hadd, hsum_d.tsum_add hsum_o]; ring
  have hint_eq : (∫ t in T..(2 * T),
        ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
          (((t / (2 * π)) ^ β : ℝ) : ℂ) * selbergDoubleSum α t) -
      (∫ t in T..(2 * T), selbergDiagTerm u v α β t) =
      ∑' p : ℕ × ℕ, ∫ t in T..(2 * T), Fo p t := by
    rw [← intervalIntegral.integral_sub (hcont_lhs.intervalIntegrable_of_Icc (by linarith))
        (hcont_diag.intervalIntegrable_of_Icc (by linarith))]
    have hcongr : ∫ t in T..(2 * T),
          (((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) * (((t / (2 * π)) ^ β : ℝ) : ℂ) *
            selbergDoubleSum α t - selbergDiagTerm u v α β t) =
        ∫ t in T..(2 * T), ∑' p : ℕ × ℕ, Fo p t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; exact hsplit_pt t ht
    rw [hcongr]
    exact intervalIntegral_tsum_complex (by linarith) hFo_cont hFo_bd hMmaj_sum
  rw [hint_eq]
  set K_osc : ℝ := 3 * (2 * π) * C₀ + (2 * π) * C₁
  have hK_nn : 0 ≤ K_osc := by
    have hC₁_nn : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hC₁ 1 zero_lt_one)) (by positivity : (0 : ℝ) < (1 + 1) ^ (-3 : ℝ))
    dsimp only [K_osc]; positivity
  have hterm_bd : ∀ p : ℕ × ℕ, ‖∫ t in T..(2 * T), Fo p t‖ ≤
      (2 * K_osc * T ^ β * ((u * v : ℕ) : ℝ) ^ α) *
        (if p.1 = 0 ∨ p.2 = 0 ∨ u * p.2 = v * p.1 then (0 : ℝ)
         else ((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α) *
           (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
           max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
           |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)|) := fun p ↦ by
    by_cases hc : p.1 = 0 ∨ p.2 = 0 ∨ u * p.2 = v * p.1
    · simp only [hc, ↓reduceIte, mul_zero]
      have h0 : ∀ t, Fo p t = 0 := fun t ↦ by
        dsimp only [Fo, F]
        rcases hc with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
      simp [h0]
    · simp only [hc, ↓reduceIte]
      push Not at hc; rcases hc with ⟨hm0, hn0, hne⟩
      have hm1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hm0
      have hn1 : 1 ≤ p.2 := Nat.pos_of_ne_zero hn0
      have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hm1
      have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hn1
      have hmn_pos : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; positivity
      set ω : ℝ := Real.log ((u * p.2 : ℕ) : ℝ) - Real.log ((v * p.1 : ℕ) : ℝ)
      have hω_ge := abs_log_sub_log_ge_of_ne (Nat.mul_pos hu hn1) (Nat.mul_pos hv hm1) hne
      have hden_pos : 0 < |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
      have hmax_pos : 0 < max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) :=
        lt_of_lt_of_le (by push_cast; positivity) (le_max_left _ _)
      have hω_ne : ω ≠ 0 := fun h0 ↦ by
        have hpos : 0 < |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)| /
            (2 * max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ)) := by positivity
        linarith [show |ω| = 0 by rw [h0, abs_zero]]
      have hFo_eq : ∀ t : ℝ, Fo p t =
          ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) *
            ((((t / (2 * π)) ^ β : ℝ) : ℂ) *
              selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π))) *
              Complex.exp (((ω * t : ℝ) : ℂ) * I)) := fun t ↦ by
        dsimp only [Fo, F]; simp only [hne, hm0, hn0, or_self, ↓reduceIte, hosc_eq hm0 hn0]; ring
      simp_rw [hFo_eq, intervalIntegral.integral_const_mul]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hibp := norm_osc_smooth_weight_integral_cube_le hC₀ hC₁ hβ1 hβ2 hmn_pos
        (by linarith : 1 ≤ T) hω_ne
      have hinv_ω : 1 / |ω| ≤ 2 * max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
          |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)| := by
        rw [div_le_div_iff₀ (abs_pos.mpr hω_ne) hden_pos, one_mul]
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) <
          2 * max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ))).mp hω_ge]
      have hpow_uv : ((u * v : ℕ) : ℝ) ^ α *
          (((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α)) =
          ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) := by
        push_cast
        rw [Real.mul_rpow hu_pos.le hv_pos.le, Real.mul_rpow hv_pos.le hm_pos.le,
          Real.mul_rpow hu_pos.le hn_pos.le, Real.mul_rpow hm_pos.le hn_pos.le,
          Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le]
        field_simp [(Real.rpow_pos_of_pos hu_pos α).ne', (Real.rpow_pos_of_pos hv_pos α).ne']
      calc ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) * ‖∫ t in T..(2 * T), _‖
          ≤ ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) *
              (K_osc * T ^ β * (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) / |ω|) :=
            mul_le_mul_of_nonneg_left hibp (by positivity)
        _ = ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) * K_osc * T ^ β *
              (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) * (1 / |ω|) := by ring
        _ ≤ ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) * K_osc * T ^ β *
              (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
              (2 * max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
                |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)|) :=
            mul_le_mul_of_nonneg_left hinv_ω (by positivity)
        _ = (2 * K_osc * T ^ β * ((u * v : ℕ) : ℝ) ^ α) *
              (((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α) *
                (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
                max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
                |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)|) := by
            rw [← hpow_uv]; ring
  set B_tot : ℝ := (2 * K_osc * (832 / δ ^ 2)) * T ^ (β + 1 - α + 2 * δ) * (u : ℝ)
  have hfin_bd : ∀ P : Finset (ℕ × ℕ), ∑ p ∈ P, ‖∫ t in T..(2 * T), Fo p t‖ ≤ B_tot := fun P ↦ by
    calc ∑ p ∈ P, ‖∫ t in T..(2 * T), Fo p t‖
        ≤ (2 * K_osc * T ^ β * ((u * v : ℕ) : ℝ) ^ α) *
            ∑ p ∈ P, (if p.1 = 0 ∨ p.2 = 0 ∨ u * p.2 = v * p.1 then (0 : ℝ)
             else ((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α) *
               (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
               max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
               |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)|) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ hterm_bd p
      _ ≤ (2 * K_osc * T ^ β * ((u * v : ℕ) : ℝ) ^ α) *
            ((832 / δ ^ 2) * ((u * v : ℕ) : ℝ) ^ (-α) * T ^ (1 - α + 2 * δ) * (u : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_offdiag_two_var_le hu hv huv hα0 hα1 hδ0 hδ4 hT hvT P) (by positivity)
      _ = B_tot := by
          have h1 : ((u * v : ℕ) : ℝ) ^ α * ((u * v : ℕ) : ℝ) ^ (-α) = 1 := by
            rw [← Real.rpow_add huv_pos, add_neg_cancel, Real.rpow_zero]
          have h2 : T ^ β * T ^ (1 - α + 2 * δ) = T ^ (β + 1 - α + 2 * δ) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
          dsimp only [B_tot]
          calc _ = (2 * K_osc * (832 / δ ^ 2)) *
                (((u * v : ℕ) : ℝ) ^ α * ((u * v : ℕ) : ℝ) ^ (-α)) *
                (T ^ β * T ^ (1 - α + 2 * δ)) * (u : ℝ) := by ring
            _ = _ := by rw [h1, h2, mul_one]
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖∫ t in T..(2 * T), Fo p t‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bd
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (le_of_tendsto hsum_norm.hasSum (Eventually.of_forall hfin_bd))

/-! ### Section 4: Diagonal contour shift and pole cancellation -/

private lemma diag_contour_shift_bound {Cs As Mg : ℝ} (hCs : 0 < Cs) (hAs : 0 ≤ As)
    (hζ_strip : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 6 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cs * (1 + |s.im|) ^ As)
    (hMg : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 1 / 2 → |z.im| ≤ 2 →
      ‖dslope riemannZeta₁ 1 z‖ ≤ Mg)
    {α a A : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα_ne : α ≠ 1 / 2)
    (ha_lo : -1 ≤ a) (ha_neg : a < 0) (ha_lt : a < 1 / 2 - α)
    (hstrip_lo : -(1 / 2 : ℝ) ≤ 2 * α + 2 * a) (hstrip_hi : 2 * α + 2 * a ≤ 1 / 2)
    (hA : 0 < A) :
    let p : ℂ := ((1 / 2 - α : ℝ) : ℂ)
    let IAs : ℝ := ∫ y : ℝ, (1 + |y|) ^ As * Real.exp (-(y ^ 2))
    ‖(∑' r : ℕ, if r = 0 then (0 : ℂ)
        else ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) * selbergGaussWeight (((r : ℝ) ^ 2) / A)) -
      (riemannZeta ((2 * α : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (A : ℂ) ^ p * Complex.exp (p ^ 2) / p)‖ ≤
      (1 / (2 * π) * max (Cs * (2 : ℝ) ^ As) (2 + Mg) * Real.exp 1 * IAs) * (A ^ a / |a|) := by
  intro p IAs
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hp_ne : p ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hα_ne.symm)
  have hne1_of_ne_p : ∀ w : ℂ, w ≠ p → ((2 * α : ℝ) : ℂ) + 2 * w ≠ 1 := fun w hwp h ↦ hwp (by
    have h2 : (2 : ℂ) * (w - p) = 0 := by
      calc (2 : ℂ) * (w - p) = (((2 * α : ℝ) : ℂ) + 2 * w) - 1 := by
            dsimp only [p]; push_cast; ring
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero))
  set F : ℂ → ℂ := fun w ↦
    riemannZeta (((2 * α : ℝ) : ℂ) + 2 * w) * (A : ℂ) ^ w * Complex.exp (w ^ 2) / w
  set res : ℂ → ℂ := fun w ↦
    if w = 0 then riemannZeta ((2 * α : ℝ) : ℂ)
    else (1 / 2 : ℂ) * (A : ℂ) ^ p * Complex.exp (p ^ 2) / p
  set U : Set ℂ := {w : ℂ | a - 1 / 4 < w.re ∧ w.re < 2 + 1 / 4}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hH0 : DifferentiableOn ℂ
      (fun w ↦ riemannZeta (((2 * α : ℝ) : ℂ) + 2 * w) * (A : ℂ) ^ w * Complex.exp (w ^ 2))
      {w : ℂ | w ≠ p} := fun w hw ↦
    (((differentiableAt_riemannZeta (hne1_of_ne_p w hw)).comp w
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))).mul
      ((differentiableAt_id (x := w)).const_cpow (Or.inl hA_ne)) |>.mul
      (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2)))
      |>.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (U \ (({0, p} : Finset ℂ) : Set ℂ)) := fun w hw ↦
    have hw0 : w ≠ 0 := fun h ↦ hw.2 (by simp [h])
    have hwp : w ≠ p := fun h ↦ hw.2 (by simp [h])
    (((hH0 w hwp).differentiableAt (isOpen_ne.mem_nhds hwp)).div
      differentiableAt_id hw0).differentiableWithinAt
  have hloc : ∀ q ∈ ({0, p} : Finset ℂ), q ∈ U → ∃ g : ℂ → ℂ, DifferentiableAt ℂ g q ∧
      ∀ᶠ w in 𝓝[≠] q, F w = res q * (w - q)⁻¹ + g w := fun q hq _ ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqp
    · obtain ⟨g, hgd, hgeq⟩ := div_id_simple_pole isOpen_ne hp_ne.symm hH0
      refine ⟨g, hgd, hgeq.mono fun w hw ↦ ?_⟩
      simpa only [F, res, ↓reduceIte, mul_zero, add_zero, Complex.cpow_zero,
        zero_pow two_ne_zero, Complex.exp_zero, mul_one] using hw
    · obtain rfl : q = p := Finset.mem_singleton.mp hqp
      set Hp : ℂ → ℂ := fun w ↦ (A : ℂ) ^ w * Complex.exp (w ^ 2) / w
      have hHp : DifferentiableOn ℂ Hp {w : ℂ | w ≠ 0} := fun w hw ↦
        ((((differentiableAt_id (x := w)).const_cpow (Or.inl hA_ne)).mul
          (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2))).div
          differentiableAt_id hw).differentiableWithinAt
      have hlin : ((2 * α : ℝ) : ℂ) + 2 * p = 1 := by dsimp only [p]; push_cast; ring
      obtain ⟨g, hgd, hgeq⟩ := riemannZeta_simple_pole_mul two_ne_zero hlin isOpen_ne hp_ne hHp
      refine ⟨g, hgd, hgeq.mono fun w hw ↦ ?_⟩
      rw [show F w = riemannZeta (((2 * α : ℝ) : ℂ) + 2 * w) * Hp w by dsimp only [F, Hp]; ring,
        hw]
      simp only [res, hp_ne, ↓reduceIte, Hp, one_div]; ring
  obtain ⟨R, hRd, hReq⟩ := exists_holo_sub_simple_poles hU hF_diff hloc
  have hP_re : ∀ q ∈ ({0, p} : Finset ℂ), a < q.re ∧ q.re < 2 := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqp
    · simp [ha_neg]
    · obtain rfl : q = p := Finset.mem_singleton.mp hqp
      simp only [p, Complex.ofReal_re]; exact ⟨ha_lt, by linarith⟩
  have hbd : ∀ x y : ℝ, a ≤ x → x ≤ 2 → 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Cs * (2 : ℝ) ^ As * max (A ^ a) (A ^ (2 : ℝ)) * Real.exp 4) *
          (1 + |y|) ^ As * Real.exp (-(y ^ 2)) := fun x y hx1 hx2 hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    set s : ℂ := ((2 * α : ℝ) : ℂ) + 2 * w
    have hs_re : s.re = 2 * α + 2 * x := by simp [s, w]
    have hs_im : s.im = 2 * y := by simp [s, w]
    have hζ_le : ‖riemannZeta s‖ ≤ Cs * (2 : ℝ) ^ As * (1 + |y|) ^ As := by
      have h1 := hζ_strip s (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
        (by rw [hs_im, abs_mul, abs_of_pos zero_lt_two]; linarith)
      rw [hs_im, abs_mul, abs_of_pos zero_lt_two] at h1
      calc ‖riemannZeta s‖ ≤ Cs * (1 + 2 * |y|) ^ As := h1
        _ ≤ Cs * (2 * (1 + |y|)) ^ As := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) hAs) hCs.le
        _ = Cs * (2 : ℝ) ^ As * (1 + |y|) ^ As := by
            rw [Real.mul_rpow zero_le_two (by positivity)]; ring
    have hAw : ‖(A : ℂ) ^ w‖ ≤ max (A ^ a) (A ^ (2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA, show w.re = x by simp [w]]
      by_cases hA1 : 1 ≤ A
      · exact (Real.rpow_le_rpow_of_exponent_le hA1 hx2).trans (le_max_right _ _)
      · push Not at hA1
        exact (Real.rpow_le_rpow_of_exponent_ge hA hA1.le hx1).trans (le_max_left _ _)
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 4 * Real.exp (-(y ^ 2)) := by
      rw [norm_cexp_sq'']; simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -2 ≤ x) hx2]))
        (Real.exp_pos _).le
    have hden : 1 ≤ ‖w‖ := by have := Complex.abs_im_le_norm w; simp [w] at this; linarith
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul]
    exact (div_le_self (by positivity) hden).trans ((by gcongr :
      _ ≤ (Cs * (2 : ℝ) ^ As * (1 + |y|) ^ As) * max (A ^ a) (A ^ (2 : ℝ)) *
        (Real.exp 4 * Real.exp (-(y ^ 2)))).trans_eq (by ring))
  obtain ⟨_, hint_a, hshift⟩ := vertical_shift_simple_poles (F := F) (P := {0, p}) (res := res)
    (a := a) (b := 2) (η := 1 / 4)
    (C := Cs * (2 : ℝ) ^ As * max (A ^ a) (A ^ (2 : ℝ)) * Real.exp 4) (B := As) (Y₀ := 1)
    (by linarith) (by norm_num) (by positivity) hAs le_rfl hP_re
    ⟨R, hRd, fun w h1 h2 h3 ↦ hReq w ⟨h1, h2⟩ h3⟩ hbd
  rw [Finset.sum_pair hp_ne.symm] at hshift
  simp only [res, ↓reduceIte, hp_ne] at hshift
  have hdiff : (∑' r : ℕ, if r = 0 then (0 : ℂ)
        else ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) * selbergGaussWeight (((r : ℝ) ^ 2) / A)) -
      (riemannZeta ((2 * α : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (A : ℂ) ^ p * Complex.exp (p ^ 2) / p) =
      (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) := by
    rw [tsum_diag_selbergGaussWeight_eq_contour hα0 hA]
    have hcast2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [hcast2] at hshift; dsimp only [F] at hshift ⊢; linear_combination hshift
  rw [hdiff, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  set Mζ : ℝ := max (Cs * (2 : ℝ) ^ As) (2 + Mg)
  have hpt : ∀ y : ℝ, ‖F ((a : ℂ) + (y : ℂ) * I)‖ ≤
      (Mζ * Real.exp 1 * (A ^ a / |a|)) * ((1 + |y|) ^ As * Real.exp (-(y ^ 2))) := fun y ↦ by
    set w : ℂ := (a : ℂ) + (y : ℂ) * I
    set s : ℂ := ((2 * α : ℝ) : ℂ) + 2 * w
    have hs_re : s.re = 2 * α + 2 * a := by simp [s, w]
    have hs_im : s.im = 2 * y := by simp [s, w]
    have hζ_y : ‖riemannZeta s‖ ≤ Mζ * (1 + |y|) ^ As := by
      by_cases hy : 1 ≤ |y|
      · have h1 := hζ_strip s (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
          (by rw [hs_im, abs_mul, abs_of_pos zero_lt_two]; linarith)
        rw [hs_im, abs_mul, abs_of_pos zero_lt_two] at h1
        calc ‖riemannZeta s‖ ≤ Cs * (2 * (1 + |y|)) ^ As := h1.trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hAs)
                hCs.le)
          _ = (Cs * (2 : ℝ) ^ As) * (1 + |y|) ^ As := by
              rw [Real.mul_rpow zero_le_two (by positivity)]; ring
          _ ≤ Mζ * (1 + |y|) ^ As := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at hy
        have hs_ne1 : s ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp [hs_re] at this; linarith
        have hs_dist : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
          have h1 := Complex.abs_re_le_norm (s - 1)
          have hre : (s - 1).re = 2 * α + 2 * a - 1 := by simp [hs_re]
          rw [hre, abs_of_neg (by linarith)] at h1; linarith
        have hinv : ‖(s - 1)⁻¹‖ ≤ 2 := by
          rw [norm_inv]; exact (inv_anti₀ (by norm_num) hs_dist).trans_eq (by norm_num)
        have hds : ‖dslope riemannZeta₁ 1 s‖ ≤ Mg :=
          hMg s (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
            (by rw [hs_im, abs_mul, abs_of_pos zero_lt_two]; linarith)
        rw [riemannZeta_eq_inv_sub_add_dslope hs_ne1]
        calc ‖(s - 1)⁻¹ + dslope riemannZeta₁ 1 s‖ ≤ Mζ * 1 := by
              rw [mul_one]; exact ((norm_add_le _ _).trans (add_le_add hinv hds)).trans
                (le_max_right _ _)
          _ ≤ Mζ * (1 + |y|) ^ As := mul_le_mul_of_nonneg_left
              (Real.one_le_rpow (by linarith [abs_nonneg y]) hAs) (by positivity)
    have hAw : ‖(A : ℂ) ^ w‖ = A ^ a := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]; simp [w]
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      rw [norm_cexp_sq'']; simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' ha_lo (by linarith : a ≤ 1)]))
        (Real.exp_pos _).le
    have hden : |a| ≤ ‖w‖ := by have := Complex.abs_re_le_norm w; simpa [w] using this
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, hAw]
    exact (div_le_div₀ (by positivity) (by gcongr :
      ‖riemannZeta s‖ * A ^ a * ‖Complex.exp (w ^ 2)‖ ≤
        (Mζ * (1 + |y|) ^ As) * A ^ a * (Real.exp 1 * Real.exp (-(y ^ 2))))
      (abs_pos.mpr ha_neg.ne) hden).trans_eq (by ring)
  have hI_le : ‖∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)‖ ≤ (Mζ * Real.exp 1 * (A ^ a / |a|)) * IAs :=
    (norm_integral_le_integral_norm _).trans ((integral_mono hint_a.norm
      ((integrable_rpow_mul_exp_neg_sq As).const_mul _) hpt).trans_eq (integral_const_mul _ _))
  exact (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq (by ring)

private lemma exists_diag_sum_sub_main_le {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T σ t : ℝ) (u v : ℕ), 200 ≤ T → (1 / 2 : ℝ) < σ → σ ≤ 1 →
        1 ≤ u → 1 ≤ v → (u : ℝ) ≤ T → (v : ℝ) ≤ T → T ≤ t → t ≤ 2 * T →
        ‖selbergDiagTerm u v σ 0 t + selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t -
          (riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
            (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
              riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
              ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ))‖ ≤
          C * T ^ (-σ + δ) := by
  obtain ⟨Cs, As, hCs, hAs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 6
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ℂ Set.Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      continuous_dslope_riemannZeta₁.continuousOn
  set Mg' : ℝ := max 0 Mg
  have hMg' : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 1 / 2 → |z.im| ≤ 2 →
      ‖dslope riemannZeta₁ 1 z‖ ≤ Mg' := fun z h1 h2 h3 ↦
    (hMg z (Complex.mem_reProdIm.mpr ⟨⟨h1, h2⟩, abs_le.mp h3⟩)).trans (le_max_right 0 Mg)
  set IAs : ℝ := ∫ y : ℝ, (1 + |y|) ^ As * Real.exp (-(y ^ 2))
  have hIAs_nn : 0 ≤ IAs := integral_nonneg fun _ ↦ by positivity
  set C₀ : ℝ := 1 / (2 * π) * max (Cs * (2 : ℝ) ^ As) (2 + Mg') * Real.exp 1 * IAs
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ * (4 * (2 * π) + (2 * π) ^ 2 / δ) + 1, by positivity,
    fun T σ t u v hT hσ1 hσ2 hu hv huT hvT ht1 ht2 ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hX_pos : 0 < t / (2 * π) := by positivity
  set X : ℝ := t / (2 * π)
  set P : ℝ := ((u * v : ℕ) : ℝ)
  have hP_ge1 : 1 ≤ P := Nat.one_le_cast.mpr (Nat.mul_pos hu hv)
  have hP_pos : 0 < P := by linarith
  have hP_le : P ≤ T ^ 2 := by dsimp only [P]; push_cast; nlinarith
  set A : ℝ := X / P
  have hA_pos : 0 < A := div_pos hX_pos hP_pos
  have hbd1 := diag_contour_shift_bound hCs hAs hζ_strip hMg'
    (α := σ) (a := -σ + δ) (A := A) (by linarith) hσ2 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hA_pos
  have hbd2 := diag_contour_shift_bound hCs hAs hζ_strip hMg'
    (α := 1 - σ) (a := σ - 1 - δ) (A := A) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hA_pos
  set S₁ : ℂ := ∑' r : ℕ, if r = 0 then (0 : ℂ)
    else ((((r : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) * selbergGaussWeight (((r : ℝ) ^ 2) / A)
  set S₂ : ℂ := ∑' r : ℕ, if r = 0 then (0 : ℂ)
    else ((((r : ℝ) ^ (-2 * (1 - σ)) : ℝ) : ℂ)) * selbergGaussWeight (((r : ℝ) ^ 2) / A)
  set p₁ : ℂ := ((1 / 2 - σ : ℝ) : ℂ)
  set p₂ : ℂ := ((1 / 2 - (1 - σ) : ℝ) : ℂ)
  set R₁ : ℂ := (1 / 2 : ℂ) * (A : ℂ) ^ p₁ * Complex.exp (p₁ ^ 2) / p₁
  set R₂ : ℂ := (1 / 2 : ℂ) * (A : ℂ) ^ p₂ * Complex.exp (p₂ ^ 2) / p₂
  have hcancel : ((P ^ (-σ) : ℝ) : ℂ) * R₁ +
      ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) * R₂ = 0 := by
    have hpow1 : ((P ^ (-σ) : ℝ) : ℂ) * (A : ℂ) ^ p₁ =
        ((X ^ (1 / 2 - σ) * P ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hA_pos.le, ← Complex.ofReal_mul]; congr 1; dsimp only [A]
      rw [Real.div_rpow hX_pos.le hP_pos.le, div_eq_mul_inv, ← Real.rpow_neg hP_pos.le,
        ← mul_assoc, mul_comm (P ^ (-σ)), mul_assoc, ← Real.rpow_add hP_pos]
      congr 2; ring
    have hpow2 : ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) * (A : ℂ) ^ p₂ =
        ((X ^ (1 / 2 - σ) * P ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hA_pos.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; dsimp only [A]
      rw [Real.div_rpow hX_pos.le hP_pos.le, div_eq_mul_inv, ← Real.rpow_neg hP_pos.le]
      calc X ^ (1 - 2 * σ) * P ^ (-(1 - σ)) * (X ^ (1 / 2 - (1 - σ)) * P ^ (-(1 / 2 - (1 - σ))))
          = (X ^ (1 - 2 * σ) * X ^ (1 / 2 - (1 - σ))) *
              (P ^ (-(1 - σ)) * P ^ (-(1 / 2 - (1 - σ)))) := by ring
        _ = X ^ (1 / 2 - σ) * P ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hP_pos]; congr 1 <;> congr 1 <;> ring
    have hp_neg : p₂ = -p₁ := by dsimp only [p₁, p₂]; push_cast; ring
    dsimp only [R₁, R₂]
    have h1 : ((P ^ (-σ) : ℝ) : ℂ) * ((1 / 2 : ℂ) * (A : ℂ) ^ p₁ * Complex.exp (p₁ ^ 2) / p₁) =
        (1 / 2 : ℂ) * (((P ^ (-σ) : ℝ) : ℂ) * (A : ℂ) ^ p₁) * Complex.exp (p₁ ^ 2) / p₁ := by ring
    have h2 : ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * (A : ℂ) ^ p₂ * Complex.exp (p₂ ^ 2) / p₂) =
        (1 / 2 : ℂ) * (((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) * (A : ℂ) ^ p₂) *
          Complex.exp (p₂ ^ 2) / p₂ := by ring
    rw [h1, h2, hpow1, hpow2, hp_neg, neg_sq, div_neg]; ring
  have hrew : selbergDiagTerm u v σ 0 t + selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t -
      (riemannZeta ((2 * σ : ℝ) : ℂ) * ((P ^ (-σ) : ℝ) : ℂ) +
        ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
          ((P ^ (-(1 - σ)) : ℝ) : ℂ)) =
      ((P ^ (-σ) : ℝ) : ℂ) * (S₁ - (riemannZeta ((2 * σ : ℝ) : ℂ) + R₁)) +
      ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) *
        (S₂ - (riemannZeta ((2 * (1 - σ) : ℝ) : ℂ) + R₂)) := by
    have hdiag1 : selbergDiagTerm u v σ 0 t = ((P ^ (-σ) : ℝ) : ℂ) * S₁ := by
      simp [selbergDiagTerm, Real.rpow_zero, S₁, P, A, X]
    have hdiag2 : selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t =
        ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) * S₂ := by
      simp [selbergDiagTerm, S₂, P, A, X]
    rw [hdiag1, hdiag2, show ((2 * (1 - σ) : ℝ) : ℂ) = ((2 - 2 * σ : ℝ) : ℂ) by congr 1; ring]
    linear_combination hcancel
  rw [hrew]
  have he1 : ‖((P ^ (-σ) : ℝ) : ℂ) * (S₁ - (riemannZeta ((2 * σ : ℝ) : ℂ) + R₁))‖ ≤
      C₀ * (4 * (2 * π)) * T ^ (-σ + δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
    have ha1 : (1 / 4 : ℝ) ≤ |-σ + δ| := by rw [abs_of_neg (by linarith)]; linarith
    have hpow : P ^ (-σ) * A ^ (-σ + δ) ≤ (2 * π) * T ^ (-σ + δ) := by
      dsimp only [A]
      rw [Real.div_rpow hX_pos.le hP_pos.le, div_eq_mul_inv, ← Real.rpow_neg hP_pos.le,
        ← mul_assoc, mul_comm (P ^ (-σ)), mul_assoc, ← Real.rpow_add hP_pos,
        show -σ + -(-σ + δ) = -δ by ring]
      exact (mul_le_mul (rpow_div_two_pi_le (by linarith) (by linarith) (by linarith) ht1)
        (Real.rpow_le_one_of_one_le_of_nonpos hP_ge1 (by linarith))
        (by positivity) (by positivity)).trans_eq (mul_one _)
    calc P ^ (-σ) * ‖S₁ - (riemannZeta ((2 * σ : ℝ) : ℂ) + R₁)‖
        ≤ C₀ * (P ^ (-σ) * A ^ (-σ + δ)) / |-σ + δ| :=
          (mul_le_mul_of_nonneg_left hbd1 (by positivity)).trans_eq (by ring)
      _ ≤ C₀ * ((2 * π) * T ^ (-σ + δ)) / (1 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hC₀_nn) (by norm_num) ha1
      _ = C₀ * (4 * (2 * π)) * T ^ (-σ + δ) := by ring
  have he2 : ‖((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ((P ^ (-(1 - σ)) : ℝ) : ℂ) *
      (S₂ - (riemannZeta ((2 * (1 - σ) : ℝ) : ℂ) + R₂))‖ ≤
      C₀ * ((2 * π) ^ 2 / δ) * T ^ (-σ + δ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
    have ha2 : δ ≤ |σ - 1 - δ| := by rw [abs_of_neg (by linarith)]; linarith
    have hpow : X ^ (1 - 2 * σ) * P ^ (-(1 - σ)) * A ^ (σ - 1 - δ) ≤
        (2 * π) ^ 2 * T ^ (-σ + δ) := by
      dsimp only [A]
      rw [Real.div_rpow hX_pos.le hP_pos.le, div_eq_mul_inv, ← Real.rpow_neg hP_pos.le]
      have hsimp : X ^ (1 - 2 * σ) * P ^ (-(1 - σ)) *
          (X ^ (σ - 1 - δ) * P ^ (-(σ - 1 - δ))) = X ^ (-σ - δ) * P ^ δ := by
        calc _ = (X ^ (1 - 2 * σ) * X ^ (σ - 1 - δ)) *
              (P ^ (-(1 - σ)) * P ^ (-(σ - 1 - δ))) := by ring
          _ = X ^ (-σ - δ) * P ^ δ := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hP_pos]; congr 1 <;> congr 1 <;> ring
      rw [hsimp]
      have hX_le : X ^ (-σ - δ) ≤ (2 * π) ^ 2 * T ^ (-σ - δ) := by
        calc X ^ (-σ - δ) ≤ (T / (2 * π)) ^ (-σ - δ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp only [X]; gcongr) (by linarith)
          _ = (2 * π) ^ (σ + δ) * T ^ (-σ - δ) := by
              rw [Real.div_rpow (by linarith) (by positivity), div_eq_mul_inv,
                ← Real.rpow_neg (by positivity), mul_comm]; congr 2; ring
          _ ≤ (2 * π) ^ (2 : ℝ) * T ^ (-σ - δ) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith))
              (by positivity)
          _ = (2 * π) ^ 2 * T ^ (-σ - δ) := by rw [Real.rpow_two]
      have hP_le' : P ^ δ ≤ T ^ (2 * δ) :=
        (Real.rpow_le_rpow hP_pos.le hP_le hδ0.le).trans_eq (by
          rw [← Real.rpow_natCast T 2, ← Real.rpow_mul (by linarith)]; simp)
      calc X ^ (-σ - δ) * P ^ δ ≤ ((2 * π) ^ 2 * T ^ (-σ - δ)) * T ^ (2 * δ) :=
            mul_le_mul hX_le hP_le' (by positivity) (by positivity)
        _ = (2 * π) ^ 2 * (T ^ (-σ - δ) * T ^ (2 * δ)) := by ring
        _ = (2 * π) ^ 2 * T ^ (-σ + δ) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
    calc X ^ (1 - 2 * σ) * P ^ (-(1 - σ)) *
          ‖S₂ - (riemannZeta ((2 * (1 - σ) : ℝ) : ℂ) + R₂)‖
        ≤ C₀ * (X ^ (1 - 2 * σ) * P ^ (-(1 - σ)) * A ^ (σ - 1 - δ)) / |σ - 1 - δ| :=
          (mul_le_mul_of_nonneg_left hbd2 (by positivity)).trans_eq (by ring)
      _ ≤ C₀ * ((2 * π) ^ 2 * T ^ (-σ + δ)) / δ :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hC₀_nn) hδ0 ha2
      _ = C₀ * ((2 * π) ^ 2 / δ) * T ^ (-σ + δ) := by ring
  exact (norm_add_le _ _).trans ((add_le_add he1 he2).trans (by
    nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < T) (-σ + δ)]))

/-! ### Section 5: Main assembly for Lemma 3 -/

private lemma selbergIntegral_coprime_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T σ : ℝ) (u v : ℕ), 2 ≤ T → (1 / 2 : ℝ) < σ → σ ≤ 1 →
        1 ≤ u → 1 ≤ v → u ≤ v → Nat.Coprime u v → (v : ℝ) ≤ T →
        ‖(∫ t in T..(2 * T),
            ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
              ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) -
          (∫ t in T..(2 * T),
            (riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
              (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
                riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
                ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ)))‖ ≤
          C * T ^ (1 - σ + ε) * (u : ℝ) := by
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (by linarith)
  have h2δ_le_ε : 2 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
  obtain ⟨C_sm, hC_sm, hsm⟩ := exists_selbergIntegral_small_T
  obtain ⟨C_afe, hC_afe, hafe⟩ := exists_norm_sq_riemannZeta_smooth_afe hδ0 hδ4
  obtain ⟨C_diag, hC_diag, hdiag⟩ := exists_diag_sum_sub_main_le hδ0 hδ4
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_selbergGaussWeight_cube_le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_mul_deriv_selbergGaussWeight_cube_le
  set C_off : ℝ := 2 * (3 * (2 * π) * C₀ + (2 * π) * C₁) * (832 / δ ^ 2)
  set C_tot : ℝ := max C_sm (C_afe + C_diag + 2 * C_off)
  refine ⟨C_tot, by positivity, fun T σ u v hT2 hσ1 hσ2 hu hv huv hcop hvT ↦ ?_⟩
  have huT : (u : ℝ) ≤ T := (Nat.cast_le.mpr huv).trans hvT
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have h1u : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  by_cases hT200 : T ≤ 200
  · have h1 : (1 : ℝ) ≤ T ^ (1 - σ + ε) * (u : ℝ) := by
      nlinarith [Real.one_le_rpow hT_ge1 (by linarith : 0 ≤ 1 - σ + ε)]
    calc ‖_‖ ≤ C_sm := hsm T σ u v hT2 hT200 hσ1 hσ2 hu hv huT hvT
      _ ≤ C_tot * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ C_tot * (T ^ (1 - σ + ε) * (u : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_tot * T ^ (1 - σ + ε) * (u : ℝ) := by ring
  · push Not at hT200
    have hT : 200 ≤ T := hT200.le
    obtain ⟨hc_f1, hc_d1, hoff1⟩ := norm_integral_twisted_doubleSum_sub_diag_le hC₀ hC₁
      hu hv huv hcop (by linarith : 0 ≤ σ) hσ2 (by norm_num : (-1 : ℝ) ≤ 0) le_rfl
      hδ0 hδ4 hT hvT
    obtain ⟨hc_f2, hc_d2, hoff2⟩ := norm_integral_twisted_doubleSum_sub_diag_le hC₀ hC₁
      hu hv huv hcop (by linarith : 0 ≤ 1 - σ) (by linarith) (by linarith : -1 ≤ 1 - 2 * σ)
      (by linarith : 1 - 2 * σ ≤ 0) hδ0 hδ4 hT hvT
    set f_lhs : ℝ → ℂ := fun t ↦
      ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
        ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
    set f₁ : ℝ → ℂ := fun t ↦
      ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) * (((t / (2 * π)) ^ (0 : ℝ) : ℝ) : ℂ) *
        selbergDoubleSum σ t
    set f₂ : ℝ → ℂ := fun t ↦
      ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) * (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
        selbergDoubleSum (1 - σ) t
    set f_main : ℝ → ℂ := fun t ↦
      riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
        (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
          ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ)
    have hc_lhs : ContinuousOn f_lhs (Set.Icc T (2 * T)) := by
      have hc1 : ContinuousOn (fun t : ℝ ↦ ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)))
          (Set.Icc T (2 * T)) := (Continuous.const_cpow (by fun_prop) (Or.inl (div_ne_zero
            (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))))).continuousOn
      have hc2 : ContinuousOn (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I))
          (Set.Icc T (2 * T)) := fun t ht ↦ by
        have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith [ht.1]
        exact (ContinuousAt.comp (g := riemannZeta) (f := fun s : ℝ ↦ (σ : ℂ) + (s : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)).continuousWithinAt
      exact hc1.mul (Complex.continuous_ofReal.comp_continuousOn (hc2.norm.pow 2))
    have hc_main : ContinuousOn f_main (Set.Icc T (2 * T)) := by
      have hcX : ContinuousOn (fun t : ℝ ↦ (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ))
          (Set.Icc T (2 * T)) :=
        Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.div_const _).rpow_const
          fun t ht ↦ Or.inl (div_pos (by linarith [ht.1] : 0 < t) (by positivity)).ne')
      exact continuousOn_const.add ((hcX.mul continuousOn_const).mul continuousOn_const)
    have hi_lhs := hc_lhs.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_f1 := hc_f1.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_f2 := hc_f2.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_d1 := hc_d1.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_d2 := hc_d2.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_main := hc_main.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hdecomp : (∫ t in T..(2 * T), f_lhs t) - (∫ t in T..(2 * T), f_main t) =
        (∫ t in T..(2 * T), (f_lhs t - (f₁ t + f₂ t))) +
        ((∫ t in T..(2 * T), f₁ t) - (∫ t in T..(2 * T), selbergDiagTerm u v σ 0 t)) +
        ((∫ t in T..(2 * T), f₂ t) -
          (∫ t in T..(2 * T), selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t)) +
        (∫ t in T..(2 * T),
          (selbergDiagTerm u v σ 0 t + selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t - f_main t)) := by
      rw [intervalIntegral.integral_sub hi_lhs (hi_f1.add hi_f2),
        intervalIntegral.integral_add hi_f1 hi_f2,
        intervalIntegral.integral_sub (hi_d1.add hi_d2) hi_main,
        intervalIntegral.integral_add hi_d1 hi_d2]; ring
    have hT_pow : T ^ (-σ + δ) * T = T ^ (1 - σ + δ) := by
      have : T ^ (-σ + δ) * T ^ (1 : ℝ) = T ^ (1 - σ + δ) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      simpa only [Real.rpow_one] using this
    have hT_abs : |2 * T - T| = T := by
      rw [show 2 * T - T = T by ring, abs_of_pos hT_pos]
    have hbd_afe : ‖∫ t in T..(2 * T), (f_lhs t - (f₁ t + f₂ t))‖ ≤
        C_afe * T ^ (1 - σ + δ) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ f_lhs t - (f₁ t + f₂ t)) (a := T) (b := 2 * T)
        (C := C_afe * T ^ (-σ + δ)) fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht
          have hrew : f_lhs t - (f₁ t + f₂ t) = ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
              (((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) -
                (selbergDoubleSum σ t +
                  (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) * selbergDoubleSum (1 - σ) t)) := by
            dsimp only [f_lhs, f₁, f₂]
            rw [Real.rpow_zero, Complex.ofReal_one, mul_one]; ring
          rw [hrew, norm_mul, norm_cpow_natDiv_I_mul (by omega) (by omega), one_mul]
          exact (hafe σ hσ1 hσ2 t (by linarith [ht.1])).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hT_pos ht.1.le (by linarith)) hC_afe.le)
      rw [hT_abs] at h1; exact h1.trans_eq (by rw [mul_assoc, hT_pow])
    have hbd_diag : ‖∫ t in T..(2 * T),
        (selbergDiagTerm u v σ 0 t + selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t - f_main t)‖ ≤
        C_diag * T ^ (1 - σ + δ) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ selbergDiagTerm u v σ 0 t +
          selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t - f_main t)
        (a := T) (b := 2 * T) (C := C_diag * T ^ (-σ + δ)) fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht
          exact hdiag T σ t u v hT hσ1 hσ2 hu hv huT hvT ht.1.le ht.2
      rw [hT_abs] at h1; exact h1.trans_eq (by rw [mul_assoc, hT_pow])
    have hbd_o1 : ‖(∫ t in T..(2 * T), f₁ t) - (∫ t in T..(2 * T), selbergDiagTerm u v σ 0 t)‖ ≤
        C_off * T ^ (1 - σ + ε) * (u : ℝ) := by
      refine hoff1.trans ?_
      rw [show (0 : ℝ) + 1 - σ + 2 * δ = 1 - σ + 2 * δ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)) (by positivity)) hu_pos.le
    have hbd_o2 : ‖(∫ t in T..(2 * T), f₂ t) -
        (∫ t in T..(2 * T), selbergDiagTerm u v (1 - σ) (1 - 2 * σ) t)‖ ≤
        C_off * T ^ (1 - σ + ε) * (u : ℝ) := by
      refine hoff2.trans ?_
      rw [show (1 - 2 * σ) + 1 - (1 - σ) + 2 * δ = 1 - σ + 2 * δ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)) (by positivity)) hu_pos.le
    have hT_δ_ε : T ^ (1 - σ + δ) ≤ T ^ (1 - σ + ε) * (u : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)).trans_eq (mul_one _).symm).trans
        (mul_le_mul_of_nonneg_left h1u (by positivity))
    change ‖(∫ t in T..(2 * T), f_lhs t) - (∫ t in T..(2 * T), f_main t)‖ ≤ _
    rw [hdecomp]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hbd_afe hbd_o1)) hbd_o2)) hbd_diag)
    calc ‖_‖ ≤ C_afe * (T ^ (1 - σ + ε) * (u : ℝ)) + C_off * T ^ (1 - σ + ε) * (u : ℝ) +
          C_off * T ^ (1 - σ + ε) * (u : ℝ) + C_diag * (T ^ (1 - σ + ε) * (u : ℝ)) :=
          htri.trans (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hT_δ_ε hC_afe.le) le_rfl) le_rfl)
            (mul_le_mul_of_nonneg_left hT_δ_ε hC_diag.le))
      _ = (C_afe + C_diag + 2 * C_off) * (T ^ (1 - σ + ε) * (u : ℝ)) := by ring
      _ ≤ C_tot * (T ^ (1 - σ + ε) * (u : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C_tot * T ^ (1 - σ + ε) * (u : ℝ) := by ring

/-- **Selberg's twisted second moment of the Riemann zeta function** (Roberts `arXiv:2212.01411`,
Lemma 3 / , after Selberg, Lemma 6): for every `ε > 0`, there exists
`C > 0` such that uniformly for `T ≥ 2`, `1/2 < σ ≤ 1`, and positive integers `1 ≤ h, k ≤ T`,
```
‖∫_T^{2T} (h/k)^{it} ‖ζ(σ+it)‖² dt
  - ∫_T^{2T} (ζ(2σ)((h,k)²/(hk))^σ + (t/(2π))^{1-2σ} ζ(2-2σ)((h,k)²/(hk))^{1-σ}) dt‖
  ≤ C * T^{1 - σ + ε} * min h k.
``` -/
theorem selbergIntegral {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T σ : ℝ) (h k : ℕ), 2 ≤ T → (1 / 2 : ℝ) < σ → σ ≤ 1 →
        1 ≤ h → 1 ≤ k → (h : ℝ) ≤ T → (k : ℝ) ≤ T →
        ‖(∫ t in T..(2 * T),
            ((h : ℂ) / (k : ℂ)) ^ (Complex.I * (t : ℂ)) *
              ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) -
          (∫ t in T..(2 * T),
            (riemannZeta ((2 * σ : ℝ) : ℂ) *
                ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ σ : ℝ) : ℂ) +
              (((t / (2 * Real.pi)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
                riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
                ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ) : ℝ) : ℂ)))‖ ≤
          C * T ^ (1 - σ + ε) * (min h k : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := selbergIntegral_coprime_le hε
  refine ⟨C, hC, fun T σ h k hT hσ1 hσ2 hh hk hhT hkT ↦ ?_⟩
  set g : ℕ := Nat.gcd h k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hh
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  set u : ℕ := h / g
  set v : ℕ := k / g
  have hgu : g * u = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h k)
  have hgv : g * v = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right h k)
  have hu : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgu; omega
  have hv : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgv; omega
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_le_h : u ≤ h := Nat.div_le_self h g
  have hv_le_k : v ≤ k := Nat.div_le_self k g
  have huT : (u : ℝ) ≤ T := (Nat.cast_le.mpr hu_le_h).trans hhT
  have hvT : (v : ℝ) ≤ T := (Nat.cast_le.mpr hv_le_k).trans hkT
  have hratio : ((h : ℂ) / (k : ℂ)) = ((u : ℂ) / (v : ℂ)) := by
    have hg_neC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [← hgu, ← hgv, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hg_neC]
  have hgcd_rat : (g : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ)) = ((u * v : ℕ) : ℝ)⁻¹ := by
    rw [← hgu, ← hgv]; push_cast
    field_simp [hg_ne, (Nat.cast_ne_zero.mpr (by omega) : (u : ℝ) ≠ 0),
      (Nat.cast_ne_zero.mpr (by omega) : (v : ℝ) ≠ 0)]
  have hpow_eq : ∀ α : ℝ, ((g : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ α =
      ((u * v : ℕ) : ℝ) ^ (-α) := fun α ↦ by
    rw [hgcd_rat, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  simp_rw [hratio, hpow_eq]
  by_cases huv : u ≤ v
  · have hu_min : (u : ℝ) ≤ (min h k : ℝ) := by
      exact_mod_cast le_min hu_le_h (huv.trans hv_le_k)
    exact (hmain T σ u v hT hσ1 hσ2 hu hv huv hcop hvT).trans
      (mul_le_mul_of_nonneg_left hu_min (by positivity))
  · push Not at huv
    have hvu : v ≤ u := huv.le
    have hv_min : (v : ℝ) ≤ (min h k : ℝ) := by
      exact_mod_cast le_min (hvu.trans hu_le_h) hv_le_k
    have hconj_eq :
        conj ((∫ t in T..(2 * T),
            ((v : ℂ) / (u : ℂ)) ^ (I * (t : ℂ)) *
              ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) -
          (∫ t in T..(2 * T),
            (riemannZeta ((2 * σ : ℝ) : ℂ) * ((((v * u : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
              (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
                riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
                ((((v * u : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ)))) =
        (∫ t in T..(2 * T),
            ((u : ℂ) / (v : ℂ)) ^ (I * (t : ℂ)) *
              ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) -
          (∫ t in T..(2 * T),
            (riemannZeta ((2 * σ : ℝ) : ℂ) * ((((u * v : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
              (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) *
                riemannZeta ((2 - 2 * σ : ℝ) : ℂ) *
                ((((u * v : ℕ) : ℝ) ^ (-(1 - σ)) : ℝ) : ℂ))) := by
      rw [map_sub, ← intervalIntegral.intervalIntegral_conj,
        ← intervalIntegral.intervalIntegral_conj]
      congr 1
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [map_mul, conj_cpow_natDiv_I_mul (by omega) (by omega), Complex.conj_ofReal]
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [map_add, map_mul, map_mul, map_mul, riemannZeta_ofReal_conj,
          riemannZeta_ofReal_conj, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
          Nat.mul_comm v u]
    rw [← hconj_eq, Complex.norm_conj]
    exact (hmain T σ v u hT hσ1 hσ2 hv hu hvu hcop.symm huT).trans
      (mul_le_mul_of_nonneg_left hv_min (by positivity))

end RiemannZeta

end Papers.arxiv_2212_01411
