module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.BackwardStripBounds
public import Papers.arxiv_2211_12295.KernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2211_12295.Apriori

/-!
# Weighted Characteristic Kernel Bounds for `I_-` and `I_+ + I_-`

This module completes the weighted `L^∞` characteristic kernel bounds from Section 4 of Kitamura
(`arXiv:2211.12295`) by establishing `charNormWeight_mul_Iminus_le` on the half-plane `0 ≤ x`
and combining it with `charNormWeight_mul_Iplus_le` via reflection symmetry to obtain
`charNormWeight_mul_Iplus_add_Iminus_le` for all `x : ℝ` with `|x| ≤ t + R`.

## Main declarations

* `Papers.arxiv_2211_12295.charNormWeight_mul_Iminus_le`: weighted `L^∞` estimate
  `w(x, t) * I_-(x, t) ≤ C * E_{a,b}(T)` for `0 ≤ x ≤ t + R` and `0 ≤ t ≤ T`.
* `Papers.arxiv_2211_12295.charNormWeight_mul_Iplus_add_Iminus_le`: combined two-characteristic
  weighted estimate `w(x, t) * (I_+(x, t) + I_-(x, t)) ≤ C * E_{a,b}(T)` for all `|x| ≤ t + R`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 4 (estimates for `I_-` and Lemma 3.1).
-/

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2211_12295

public section

private lemma charNormWeight_rpow_neg_of_cone {R a p y s : ℝ}
    (hR : 1 ≤ R) (hcone : R < s - |y|) :
    (charNormWeight R a y s) ^ (-p) =
      if a < -1 then (1 + s + |y|) ^ (-p * (1 + a))
      else (1 + s - |y|) ^ (-p * (1 + a)) := by
  rw [charNormWeight_def]; simp only [ite_eq_left hcone]
  split_ifs with ha1
  · rw [← Real.rpow_mul (by linarith [abs_nonneg y])]
    ring_nf
  · rw [← Real.rpow_mul (by linarith)]
    ring_nf

private lemma cone_weight_mul_Iminus_mid_le {p a b R T x t : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (htT : t ≤ T) (hx : 0 ≤ x) (hcone : R < t - x) :
    charNormWeight R a x t *
        ∫ s in ((t - x + R) / 2)..(t - x),
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
      (2 ^ |1 + a| * 3 ^ |1 + b|) *
        (if -1 ≤ a then
          if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
          else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
          else (2 * (-p * (1 + a) - b))⁻¹
         else
          if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
          else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
          else (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b)) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  set c₂ : ℝ := (t - x + R) / 2
  have hc₂_two : 2 * c₂ = t - x + R := by dsimp [c₂]; ring
  have hc₂_tx : c₂ ≤ t - x := by dsimp [c₂]; linarith
  have hc₂0 : 0 ≤ c₂ := by dsimp [c₂]; linarith
  have huA : 1 ≤ 1 + 2 * c₂ - (t - x) := by linarith
  have huB : 1 + 2 * (t - x) - (t - x) = 1 + t - x := by ring
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  have hKab : 0 < Kab := by positivity
  have hint_full := intervalIntegrable_Iminus (R := R) (a := a) (b := b) (p := p) (x := x)
    (t := t) hp0 hR (by linarith)
  have hint_mid := intervalIntegrable_split_right
    (intervalIntegrable_split_left hint_full (by linarith) (by linarith)) hc₂0 hc₂_tx
  by_cases ha1 : -1 ≤ a
  · rw [ite_eq_left ha1]
    have hw_eq : charNormWeight R a x t = (1 + t - x) ^ (1 + a) := by
      rw [charNormWeight_def]
      simp only [abs_of_nonneg hx, ite_eq_left hcone, ite_eq_right (not_lt.mpr ha1)]
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ Kab * (1 + t - x) ^ (-(1 + a)) *
          (1 + 2 * s - (t - x)) ^ (-(p * (1 + a) + 1 + b))) volume c₂ (t - x) :=
      ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc c₂ (t - x))).rpow_const
        (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1, hc₂_two]))).const_mul
        (Kab * (1 + t - x) ^ (-(1 + a))) |>.intervalIntegrable_of_Icc hc₂_tx
    have hmono :
        ∫ s in c₂..(t - x),
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
          Kab * (1 + t - x) ^ (-(1 + a)) *
            ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(p * (1 + a) + 1 + b)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_mono_on_Ioc hc₂_tx hint_mid hint_rhs fun s hs ↦ ?_
      rcases hs with ⟨hs1, hst⟩
      have hs0 : 0 ≤ s := hc₂0.trans hs1.le
      have hy_nonpos : x - t + s ≤ 0 := by linarith
      have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos hy_nonpos]; ring
      have hsum_y : s + |x - t + s| = t - x := by rw [habs_y]; ring
      have hdiff_y : s - |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
      have hcone_y : R < s - |x - t + s| := by rw [hdiff_y]; linarith [hs1, hc₂_two]
      have hcond : |x - t + s| ≤ s + R := by rw [habs_y]; linarith [hs1, hc₂_two]
      have hw_s : (charNormWeight R a (x - t + s) s) ^ (-p) =
          (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) := by
        rw [charNormWeight_rpow_neg_of_cone hR hcone_y, ite_eq_right (not_lt.mpr ha1),
          add_sub_assoc, hdiff_y, ← add_sub_assoc]
      rw [ite_eq_left hcond, hw_s]
      have hK := charKernel_upper a b (x - t + s) s hs0
      have h2s_pos : 0 < 1 + 2 * s - (t - x) := by linarith [hs1, hc₂_two]
      have heq_abs : abs (s - |x - t + s|) = 2 * s - (t - x) := by
        rw [hdiff_y, abs_of_nonneg (by linarith [hs1, hc₂_two, hR])]
      rw [add_assoc 1 s _, hsum_y, heq_abs,
        show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl,
        ← add_sub_assoc 1 t x, ← add_sub_assoc 1 (2 * s) (t - x)] at hK
      calc
        (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) * charKernel a b (x - t + s) s
          ≤ (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
              (Kab * ((1 + t - x) ^ (-(1 + a)) * (1 + 2 * s - (t - x)) ^ (-(1 + b)))) :=
            mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg h2s_pos.le _)
        _ = Kab * (1 + t - x) ^ (-(1 + a)) *
              ((1 + 2 * s - (t - x)) ^ (-p * (1 + a)) * (1 + 2 * s - (t - x)) ^ (-(1 + b))) := by
            ring
        _ = Kab * (1 + t - x) ^ (-(1 + a)) *
              (1 + 2 * s - (t - x)) ^ (-(p * (1 + a) + 1 + b)) := by
            rw [← Real.rpow_add h2s_pos]
            congr 2
            ring
    have hint_tail := integral_rpow_le_lifespanWeightE (b := b) ha1 hp hR hT htT hx
      hcone.le hc₂_tx huA huB
    have hw_cancel : (1 + t - x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a)) = 1 := by
      rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    calc
      charNormWeight R a x t *
          ∫ s in c₂..(t - x),
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s
        ≤ (1 + t - x) ^ (1 + a) * (Kab * (1 + t - x) ^ (-(1 + a)) *
            ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(p * (1 + a) + 1 + b))) := by
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by linarith) _)
      _ = Kab * ((1 + t - x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a))) *
            ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(p * (1 + a) + 1 + b)) := by ring
      _ = Kab * ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(p * (1 + a) + 1 + b)) := by
          rw [hw_cancel, mul_one]
      _ ≤ Kab * ((if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
            else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
            else (2 * (-p * (1 + a) - b))⁻¹) * lifespanWeightE p a b R T) :=
          mul_le_mul_of_nonneg_left hint_tail hKab.le
      _ = _ := by
          change (2 ^ |1 + a| * 3 ^ |1 + b|) * _ = _
          ring
  · push Not at ha1
    rw [ite_eq_right (not_le.mpr ha1)]
    have hw_eq : charNormWeight R a x t = (1 + t + x) ^ (1 + a) := by
      rw [charNormWeight_def]; simp only [abs_of_nonneg hx, ite_eq_left hcone, ite_eq_left ha1]
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ Kab * (1 + t - x) ^ (-(1 + a)) * (1 + t - x) ^ (-p * (1 + a)) *
          (1 + 2 * s - (t - x)) ^ (-(1 + b))) volume c₂ (t - x) :=
      ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc c₂ (t - x))).rpow_const
        (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1, hc₂_two]))).const_mul
        (Kab * (1 + t - x) ^ (-(1 + a)) * (1 + t - x) ^ (-p * (1 + a)))
        |>.intervalIntegrable_of_Icc hc₂_tx
    have hmono :
        ∫ s in c₂..(t - x),
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
          Kab * (1 + t - x) ^ (-(1 + a)) * (1 + t - x) ^ (-p * (1 + a)) *
            ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(1 + b)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_mono_on_Ioc hc₂_tx hint_mid hint_rhs fun s hs ↦ ?_
      rcases hs with ⟨hs1, hst⟩
      have hs0 : 0 ≤ s := hc₂0.trans hs1.le
      have hy_nonpos : x - t + s ≤ 0 := by linarith
      have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos hy_nonpos]; ring
      have hsum_y : s + |x - t + s| = t - x := by rw [habs_y]; ring
      have hdiff_y : s - |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
      have hcone_y : R < s - |x - t + s| := by rw [hdiff_y]; linarith [hs1, hc₂_two]
      have hcond : |x - t + s| ≤ s + R := by rw [habs_y]; linarith [hs1, hc₂_two]
      have hw_s : (charNormWeight R a (x - t + s) s) ^ (-p) =
          (1 + t - x) ^ (-p * (1 + a)) := by
        rw [charNormWeight_rpow_neg_of_cone hR hcone_y, ite_eq_left ha1, add_assoc 1 s _,
          hsum_y, ← add_sub_assoc]
      rw [ite_eq_left hcond, hw_s]
      have hK := charKernel_upper a b (x - t + s) s hs0
      have heq_abs : |s - (|x - t + s|)| = 2 * s - (t - x) := by
        rw [hdiff_y, abs_of_nonneg (by linarith [hs1, hc₂_two, hR])]
      rw [add_assoc 1 s _, hsum_y, ← add_sub_assoc, heq_abs, ← add_sub_assoc] at hK
      calc
        (1 + t - x) ^ (-p * (1 + a)) * charKernel a b (x - t + s) s
          ≤ (1 + t - x) ^ (-p * (1 + a)) *
              (Kab * ((1 + t - x) ^ (-(1 + a)) * (1 + 2 * s - (t - x)) ^ (-(1 + b)))) :=
            mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg (by linarith) _)
        _ = Kab * (1 + t - x) ^ (-(1 + a)) * (1 + t - x) ^ (-p * (1 + a)) *
              (1 + 2 * s - (t - x)) ^ (-(1 + b)) := by ring
    have hw_le1 : (1 + t + x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a)) ≤ 1 := by
      have h1 : (1 + t + x) ^ (1 + a) ≤ (1 + t - x) ^ (1 + a) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      calc
        (1 + t + x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a))
          ≤ (1 + t - x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
        _ = 1 := by rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    have hint_tail := rpow_mul_integral_rpow_le_lifespanWeightE (b := b) (Z := 1 + t - x)
      ha1 hp hR hT hc₂_tx huA (by linarith) (by linarith)
    have htail_nonneg : 0 ≤ (1 + t - x) ^ (-p * (1 + a)) *
        ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(1 + b)) := by
      refine mul_nonneg (Real.rpow_nonneg (by linarith) _) ?_
      refine intervalIntegral.integral_nonneg hc₂_tx fun s hs ↦ ?_
      rw [Set.mem_Icc] at hs
      exact Real.rpow_nonneg (by linarith [hs.1, hc₂_two]) _
    calc
      charNormWeight R a x t *
          ∫ s in c₂..(t - x),
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s
        ≤ (1 + t + x) ^ (1 + a) *
            (Kab * (1 + t - x) ^ (-(1 + a)) * (1 + t - x) ^ (-p * (1 + a)) *
              ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(1 + b))) := by
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by linarith) _)
      _ = Kab * (((1 + t + x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a))) *
            ((1 + t - x) ^ (-p * (1 + a)) *
              ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(1 + b)))) := by ring
      _ ≤ Kab * (1 * ((1 + t - x) ^ (-p * (1 + a)) *
            ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(1 + b)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hKab.le
          exact mul_le_mul_of_nonneg_right hw_le1 htail_nonneg
      _ = Kab * ((1 + t - x) ^ (-p * (1 + a)) *
            ∫ s in c₂..(t - x), (1 + 2 * s - (t - x)) ^ (-(1 + b))) := by ring
      _ ≤ Kab * ((if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
            else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
            else (2 * -b)⁻¹ * 2 ^ (-p * (1 + a) - b)) * lifespanWeightE p a b R T) :=
          mul_le_mul_of_nonneg_left hint_tail hKab.le
      _ = _ := by
          rw [show Kab = 2 ^ |1 + a| * 3 ^ |1 + b| from rfl]
          ring

private lemma cone_weight_mul_Iminus_tail_of_ge_neg_one {p a b R T x t : ℝ}
    (ha1 : -1 ≤ a) (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (htT : t ≤ T) (hx : 0 ≤ x) (hcone : R < t - x) :
    charNormWeight R a x t *
        ∫ s in (t - x)..t,
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
      (2 ^ |1 + a| * 3 ^ |1 + b|) *
        (if 0 < a then (2 * a)⁻¹ * max 1 (2 ^ (-p * (1 + a) - b))
         else if a = 0 then
           2⁻¹ * (if -p ≤ b then 1 else (-p - b)⁻¹ * 2 ^ (-p - b))
         else if -1 < a then
           (2 * (-a))⁻¹ * max (2 ^ (-a)) (max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)))
         else if a = -1 then 2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b)))
         else 2⁻¹ * max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b))) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have htx_le : t - x ≤ t := by linarith
  have huA : 1 ≤ 1 + 2 * (t - x) - (t - x) := by linarith
  have huB : 1 + 2 * t - (t - x) = 1 + t + x := by ring
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  have hKab : 0 < Kab := by positivity
  have hE : 1 ≤ lifespanWeightE p a b R T := one_le_lifespanWeightE hp hR hT
  have hint_full := intervalIntegrable_Iminus (R := R) (a := a) (b := b) (p := p) (x := x)
    (t := t) hp0 hR (by linarith)
  have hint_tail := intervalIntegrable_split_right hint_full (by linarith) htx_le
  have hw_eq : charNormWeight R a x t = (1 + t - x) ^ (1 + a) := by
    rw [charNormWeight_def]
    simp only [abs_of_nonneg hx, ite_eq_left hcone, ite_eq_right (not_lt.mpr ha1)]
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) *
        (1 + 2 * s - (t - x)) ^ (-(1 + a))) volume (t - x) t :=
    ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc (t - x) t)).rpow_const
      (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1]))).const_mul
      (Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)))
      |>.intervalIntegrable_of_Icc htx_le
  have hmono :
      ∫ s in (t - x)..t,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s ≤
        Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) *
          ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_Ioc htx_le hint_tail hint_rhs fun s hs ↦ ?_
    rcases hs with ⟨hs1, hst⟩
    have hs0 : 0 ≤ s := by linarith
    have hy_nonneg : 0 ≤ x - t + s := by linarith
    have habs_y : |x - t + s| = x - t + s := abs_of_nonneg hy_nonneg
    have hsum_y : s + |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
    have hdiff_y : s - |x - t + s| = t - x := by rw [habs_y]; ring
    have hcone_y : R < s - |x - t + s| := by rw [hdiff_y]; exact hcone
    have hcond : |x - t + s| ≤ s + R := by rw [habs_y]; linarith
    have hw_s : (charNormWeight R a (x - t + s) s) ^ (-p) =
        (1 + t - x) ^ (-p * (1 + a)) := by
      rw [charNormWeight_rpow_neg_of_cone hR hcone_y, ite_eq_right (not_lt.mpr ha1),
        add_sub_assoc, hdiff_y, ← add_sub_assoc]
    rw [ite_eq_left hcond, hw_s]
    have hK := charKernel_upper a b (x - t + s) s hs0
    have heq_abs : abs (s - |x - t + s|) = t - x := by
      rw [hdiff_y, abs_of_nonneg (by linarith)]
    rw [add_assoc 1 s _, hsum_y, heq_abs,
      show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl,
      ← add_sub_assoc 1 (2 * s) (t - x), ← add_sub_assoc 1 t x] at hK
    calc
      (1 + t - x) ^ (-p * (1 + a)) * charKernel a b (x - t + s) s
        ≤ (1 + t - x) ^ (-p * (1 + a)) *
            (Kab * ((1 + 2 * s - (t - x)) ^ (-(1 + a)) * (1 + t - x) ^ (-(1 + b)))) :=
          mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg (by linarith) _)
      _ = Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) *
            (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by ring
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
    rw [ite_eq_right hnot0, ite_eq_right ha_neg.ne]
    rcases lt_or_eq_of_le ha1 with ha_gt | rfl
    · rw [ite_eq_left ha_gt]
      have hint_a := integral_one_add_two_mul_sub_rpow_of_lt_one (q := 1 + a)
        (by linarith) htx_le huA
      rw [huB] at hint_a
      have hexp1 : 1 - (1 + a) = -a := by ring
      rw [hexp1] at hint_a
      have hpow_comb : (1 + t - x) ^ (1 + a) *
          ((1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b))) =
          (1 + t - x) ^ (-(p * (1 + a) + b - a)) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        congr 2
        ring
      have htail_bound : (1 + t - x) ^ (-(p * (1 + a) + b - a)) * (1 + t + x) ^ (-a) ≤
          max (2 ^ (-a)) (max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b))) *
            lifespanWeightE p a b R T := by
        rcases le_or_gt 0 (p * (1 + a) + b - a) with hge | hlt
        · have hle1 : (1 + t - x) ^ (-(p * (1 + a) + b - a)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have h1 : (1 + t + x) ^ (-a) ≤ (2 * (T + 2 * R)) ^ (-a) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
          have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
          have h2 : (T + 2 * R) ^ (-a) ≤ (T + 2 * R) ^ (-a * p) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
          have hEa := rpow_neg_mul_le_lifespanWeightE (b := b) ha_neg hp hR hT
          calc
            (1 + t - x) ^ (-(p * (1 + a) + b - a)) * (1 + t + x) ^ (-a)
              ≤ 1 * (2 ^ (-a) * lifespanWeightE p a b R T) :=
                mul_le_mul hle1
                  (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hEa) (by positivity)))
                  (Real.rpow_nonneg (by linarith) _) zero_le_one
            _ = 2 ^ (-a) * lifespanWeightE p a b R T := one_mul _
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · have h1 : (1 + t - x) ^ (-(p * (1 + a) + b - a)) ≤
              (1 + t + x) ^ (-(p * (1 + a) + b - a)) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have hcomb : (1 + t + x) ^ (-(p * (1 + a) + b - a)) * (1 + t + x) ^ (-a) =
              (1 + t + x) ^ (-p * (1 + a) - b) := by
            rw [← Real.rpow_add (by linarith)]
            congr 1
            ring
          rcases le_or_gt (-p) b with hb | hb
          · have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
            have h2 : (1 + t + x) ^ (-p * (1 + a) - b) ≤ (1 + t + x) ^ (-a * p) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            have h3 : (1 + t + x) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
              Real.rpow_le_rpow (by linarith) (by linarith) hap.le
            rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
            have hEa := rpow_neg_mul_le_lifespanWeightE (a := a) (b := b) ha_neg hp hR hT
            calc
              (1 + t - x) ^ (-(p * (1 + a) + b - a)) * (1 + t + x) ^ (-a)
                ≤ (1 + t + x) ^ (-p * (1 + a) - b) :=
                  (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)).trans_eq
                    hcomb
              _ ≤ 2 ^ (-a * p) * lifespanWeightE p a b R T :=
                  h2.trans (h3.trans (mul_le_mul_of_nonneg_left hEa (by positivity)))
              _ ≤ _ := mul_le_mul_of_nonneg_right
                  ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
          · have hab_neg : p * (1 + a) + b < 0 := by nlinarith
            have h2 : (1 + t + x) ^ (-p * (1 + a) - b) ≤
                (2 * (T + 2 * R)) ^ (-p * (1 + a) - b) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
            rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
            have hEab := rpow_sub_le_lifespanWeightE (a := a) hp hR hT hab_neg.le
            calc
              (1 + t - x) ^ (-(p * (1 + a) + b - a)) * (1 + t + x) ^ (-a)
                ≤ (1 + t + x) ^ (-p * (1 + a) - b) :=
                  (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)).trans_eq
                    hcomb
              _ ≤ 2 ^ (-p * (1 + a) - b) * lifespanWeightE p a b R T :=
                  h2.trans (mul_le_mul_of_nonneg_left hEab (by positivity))
              _ ≤ _ := mul_le_mul_of_nonneg_right
                  ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
      have ha_inv_nn : 0 ≤ (2 * (-a))⁻¹ := inv_nonneg.mpr (by linarith)
      calc
        charNormWeight R a x t *
            ∫ s in (t - x)..t,
              (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                charKernel a b (x - t + s) s
          ≤ (1 + t - x) ^ (1 + a) *
              (Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) *
                ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))) := by
            rw [hw_eq]
            exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by linarith) _)
        _ = Kab * ((1 + t - x) ^ (1 + a) *
              ((1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)))) *
              ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by ring
        _ ≤ Kab * (1 + t - x) ^ (-(p * (1 + a) + b - a)) *
              ((2 * (-a))⁻¹ * (1 + t + x) ^ (-a)) := by
            rw [hpow_comb]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _))
            simpa [mul_assoc] using hint_a
        _ = Kab * (2 * (-a))⁻¹ *
              ((1 + t - x) ^ (-(p * (1 + a) + b - a)) * (1 + t + x) ^ (-a)) := by ring
        _ ≤ Kab * (2 * (-a))⁻¹ *
              (max (2 ^ (-a)) (max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b))) *
                lifespanWeightE p a b R T) :=
            mul_le_mul_of_nonneg_left htail_bound (mul_nonneg hKab.le ha_inv_nn)
        _ = _ := by ring
    · rw [ite_eq_right (lt_irrefl (-1 : ℝ)), ite_eq_left rfl]
      have hexp0 : -(1 + (-1 : ℝ)) = 0 := by ring
      simp only [hexp0, Real.rpow_zero, intervalIntegral.integral_const,
        smul_eq_mul, mul_one] at hmono
      rw [hw_eq, show (1 + (-1 : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
      have hx_le_half : x ≤ 2⁻¹ * (1 + t + x) := by linarith
      have htail_bound : 2⁻¹ * (1 + t + x) * (1 + t - x) ^ (-(1 + b)) ≤
          2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b))) * lifespanWeightE p (-1) b R T := by
        rcases le_or_gt 0 (1 + b) with hb1 | hb1
        · have hle1 : (1 + t - x) ^ (-(1 + b)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have hT1 : 2⁻¹ * (1 + t + x) ≤ (T + 2 * R) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; linarith
          have hTp : (T + 2 * R) ^ (1 : ℝ) ≤ (T + 2 * R) ^ (-(-1 : ℝ) * p) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hEm1 := rpow_neg_mul_le_lifespanWeightE (a := -1) (b := b) (by norm_num) hp hR hT
          calc
            2⁻¹ * (1 + t + x) * (1 + t - x) ^ (-(1 + b))
              ≤ (T + 2 * R) ^ (1 : ℝ) * 1 :=
                mul_le_mul hT1 hle1 (Real.rpow_nonneg (by linarith) _) (by positivity)
            _ ≤ 1 * lifespanWeightE p (-1) b R T := by
                simpa using hTp.trans hEm1
            _ ≤ 2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b))) * lifespanWeightE p (-1) b R T := by
                have h2p : (2 : ℝ) ≤ 2 ^ p := by
                  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp.le
                have hmax : (2 : ℝ) ≤ max 1 (max (2 ^ p) (2 ^ (-b))) :=
                  h2p.trans ((le_max_left _ _).trans (le_max_right _ _))
                have hhalf : (1 : ℝ) ≤ 2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b))) := by linarith
                exact mul_le_mul_of_nonneg_right hhalf
                  (lifespanWeightE_pos hp hR hT).le
        · have h1 : (1 + t - x) ^ (-(1 + b)) ≤ (1 + t + x) ^ (-(1 + b)) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have hcomb : (1 + t + x) * (1 + t + x) ^ (-(1 + b)) = (1 + t + x) ^ (-b) := by
            conv_lhs => lhs; rw [← Real.rpow_one (1 + t + x)]
            rw [← Real.rpow_add (by linarith)]
            congr 1
            ring
          rcases le_or_gt (-p) b with hb | hb
          · have h2 : (1 + t + x) ^ (-b) ≤ (1 + t + x) ^ (-(-1 : ℝ) * p) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            have h3 : (1 + t + x) ^ (-(-1 : ℝ) * p) ≤ (2 * (T + 2 * R)) ^ (-(-1 : ℝ) * p) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by nlinarith)
            rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
            have hEm1 := rpow_neg_mul_le_lifespanWeightE (a := -1) (b := b) (by norm_num) hp hR hT
            have hexp_p : -(-1 : ℝ) * p = p := by ring
            rw [hexp_p] at h2 h3 hEm1
            calc
              2⁻¹ * (1 + t + x) * (1 + t - x) ^ (-(1 + b))
                ≤ 2⁻¹ * ((1 + t + x) * (1 + t + x) ^ (-(1 + b))) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h1 (by linarith)) (by norm_num)
              _ = 2⁻¹ * (1 + t + x) ^ (-b) := by rw [hcomb]
              _ ≤ 2⁻¹ * (2 ^ p * lifespanWeightE p (-1) b R T) :=
                  mul_le_mul_of_nonneg_left
                    (h2.trans (h3.trans (mul_le_mul_of_nonneg_left hEm1 (by positivity))))
                    (by norm_num)
              _ = 2⁻¹ * 2 ^ p * lifespanWeightE p (-1) b R T := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
                    (by norm_num)) (by positivity)
          · have hab_neg : p * (1 + (-1 : ℝ)) + b < 0 := by linarith
            have h2 : (1 + t + x) ^ (-b) ≤ (2 * (T + 2 * R)) ^ (-b) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
            rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
            have hEab := rpow_sub_le_lifespanWeightE (a := -1) (b := b) hp hR hT hab_neg.le
            have hexp_b : -p * (1 + (-1 : ℝ)) - b = -b := by ring
            rw [hexp_b] at hEab
            calc
              2⁻¹ * (1 + t + x) * (1 + t - x) ^ (-(1 + b))
                ≤ 2⁻¹ * (1 + t + x) ^ (-b) := by
                  rw [mul_assoc, ← hcomb]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h1 (by linarith)) (by norm_num)
              _ ≤ 2⁻¹ * (2 ^ (-b) * lifespanWeightE p (-1) b R T) :=
                  mul_le_mul_of_nonneg_left
                    (h2.trans (mul_le_mul_of_nonneg_left hEab (by positivity))) (by norm_num)
              _ = 2⁻¹ * 2 ^ (-b) * lifespanWeightE p (-1) b R T := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
                    (by norm_num)) (by positivity)
      have hexp_p0 : -p * (1 + (-1 : ℝ)) = 0 := by ring
      rw [hexp_p0, Real.rpow_zero, mul_one] at hmono
      have hstep : Kab * (1 + t - x) ^ (-(1 + b)) * (t - (t - x)) ≤
          Kab * (2⁻¹ * (1 + t + x) * (1 + t - x) ^ (-(1 + b))) := by
        have heq_x : t - (t - x) = x := by ring
        rw [heq_x]
        have hcoeff_nn : 0 ≤ Kab * (1 + t - x) ^ (-(1 + b)) :=
          mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _)
        calc
          Kab * (1 + t - x) ^ (-(1 + b)) * x
            ≤ Kab * (1 + t - x) ^ (-(1 + b)) * (2⁻¹ * (1 + t + x)) :=
              mul_le_mul_of_nonneg_left hx_le_half hcoeff_nn
          _ = Kab * (2⁻¹ * (1 + t + x) * (1 + t - x) ^ (-(1 + b))) := by ring
      refine (hmono.trans (hstep.trans (mul_le_mul_of_nonneg_left htail_bound hKab.le))).trans_eq ?_
      rw [show Kab = 2 ^ |1 + (-1 : ℝ)| * 3 ^ |1 + b| from rfl]
      ring
  · simp only [lt_irrefl, ↓reduceIte, add_zero, Real.rpow_one, mul_one] at hw_eq hmono ⊢
    have hint_1 := integral_one_add_two_mul_sub_rpow_of_eq_one_sharp htx_le huA
    rw [huB] at hint_1
    have hpow_comb : (1 + t - x) *
        ((1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b))) =
        (1 + t - x) ^ (-p - b) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 + t - x)]
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      congr 1
      ring
    have htail_bound : (1 + t - x) ^ (-p - b) * (2⁻¹ * Real.log ((1 + t + x) / (1 + t - x))) ≤
        2⁻¹ * (if -p ≤ b then 1 else (-p - b)⁻¹ * 2 ^ (-p - b)) *
          lifespanWeightE p 0 b R T := by
      rcases le_or_gt (-p) b with hb | hb
      · rw [ite_eq_left hb, mul_one]
        have hle1 : (1 + t - x) ^ (-p - b) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hdiv_le : (1 + t + x) / (1 + t - x) ≤ T + 3 * R := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hlog_le : Real.log ((1 + t + x) / (1 + t - x)) ≤ Real.log (T + 3 * R) :=
          Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv_le
        have hlog1 : 1 ≤ Real.log (T + 3 * R) := by
          have hexp : Real.exp 1 ≤ T + 3 * R := Real.exp_one_lt_d9.le.trans (by linarith)
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) hexp
        rw [lifespanWeightE_of_zero hb]
        have hlog_pow : Real.log (T + 3 * R) ≤ (Real.log (T + 3 * R)) ^ p := by
          conv_lhs => rw [← Real.rpow_one (Real.log (T + 3 * R))]
          exact Real.rpow_le_rpow_of_exponent_le hlog1 hp.le
        have hlog_nn : 0 ≤ 2⁻¹ * Real.log ((1 + t + x) / (1 + t - x)) :=
          mul_nonneg (by norm_num)
            (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))
        calc
          (1 + t - x) ^ (-p - b) * (2⁻¹ * Real.log ((1 + t + x) / (1 + t - x)))
            ≤ 1 * (2⁻¹ * (Real.log (T + 3 * R)) ^ p) :=
              mul_le_mul hle1 (mul_le_mul_of_nonneg_left (hlog_le.trans hlog_pow) (by norm_num))
                hlog_nn zero_le_one
          _ = 2⁻¹ * (Real.log (T + 3 * R)) ^ p := one_mul _
      · rw [ite_eq_right (not_le.mpr hb)]
        have hα : 0 < -p - b := by linarith
        have hratio : 1 ≤ (1 + t + x) / (1 + t - x) :=
          (one_le_div (by linarith)).mpr (by linarith)
        have hrl := rpow_log_le_mul_rpow hratio zero_lt_one hα
        rw [Real.rpow_one, Real.rpow_one, one_div,
          Real.div_rpow (by linarith) (by linarith)] at hrl
        have hlog_prod : (1 + t - x) ^ (-p - b) * Real.log ((1 + t + x) / (1 + t - x)) ≤
            (-p - b)⁻¹ * (1 + t + x) ^ (-p - b) := by
          calc
            (1 + t - x) ^ (-p - b) * Real.log ((1 + t + x) / (1 + t - x))
              ≤ (1 + t - x) ^ (-p - b) *
                  ((-p - b)⁻¹ * ((1 + t + x) ^ (-p - b) / (1 + t - x) ^ (-p - b))) :=
                mul_le_mul_of_nonneg_left hrl (Real.rpow_nonneg (by linarith) _)
            _ = (-p - b)⁻¹ * (1 + t + x) ^ (-p - b) *
                  ((1 + t - x) ^ (-p - b) / (1 + t - x) ^ (-p - b)) := by ring
            _ = (-p - b)⁻¹ * (1 + t + x) ^ (-p - b) := by
                rw [div_self (Real.rpow_pos_of_pos (by linarith) _).ne', mul_one]
        have hpow_T : (1 + t + x) ^ (-p - b) ≤ (2 * (T + 2 * R)) ^ (-p - b) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hα.le
        rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow_T
        have hab_neg : p * (1 + (0 : ℝ)) + b < 0 := by linarith
        have hE0 := rpow_sub_le_lifespanWeightE (a := 0) (b := b) hp hR hT hab_neg.le
        have hexp0 : -p * (1 + (0 : ℝ)) - b = -p - b := by ring
        rw [hexp0] at hE0
        calc
          (1 + t - x) ^ (-p - b) * (2⁻¹ * Real.log ((1 + t + x) / (1 + t - x)))
            = 2⁻¹ * ((1 + t - x) ^ (-p - b) * Real.log ((1 + t + x) / (1 + t - x))) := by ring
          _ ≤ 2⁻¹ * ((-p - b)⁻¹ * (2 ^ (-p - b) * lifespanWeightE p 0 b R T)) :=
              mul_le_mul_of_nonneg_left
                (hlog_prod.trans (mul_le_mul_of_nonneg_left
                  (hpow_T.trans (mul_le_mul_of_nonneg_left hE0 (by positivity)))
                  (inv_nonneg.mpr hα.le)))
                (by norm_num)
          _ = 2⁻¹ * ((-p - b)⁻¹ * 2 ^ (-p - b)) * lifespanWeightE p 0 b R T := by ring
    have hcoeff0_nonneg : 0 ≤ (1 + t - x) *
        (Kab * (1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b))) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _))
    calc
      charNormWeight R 0 x t *
          ∫ s in (t - x)..t,
            (if |x - t + s| ≤ s + R then (charNormWeight R 0 (x - t + s) s) ^ (-p) else 0) *
              charKernel 0 b (x - t + s) s
        ≤ (1 + t - x) *
            (Kab * (1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b)) *
              ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-1 : ℝ)) := by
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left hmono (by linarith)
      _ ≤ (1 + t - x) *
            (Kab * (1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b)) *
              (2⁻¹ * Real.log ((1 + t + x) / (1 + t - x)))) := by
          have h1' : ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-1 : ℝ) ≤
              2⁻¹ * Real.log ((1 + t + x) / (1 + t - x)) := by
            have hsub : 1 + 2 * (t - x) - (t - x) = 1 + t - x := by ring
            rwa [hsub] at hint_1
          have hassoc : (1 + t - x) *
              (Kab * (1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b)) *
                ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-1 : ℝ)) =
              ((1 + t - x) * (Kab * (1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b)))) *
                ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-1 : ℝ) := by ring
          rw [hassoc]
          refine (mul_le_mul_of_nonneg_left h1' hcoeff0_nonneg).trans_eq ?_
          ring
      _ = Kab * ((1 + t - x) *
            ((1 + t - x) ^ (-p) * (1 + t - x) ^ (-(1 + b)))) *
            (2⁻¹ * Real.log ((1 + t + x) / (1 + t - x))) := by ring
      _ = Kab * ((1 + t - x) ^ (-p - b) *
            (2⁻¹ * Real.log ((1 + t + x) / (1 + t - x)))) := by rw [hpow_comb, mul_assoc]
      _ ≤ Kab * (2⁻¹ * (if -p ≤ b then 1 else (-p - b)⁻¹ * 2 ^ (-p - b)) *
            lifespanWeightE p 0 b R T) :=
          mul_le_mul_of_nonneg_left htail_bound hKab.le
      _ = _ := by ring
  · rw [ite_eq_left ha_pos]
    have hint_a := integral_one_add_two_mul_sub_rpow_of_one_lt_sharp (q := 1 + a)
      (by linarith) htx_le huA
    have huA_eq : 1 + 2 * (t - x) - (t - x) = 1 + t - x := by ring
    have hexp1 : 1 + a - 1 = a := by ring
    have hexp2 : 1 - (1 + a) = -a := by ring
    rw [huA_eq, hexp1, hexp2] at hint_a
    have hpow_comb : (1 + t - x) ^ (1 + a) *
        ((1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b))) *
        (1 + t - x) ^ (-a) = (1 + t - x) ^ (-(p * (1 + a) + b)) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
        ← Real.rpow_add (by linarith)]
      congr 2
      ring
    have htail_bound : (1 + t - x) ^ (-(p * (1 + a) + b)) ≤
        max 1 (2 ^ (-p * (1 + a) - b)) * lifespanWeightE p a b R T := by
      rcases le_or_gt 0 (p * (1 + a) + b) with hab | hab
      · have hle1 : (1 + t - x) ^ (-(p * (1 + a) + b)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        exact (hle1.trans (le_mul_of_one_le_right zero_le_one hE)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hle_2T : 1 + t - x ≤ 2 * (T + 2 * R) := by linarith
        have hexp_pos : 0 < -p * (1 + a) - b := by linarith
        have h1 : (1 + t - x) ^ (-(p * (1 + a) + b)) ≤
            (2 * (T + 2 * R)) ^ (-p * (1 + a) - b) := by
          have hexp_eq : -(p * (1 + a) + b) = -p * (1 + a) - b := by ring
          rw [hexp_eq]
          exact Real.rpow_le_rpow (by linarith) hle_2T hexp_pos.le
        rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
        have hEab := rpow_sub_le_lifespanWeightE (a := a) hp hR hT hab.le
        exact (h1.trans (mul_le_mul_of_nonneg_left hEab (by positivity))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hcoeff_nonneg : 0 ≤ Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) :=
      mul_nonneg (mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _)
    calc
      charNormWeight R a x t *
          ∫ s in (t - x)..t,
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s
        ≤ (1 + t - x) ^ (1 + a) *
            (Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) *
              ∫ s in (t - x)..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))) := by
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by linarith) _)
      _ ≤ (1 + t - x) ^ (1 + a) *
            (Kab * (1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b)) *
              ((2 * a)⁻¹ * (1 + t - x) ^ (-a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_a hcoeff_nonneg)
            (Real.rpow_nonneg (by linarith) _)
      _ = Kab * (2 * a)⁻¹ *
            ((1 + t - x) ^ (1 + a) *
              ((1 + t - x) ^ (-p * (1 + a)) * (1 + t - x) ^ (-(1 + b))) *
              (1 + t - x) ^ (-a)) := by ring
      _ = Kab * (2 * a)⁻¹ * (1 + t - x) ^ (-(p * (1 + a) + b)) := by rw [hpow_comb]
      _ ≤ Kab * (2 * a)⁻¹ * (max 1 (2 ^ (-p * (1 + a) - b)) * lifespanWeightE p a b R T) :=
          mul_le_mul_of_nonneg_left htail_bound (by positivity)
      _ = _ := by
          rw [show Kab = 2 ^ |1 + a| * 3 ^ |1 + b| from rfl]
          ring

private lemma cone_weight_mul_Iminus_tail_of_lt_neg_one {p a b R T x t : ℝ}
  (ha1 : a < -1) (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
  (htT : t ≤ T) (hx : 0 ≤ x) (hcone : R < t - x) :
  charNormWeight R a x t *
      ∫ s in (t - x)..t,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s ≤
      (2 ^ |1 + a| * 3 ^ |1 + b|) *
        (if 0 < a then (2 * a)⁻¹ * max 1 (2 ^ (-p * (1 + a) - b))
         else if a = 0 then
           2⁻¹ * (if -p ≤ b then 1 else (-p - b)⁻¹ * 2 ^ (-p - b))
         else if -1 < a then
           (2 * (-a))⁻¹ * max (2 ^ (-a)) (max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)))
         else if a = -1 then 2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b)))
         else 2⁻¹ * max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b))) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have htx_le : t - x ≤ t := by linarith
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  have hKab : 0 < Kab := by positivity
  have hint_full := intervalIntegrable_Iminus (R := R) (a := a) (b := b) (p := p) (x := x)
    (t := t) hp0 hR (by linarith)
  have hint_tail := intervalIntegrable_split_right hint_full (by linarith) htx_le
  have hnot0 : ¬ (0 < a) := by linarith
  have hne0 : a ≠ 0 := by linarith
  have hnot_gt1 : ¬ (-1 < a) := by linarith
  have hne_m1 : a ≠ -1 := by linarith
  rw [ite_eq_right hnot0, ite_eq_right hne0, ite_eq_right hnot_gt1, ite_eq_right hne_m1]
  have hw_eq : charNormWeight R a x t = (1 + t + x) ^ (1 + a) := by
    rw [charNormWeight_def]; simp only [abs_of_nonneg hx, ite_eq_left hcone, ite_eq_left ha1]
  have hint_rhs : IntervalIntegrable
      (fun _ : ℝ ↦ Kab * (1 + t - x) ^ (-(1 + b)) *
        (1 + t + x) ^ (-(p + 1) * (1 + a))) volume (t - x) t :=
    intervalIntegrable_const
  have hmono :
        ∫ s in (t - x)..t,
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
          x * (Kab * (1 + t - x) ^ (-(1 + b)) * (1 + t + x) ^ (-(p + 1) * (1 + a))) := by
      refine (integral_mono_on_Ioc htx_le hint_tail hint_rhs fun s hs ↦ ?_).trans_eq ?_
      · rcases hs with ⟨hs1, hst⟩
        have hs0 : 0 ≤ s := by linarith
        have hy_nonneg : 0 ≤ x - t + s := by linarith
        have habs_y : |x - t + s| = x - t + s := abs_of_nonneg hy_nonneg
        have hsum_y : s + |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
        have hdiff_y : s - |x - t + s| = t - x := by rw [habs_y]; ring
        have hcone_y : R < s - |x - t + s| := by rw [hdiff_y]; exact hcone
        have hcond : |x - t + s| ≤ s + R := by rw [habs_y]; linarith
        have hw_s : (charNormWeight R a (x - t + s) s) ^ (-p) =
            (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) := by
          rw [charNormWeight_rpow_neg_of_cone hR hcone_y, ite_eq_left ha1,
            add_assoc 1 s _, hsum_y, ← add_sub_assoc]
        rw [ite_eq_left hcond, hw_s]
        have hK := charKernel_upper a b (x - t + s) s hs0
        have heq_abs : abs (s - |x - t + s|) = t - x := by
          rw [hdiff_y, abs_of_nonneg (by linarith)]
        rw [add_assoc 1 s _, hsum_y, heq_abs,
          show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl,
          ← add_sub_assoc 1 (2 * s) (t - x), ← add_sub_assoc 1 t x] at hK
        have h2s_pos : 0 < 1 + 2 * s - (t - x) := by linarith
        have hpow_le : (1 + 2 * s - (t - x)) ^ (-(p + 1) * (1 + a)) ≤
            (1 + t + x) ^ (-(p + 1) * (1 + a)) :=
          Real.rpow_le_rpow h2s_pos.le (by linarith) (by nlinarith)
        calc
          (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) * charKernel a b (x - t + s) s
            ≤ (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
                (Kab * ((1 + 2 * s - (t - x)) ^ (-(1 + a)) * (1 + t - x) ^ (-(1 + b)))) :=
              mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg h2s_pos.le _)
          _ = Kab * (1 + t - x) ^ (-(1 + b)) *
                ((1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
                  (1 + 2 * s - (t - x)) ^ (-(1 + a))) := by ring
          _ = Kab * (1 + t - x) ^ (-(1 + b)) *
                (1 + 2 * s - (t - x)) ^ (-(p + 1) * (1 + a)) := by
              rw [← Real.rpow_add h2s_pos]
              congr 2
              ring
          _ ≤ Kab * (1 + t - x) ^ (-(1 + b)) * (1 + t + x) ^ (-(p + 1) * (1 + a)) :=
              mul_le_mul_of_nonneg_left hpow_le
                (mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _))
      · simp [smul_eq_mul]
        ring
  have hx_le_half : x ≤ 2⁻¹ * (1 + t + x) := by linarith
  have hap : 0 < -a * p := mul_pos (by linarith) hp0
  have htail_bound : 2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t - x) ^ (-(1 + b)) ≤
      2⁻¹ * max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)) * lifespanWeightE p a b R T := by
    rcases le_or_gt 0 (1 + b) with hb1 | hb1
    · have hle1 : (1 + t - x) ^ (-(1 + b)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have h1 : (1 + t + x) ^ (-p * (1 + a) + 1) ≤ (1 + t + x) ^ (-a * p) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      have h2 : (1 + t + x) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hap.le
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
      have hEa := rpow_neg_mul_le_lifespanWeightE (a := a) (b := b) (by linarith) hp hR hT
      calc
        2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t - x) ^ (-(1 + b))
          ≤ (2⁻¹ * (1 + t + x) ^ (-a * p)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hle1
              (Real.rpow_nonneg (by linarith) _)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
        _ ≤ 2⁻¹ * (2 ^ (-a * p) * lifespanWeightE p a b R T) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left hEa (by positivity))) (by norm_num)
        _ = 2⁻¹ * 2 ^ (-a * p) * lifespanWeightE p a b R T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
            (lifespanWeightE_pos hp hR hT).le
    · have h1 : (1 + t - x) ^ (-(1 + b)) ≤ (1 + t + x) ^ (-(1 + b)) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hcomb : (1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t + x) ^ (-(1 + b)) =
          (1 + t + x) ^ (-p * (1 + a) - b) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring
      rcases le_or_gt (-p) b with hb | hb
      · have h2 : (1 + t + x) ^ (-p * (1 + a) - b) ≤ (1 + t + x) ^ (-a * p) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h3 : (1 + t + x) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hap.le
        rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
        have hEa := rpow_neg_mul_le_lifespanWeightE (a := a) (b := b) (by linarith) hp hR hT
        calc
          2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t - x) ^ (-(1 + b))
            ≤ 2⁻¹ * ((1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t + x) ^ (-(1 + b))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)) (by norm_num)
          _ = 2⁻¹ * (1 + t + x) ^ (-p * (1 + a) - b) := by rw [hcomb]
          _ ≤ 2⁻¹ * (2 ^ (-a * p) * lifespanWeightE p a b R T) :=
              mul_le_mul_of_nonneg_left
                (h2.trans (h3.trans (mul_le_mul_of_nonneg_left hEa (by positivity)))) (by norm_num)
          _ = 2⁻¹ * 2 ^ (-a * p) * lifespanWeightE p a b R T := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
              (lifespanWeightE_pos hp hR hT).le
      · have hab_neg : p * (1 + a) + b < 0 := by nlinarith
        have h2 : (1 + t + x) ^ (-p * (1 + a) - b) ≤ (2 * (T + 2 * R)) ^ (-p * (1 + a) - b) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
        have hEab := rpow_sub_le_lifespanWeightE (a := a) hp hR hT hab_neg.le
        calc
          2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t - x) ^ (-(1 + b))
            ≤ 2⁻¹ * (1 + t + x) ^ (-p * (1 + a) - b) := by
              rw [mul_assoc, ← hcomb]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)) (by norm_num)
          _ ≤ 2⁻¹ * (2 ^ (-p * (1 + a) - b) * lifespanWeightE p a b R T) :=
              mul_le_mul_of_nonneg_left
                (h2.trans (mul_le_mul_of_nonneg_left hEab (by positivity))) (by norm_num)
          _ = 2⁻¹ * 2 ^ (-p * (1 + a) - b) * lifespanWeightE p a b R T := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
              (lifespanWeightE_pos hp hR hT).le
  have hpow_comb : (1 + t + x) ^ (1 + a) *
      (2⁻¹ * (1 + t + x) * (1 + t + x) ^ (-(p + 1) * (1 + a))) =
      2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) := by
    have h1 : (1 + t + x) * (1 + t + x) ^ (-(p + 1) * (1 + a)) =
        (1 + t + x) ^ (1 - (p + 1) * (1 + a)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 + t + x)]
      rw [← Real.rpow_add (by linarith)]
      congr 1
      ring
    calc
      (1 + t + x) ^ (1 + a) *
          (2⁻¹ * (1 + t + x) * (1 + t + x) ^ (-(p + 1) * (1 + a)))
        = 2⁻¹ * ((1 + t + x) ^ (1 + a) *
            ((1 + t + x) * (1 + t + x) ^ (-(p + 1) * (1 + a)))) := by ring
      _ = 2⁻¹ * ((1 + t + x) ^ (1 + a) * (1 + t + x) ^ (1 - (p + 1) * (1 + a))) := by rw [h1]
      _ = 2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) := by
          rw [← Real.rpow_add (by linarith)]
          congr 2
          ring
  have htail_nonneg : 0 ≤ Kab * (1 + t - x) ^ (-(1 + b)) * (1 + t + x) ^ (-(p + 1) * (1 + a)) :=
    mul_nonneg (mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (by linarith) _)
  calc
    charNormWeight R a x t *
        ∫ s in (t - x)..t,
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s
      ≤ (1 + t + x) ^ (1 + a) *
          (x * (Kab * (1 + t - x) ^ (-(1 + b)) * (1 + t + x) ^ (-(p + 1) * (1 + a)))) := by
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by linarith) _)
    _ ≤ (1 + t + x) ^ (1 + a) *
          ((2⁻¹ * (1 + t + x)) *
            (Kab * (1 + t - x) ^ (-(1 + b)) * (1 + t + x) ^ (-(p + 1) * (1 + a)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_le_half htail_nonneg)
          (Real.rpow_nonneg (by linarith) _)
    _ = Kab * ((1 + t + x) ^ (1 + a) *
          (2⁻¹ * (1 + t + x) * (1 + t + x) ^ (-(p + 1) * (1 + a)))) *
          (1 + t - x) ^ (-(1 + b)) := by ring
    _ = Kab * (2⁻¹ * (1 + t + x) ^ (-p * (1 + a) + 1) * (1 + t - x) ^ (-(1 + b))) := by
        rw [hpow_comb]; ring
    _ ≤ Kab * (2⁻¹ * max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)) * lifespanWeightE p a b R T) :=
        mul_le_mul_of_nonneg_left htail_bound hKab.le
    _ = _ := by
        rw [show Kab = 2 ^ |1 + a| * 3 ^ |1 + b| from rfl]
        ring

private lemma cone_weight_mul_Iminus_tail_le {p a b R T x t : ℝ}
  (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
  (htT : t ≤ T) (hx : 0 ≤ x) (hcone : R < t - x) :
  charNormWeight R a x t *
      ∫ s in (t - x)..t,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s ≤
      (2 ^ |1 + a| * 3 ^ |1 + b|) *
        (if 0 < a then (2 * a)⁻¹ * max 1 (2 ^ (-p * (1 + a) - b))
         else if a = 0 then
           2⁻¹ * (if -p ≤ b then 1 else (-p - b)⁻¹ * 2 ^ (-p - b))
         else if -1 < a then
           (2 * (-a))⁻¹ * max (2 ^ (-a)) (max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)))
         else if a = -1 then 2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b)))
         else 2⁻¹ * max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b))) *
        lifespanWeightE p a b R T := by
  by_cases ha1 : -1 ≤ a
  · exact cone_weight_mul_Iminus_tail_of_ge_neg_one ha1 hp hR hT htT hx hcone
  · exact cone_weight_mul_Iminus_tail_of_lt_neg_one (not_le.mp ha1) hp hR hT htT hx hcone

/-- Weighted `L^∞` estimate `w(x, t) * I_-(x, t) ≤ C * E_{a,b}(T)` for `0 ≤ x ≤ t + R` and
`0 ≤ t ≤ T` (`arXiv:2211.12295`, Section 4). -/
theorem charNormWeight_mul_Iminus_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T x t : ℝ}, 0 ≤ T → 0 ≤ x → 0 ≤ t → t ≤ T → x ≤ t + R →
        charNormWeight R a x t * Iminus R a b p x t ≤ C * lifespanWeightE p a b R T := by
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Kb : ℝ := max 1 ((1 + R) ^ (-(1 + b)))
  let Cb : ℝ := R * Kb
  let CstripL : ℝ :=
    Kab * Cb * (max 1 (Real.log 2)⁻¹ *
      max 1 (max (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))
        (2 ^ (-a * p))))
  let CstripR : ℝ :=
    Kab * Kb *
      (if 0 < a then (2 * a)⁻¹
       else if a = 0 then
         2⁻¹ * (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))
       else (if -1 < a then (2 * (-a))⁻¹ else 1) * 2 ^ (-a * p))
  let CconeStrip : ℝ :=
    max (max 1 (Real.log 2)⁻¹)
      (max (max 1 (Real.log 2)⁻¹ *
          (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)))
        (max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p))) * (Kab * Cb)
  let CconeMid : ℝ :=
    Kab *
      (if -1 ≤ a then
        if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
        else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
        else (2 * (-p * (1 + a) - b))⁻¹
       else
        if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
        else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
        else (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b))
  let CconeTail : ℝ :=
    Kab *
      (if 0 < a then (2 * a)⁻¹ * max 1 (2 ^ (-p * (1 + a) - b))
       else if a = 0 then
         2⁻¹ * (if -p ≤ b then 1 else (-p - b)⁻¹ * 2 ^ (-p - b))
       else if -1 < a then
         (2 * (-a))⁻¹ * max (2 ^ (-a)) (max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)))
       else if a = -1 then 2⁻¹ * max 1 (max (2 ^ p) (2 ^ (-b)))
       else 2⁻¹ * max (2 ^ (-a * p)) (2 ^ (-p * (1 + a) - b)))
  refine ⟨max (CstripL + CstripR) (CconeStrip + CconeMid + CconeTail), ?_, ?_⟩
  · have hKab : 0 < Kab := by positivity
    have hKb : 0 < Kb := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hCb : 0 < Cb := mul_pos (by linarith) hKb
    have hCsL : 0 < CstripL := by positivity
    have hCsR : 0 < CstripR := by
      dsimp [CstripR]
      refine mul_pos (mul_pos hKab hKb) ?_
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
        rw [ite_eq_right hnot0, ite_eq_right ha_neg.ne]
        refine mul_pos ?_ (by positivity)
        split_ifs with ha1
        · exact inv_pos.mpr (by linarith)
        · exact zero_lt_one
      · simp only [lt_irrefl, ↓reduceIte]
        refine mul_pos (by norm_num) ?_
        split_ifs with hb_le
        · positivity
        · have hpb : 0 < -p - b := by linarith
          positivity
      · rw [ite_eq_left ha_pos]
        positivity
    exact lt_of_lt_of_le (add_pos hCsL hCsR) (le_max_left _ _)
  · intro T x t hT hx ht htT hxR
    have hp0 : 0 < p := by linarith
    have hw_nonneg : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
    have hE_nonneg : 0 ≤ lifespanWeightE p a b R T := (lifespanWeightE_pos hp hR hT).le
    have hint_full := intervalIntegrable_Iminus (R := R) (a := a) (b := b) (p := p) (x := x)
      (t := t) hp0 hR ht
    rw [Iminus_def]
    rcases le_or_gt (t - x) R with htxR | hcone
    · -- Case 1: t - x ≤ R
      set A : ℝ := max 0 (t - x)
      have hA0 : 0 ≤ A := le_max_left _ _
      have hAt : A ≤ t := max_le ht (by linarith)
      have hint1 := intervalIntegrable_split_left hint_full hA0 hAt
      have hint2 := intervalIntegrable_split_right hint_full hA0 hAt
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add]
      have hL :
          charNormWeight R a x t *
              ∫ s in (0 : ℝ)..A,
                (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                  charKernel a b (x - t + s) s ≤
            CstripL * lifespanWeightE p a b R T :=
        strip_weight_mul_Iminus_left_le (a := a) (b := b) hp hR hT ht htT hx hxR htxR
      have hR' := strip_weight_mul_Iminus_right_le (a := a) (b := b) hp hR hT ht htT hx hxR htxR
      refine (add_le_add hL hR').trans ?_
      have hring : CstripL * lifespanWeightE p a b R T + CstripR * lifespanWeightE p a b R T =
          (CstripL + CstripR) * lifespanWeightE p a b R T := by ring
      rw [hring]
      exact mul_le_mul_of_nonneg_right
        (le_max_left (CstripL + CstripR) (CconeStrip + CconeMid + CconeTail)) hE_nonneg
    · -- Case 2: R < t - x
      set c₁ : ℝ := (t - x - R) / 2
      set c₂ : ℝ := (t - x + R) / 2
      have hc₁0 : 0 ≤ c₁ := by dsimp [c₁]; linarith
      have hc₁₂ : c₁ ≤ c₂ := by dsimp [c₁, c₂]; linarith
      have hc₂_tx : c₂ ≤ t - x := by dsimp [c₂]; linarith
      have htx_t : t - x ≤ t := by linarith
      have hint_0_c₁ := intervalIntegrable_split_left hint_full hc₁0
        (hc₁₂.trans (hc₂_tx.trans htx_t))
      have hint_c₁_t := intervalIntegrable_split_right hint_full hc₁0
        (hc₁₂.trans (hc₂_tx.trans htx_t))
      have hint_c₁_c₂ := intervalIntegrable_split_left hint_c₁_t hc₁₂ (hc₂_tx.trans htx_t)
      have hint_c₂_t := intervalIntegrable_split_right hint_c₁_t hc₁₂ (hc₂_tx.trans htx_t)
      have hint_c₂_tx := intervalIntegrable_split_left hint_c₂_t hc₂_tx htx_t
      have hint_tx_t := intervalIntegrable_split_right hint_c₂_t hc₂_tx htx_t
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_c₁ hint_c₁_t,
        ← intervalIntegral.integral_add_adjacent_intervals hint_c₁_c₂ hint_c₂_t,
        ← intervalIntegral.integral_add_adjacent_intervals hint_c₂_tx hint_tx_t]
      have hzero :
          ∫ s in (0 : ℝ)..c₁,
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s = 0 := by
        refine integral_eq_zero_of_eq_zero_on_Ico hc₁0 fun s hs ↦ ?_
        rw [Set.mem_Ico] at hs
        have hc₁_eq : c₁ = (t - x - R) / 2 := rfl
        have hy_nonpos : x - t + s ≤ 0 := by linarith [hs.2, hc₁_eq]
        have hnot : ¬ (|x - t + s| ≤ s + R) := by
          rw [abs_of_nonpos hy_nonpos]
          linarith [hs.2, hc₁_eq]
        rw [ite_eq_right hnot, zero_mul]
      rw [hzero, zero_add, mul_add, mul_add, ← add_assoc]
      have hstrip := Iminus_strip_left_integral_le (p := p) (b := b) hR (by linarith) hc₁0 hc₁₂
        hc₂_tx le_rfl le_rfl hint_c₁_c₂
      have hcs := cone_weight_mul_strip_rpow_le (a := a) (b := b) hp hR hT ht htT hx hxR
        hcone.le le_rfl (by linarith)
      rw [← add_sub_assoc] at hcs
      have hKab : 0 < Kab := by positivity
      have hCb_nonneg : 0 ≤ Cb := by positivity
      have hpiece1 :
          charNormWeight R a x t *
            ∫ s in c₁..c₂,
              (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                charKernel a b (x - t + s) s ≤
            CconeStrip * lifespanWeightE p a b R T := by
        calc
          charNormWeight R a x t *
              ∫ s in c₁..c₂,
                (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                  charKernel a b (x - t + s) s
            ≤ charNormWeight R a x t *
                ((if 0 < a then 1
                  else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
                  else (t - x + R) ^ (-a * p)) *
                  Kab * (1 + t - x) ^ (-(1 + a)) * Cb) :=
              mul_le_mul_of_nonneg_left hstrip hw_nonneg
          _ = (charNormWeight R a x t * (1 + t - x) ^ (-(1 + a)) *
                (if 0 < a then 1
                 else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
                 else (t - x + R) ^ (-a * p))) * (Kab * Cb) := by ring
          _ ≤ (max (max 1 (Real.log 2)⁻¹)
                  (max (max 1 (Real.log 2)⁻¹ *
                      (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)))
                    (max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p))) *
                lifespanWeightE p a b R T) * (Kab * Cb) :=
              mul_le_mul_of_nonneg_right hcs (mul_nonneg hKab.le hCb_nonneg)
          _ = CconeStrip * lifespanWeightE p a b R T := by dsimp [CconeStrip]; ring
      have hpiece2 :
          charNormWeight R a x t *
            ∫ s in c₂..(t - x),
              (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                charKernel a b (x - t + s) s ≤
            CconeMid * lifespanWeightE p a b R T :=
        cone_weight_mul_Iminus_mid_le (a := a) (b := b) hp hR hT htT hx hcone
      have hpiece3 := cone_weight_mul_Iminus_tail_le (a := a) (b := b) hp hR hT htT hx hcone
      refine (add_le_add (add_le_add hpiece1 hpiece2) hpiece3).trans ?_
      have hring : (CconeStrip * lifespanWeightE p a b R T +
          CconeMid * lifespanWeightE p a b R T) + CconeTail * lifespanWeightE p a b R T =
          (CconeStrip + CconeMid + CconeTail) * lifespanWeightE p a b R T := by ring
      rw [hring]
      exact mul_le_mul_of_nonneg_right
        (le_max_right (CstripL + CstripR) (CconeStrip + CconeMid + CconeTail)) hE_nonneg

/-- Combined weighted `L^∞` estimate `w(x, t) * (I_+(x, t) + I_-(x, t)) ≤ C * E_{a,b}(T)` valid
for all `x : ℝ` and `0 ≤ t ≤ T` with `|x| ≤ t + R` (`arXiv:2211.12295`, Section 4). -/
theorem charNormWeight_mul_Iplus_add_Iminus_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T x t : ℝ}, 0 ≤ T → 0 ≤ t → t ≤ T → |x| ≤ t + R →
        charNormWeight R a x t * (Iplus R a b p x t + Iminus R a b p x t) ≤
          C * lifespanWeightE p a b R T := by
  obtain ⟨Cp, hCp, hplus⟩ := charNormWeight_mul_Iplus_le (a := a) (b := b) hp hR
  obtain ⟨Cm, hCm, hminus⟩ := charNormWeight_mul_Iminus_le (a := a) (b := b) hp hR
  refine ⟨Cp + Cm, add_pos hCp hCm, fun {T x t} hT ht htT hx ↦ ?_⟩
  rcases le_or_gt 0 x with hx0 | hx_neg
  · have hxR : x ≤ t + R := by rwa [abs_of_nonneg hx0] at hx
    rw [mul_add, add_mul]
    exact add_le_add (hplus T x t hT hx0 ht htT hxR) (hminus hT hx0 ht htT hxR)
  · set y : ℝ := -x
    have hy0 : 0 ≤ y := by dsimp [y]; linarith
    have hyR : y ≤ t + R := by
      have habs : |x| = y := abs_of_neg hx_neg
      rwa [habs] at hx
    have hxeq : x = -y := by dsimp [y]; ring
    calc
      charNormWeight R a x t * (Iplus R a b p x t + Iminus R a b p x t)
        = charNormWeight R a (-y) t * (Iplus R a b p (-y) t + Iminus R a b p (-y) t) := by
            rw [hxeq]
      _ = charNormWeight R a y t * (Iminus R a b p y t + Iplus R a b p y t) := by
            simp only [charNormWeight_neg_left, Iplus_neg_left, Iminus_neg_left]
      _ = charNormWeight R a y t * Iminus R a b p y t +
            charNormWeight R a y t * Iplus R a b p y t := by ring
      _ ≤ Cm * lifespanWeightE p a b R T + Cp * lifespanWeightE p a b R T :=
            add_le_add (hminus hT hy0 ht htT hyR) (hplus T y t hT hy0 ht htT hyR)
      _ = (Cp + Cm) * lifespanWeightE p a b R T := by ring

end

end Papers.arxiv_2211_12295

end
