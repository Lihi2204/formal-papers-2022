module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02858.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2210_02858.HemiellipsoidArea
import Papers.arxiv_2210_02858.ParameterIntegrals
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Analytic Continuation for Hemiellipsoid Surface Area (Theorem 6, Case II of `arXiv:2210.02858v1`)

This module proves **Theorem 6, Case II** from Section 3 of Pathan, Qureshi, and
Majid (`arXiv:2210.02858v1`): for $a > b \ge c > 0$ with $a^2 / b^2 > 2$ (equivalently
$|1 - a^2 / b^2| > 1$), the curved surface area of the hemiellipsoid
$x = a\sqrt{1 - y^2/b^2 - z^2/c^2}$ above $x = 0$ is given by the two-term Appell $F_1$
representation
$$\hat{S}_3 = \frac{\pi^2 a^2 c^2}{2b\sqrt{a^2 - b^2}}
  F_1\!\left(\frac{1}{2}; \frac{3}{2}, \frac{1}{2}; 1;
    \frac{b^2 - c^2}{b^2},\, \frac{b^2 - c^2}{b^2 - a^2}\right)
  - \frac{2\pi a^2 b^2 c^2}{3(a^2 - b^2)^2}
  F_1\!\left(2; \frac{3}{2}, \frac{1}{2}; \frac{5}{2};
    \frac{b^2}{b^2 - a^2},\, \frac{b^2 - c^2}{b^2 - a^2}\right).$$

## Main declarations

* `Papers.arxiv_2210_02858.hemiellipsoidAreaX_eq_caseTwo`.

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`, Section 3):
* Theorem 6, Case II,  (derived via Eqs. `\eqref{t12.16}`–`\eqref{t12.18}`):
  `hemiellipsoidAreaX_eq_caseTwo`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology Real

/-! ### 1. Double-Series Reductions of the Polynomial and Complementary Integrals -/

section CaseTwoSeries

private lemma ascPochhammer_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_two (m : ℕ) :
    (ascPochhammer ℝ m).eval (2 : ℝ) = ((m + 1)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 1)]
    push_cast
    ring

private lemma ascPochhammer_eval_add (r : ℝ) (m k : ℕ) :
    (ascPochhammer ℝ m).eval r * (ascPochhammer ℝ k).eval (r + (m : ℝ)) =
      (ascPochhammer ℝ (m + k)).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← Nat.add_assoc, ascPochhammer_succ_eval]
    push_cast
    calc (ascPochhammer ℝ m).eval r * ((ascPochhammer ℝ k).eval (r + (m : ℝ)) *
            (r + (m : ℝ) + (k : ℝ)))
        = ((ascPochhammer ℝ m).eval r * (ascPochhammer ℝ k).eval (r + (m : ℝ))) *
            (r + ((m : ℝ) + (k : ℝ))) := by ring
      _ = (ascPochhammer ℝ (m + k)).eval r * (r + ((m : ℝ) + (k : ℝ))) := by rw [ih]

private lemma ascPochhammer_three_half_add_half (m : ℕ) :
    (ascPochhammer ℝ m).eval (3 / 2 : ℝ) + (ascPochhammer ℝ m).eval (1 / 2 : ℝ) =
      2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    calc (ascPochhammer ℝ m).eval (3 / 2 : ℝ) * (3 / 2 + (m : ℝ)) +
          (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * (1 / 2 + (m : ℝ))
        = (3 / 2 + (m : ℝ)) * ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) +
            (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) -
          (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by ring
      _ = (3 / 2 + (m : ℝ)) * (2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) -
          (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by rw [ih]
      _ = 2 * ((m : ℝ) + 1 + 1) * ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) * (1 / 2 + (m : ℝ))) := by
          ring

private lemma multichoose_eq_ascPochhammer_div (r : ℝ) (n : ℕ) :
    Ring.multichoose r n = (ascPochhammer ℝ n).eval r / (n ! : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff hfac_ne, mul_comm]
  exact h

private lemma integrableOn_rpow_half_mul_one_sub_pow (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ m) (Set.Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.integrableOn_Icc (fun t _ ↦ ?_) |>.mono_set Set.Ioo_subset_Icc_self
  fun_prop

private lemma integral_rpow_half_mul_one_sub_pow_mul_pow (m k : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k =
      (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (m ! : ℝ) /
        (ascPochhammer ℝ (m + k)).eval (5 / 2 : ℝ)) := by
  have hbeta := Real.betaIntegral_eq_gamma_div (a := (k : ℝ) + 3 / 2) (b := (m : ℝ) + 1)
    (by positivity) (by positivity)
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ ((k : ℝ) + 3 / 2 - 1) * (1 - t) ^ (((m : ℝ) + 1) - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k := by
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have ht_pow : t ^ ((k : ℝ) + 3 / 2 - 1) = t ^ (1 / 2 : ℝ) * t ^ k := by
      rw [show (k : ℝ) + 3 / 2 - 1 = (1 / 2 : ℝ) + (k : ℝ) by ring,
        Real.rpow_add ht0, Real.rpow_natCast]
    have h1t_pow : (1 - t) ^ (((m : ℝ) + 1) - 1) = (1 - t) ^ m := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [ht_pow, h1t_pow]
    ring
  rw [hcongr] at hbeta
  rw [hbeta]
  have hG32_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG52_pos : 0 < Real.Gamma (5 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG52_eq : Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
    have h := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
    convert h using 2; norm_num
  have hprod_poch : ∀ (x : ℝ) (n : ℕ),
      ∏ i ∈ Finset.range n, (x + (i : ℝ)) = (ascPochhammer ℝ n).eval x := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]
  have hGk : Real.Gamma ((k : ℝ) + 3 / 2) =
      (ascPochhammer ℝ k).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
    have h := Real.Gamma_add_nat_div (a := 3 / 2) (by norm_num) k
    rw [div_eq_iff hG32_pos.ne', add_comm, hprod_poch] at h
    exact h
  have hGm : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := Real.Gamma_nat_eq_factorial m
  have hGmk : Real.Gamma ((k : ℝ) + 3 / 2 + ((m : ℝ) + 1)) =
      (ascPochhammer ℝ (m + k)).eval (5 / 2 : ℝ) * Real.Gamma (5 / 2 : ℝ) := by
    have h := Real.Gamma_add_nat_div (a := 5 / 2) (by norm_num) (m + k)
    rw [div_eq_iff hG52_pos.ne', hprod_poch] at h
    convert h using 2
    push_cast; ring
  have hpoch_ne : (ascPochhammer ℝ (m + k)).eval (5 / 2 : ℝ) ≠ 0 := by
    have hpos : ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval (5 / 2 : ℝ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [ascPochhammer_succ_eval]; positivity
    exact (hpos (m + k)).ne'
  rw [hGk, hGm, hGmk, hG52_eq]
  field_simp [hG32_pos.ne', hpoch_ne]

private lemma intJ_eq_tsum (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    intJ m δ = (2 / (3 * δ ^ 2)) *
      ∑' k : ℕ, ((ascPochhammer ℝ k).eval ((m : ℝ) + 2) *
        (ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (m ! : ℝ) /
        ((ascPochhammer ℝ (m + k)).eval (5 / 2 : ℝ) * (k ! : ℝ))) *
        (δ⁻¹) ^ m * (-δ⁻¹) ^ k := by
  have hδ0 : 0 < δ := by linarith
  rw [intJ_def]
  let g : ℝ → ℝ := fun t ↦ 1 - t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (-1) (Set.Ioo (0 : ℝ) 1) t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).const_sub (1 : ℝ)).hasDerivWithinAt using 1
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ by
    dsimp [g] at h; linarith
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, g]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hs0, hs1⟩ ↦ ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun s : ℝ ↦ s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2)))
  rw [hg_img] at hchg
  have hsub : ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (1 / 2 : ℝ) * (1 - t) ^ m * (δ + t) ^ (-((m : ℝ) + 2)) := by
    rw [hchg]
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun t _ ↦ ?_
    simp only [g, abs_neg, abs_one, one_smul]
    have h1 : 1 - (1 - t) = t := by ring
    have h2 : δ + 1 - (1 - t) = δ + t := by ring
    rw [h1, h2]
    ring
  rw [hsub]
  let c : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval ((m : ℝ) + 2) / (k ! : ℝ)) * (δ⁻¹) ^ (m + 2) * (-δ⁻¹) ^ k
  let f : ℕ → ℝ → ℝ := fun k t ↦ c k * (t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k)
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun k ↦ f k t) (t ^ (1 / 2 : ℝ) * (1 - t) ^ m * (δ + t) ^ (-((m : ℝ) + 2))) := by
    intro t ht
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have hu : |-t / δ| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_pos hδ0, div_lt_one hδ0]
      linarith
    have h1u : 0 < 1 - (-t / δ) := by linarith [(abs_lt.mp hu).2]
    have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (m : ℝ) + 2) hu
    have hs' := hs.mul_left ((δ⁻¹) ^ (m + 2) * (t ^ (1 / 2 : ℝ) * (1 - t) ^ m))
    have hfn : (fun k : ℕ ↦ ((δ⁻¹) ^ (m + 2) * (t ^ (1 / 2 : ℝ) * (1 - t) ^ m)) *
        (Ring.multichoose ((m : ℝ) + 2) k * (-t / δ) ^ k)) = fun k ↦ f k t := by
      ext k
      rw [multichoose_eq_ascPochhammer_div]
      have hpow : (-t / δ) ^ k = (-δ⁻¹) ^ k * t ^ k := by
        rw [div_eq_mul_inv, neg_mul, ← mul_neg, mul_comm t, mul_pow]
      dsimp [f, c]
      rw [hpow]
      ring
    rw [hfn, one_div ((1 - -t / δ) ^ _), ← Real.rpow_neg h1u.le] at hs'
    have hval : ((δ⁻¹) ^ (m + 2) * (t ^ (1 / 2 : ℝ) * (1 - t) ^ m)) *
        (1 - (-t / δ)) ^ (-((m : ℝ) + 2)) =
        t ^ (1 / 2 : ℝ) * (1 - t) ^ m * (δ + t) ^ (-((m : ℝ) + 2)) := by
      have hδt : δ + t = δ * (1 - (-t / δ)) := by field_simp [hδ0.ne']; ring
      have hδ_pow : (δ⁻¹) ^ (m + 2) = δ ^ (-((m : ℝ) + 2)) := by
        rw [inv_pow, ← Real.rpow_natCast δ (m + 2), ← Real.rpow_neg hδ0.le]
        congr 1; push_cast; ring
      rw [hδt, Real.mul_rpow hδ0.le h1u.le, ← hδ_pow]
      ring
    rwa [hval] at hs'
  have hδinv : |δ⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hδ0)]
    exact inv_lt_one_of_one_lt₀ hδ
  have hs_dom_base := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := (m : ℝ) + 2) hδinv
  let B : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 / 2 : ℝ) * (1 - t) ^ m
  have hdom : Summable (fun k : ℕ ↦ |c k| * B) := by
    have hs_mul := hs_dom_base.mul_left ((δ⁻¹) ^ (m + 2) * B)
    refine ⟨(δ⁻¹) ^ (m + 2) * B * (1 / (1 - δ⁻¹) ^ ((m : ℝ) + 2)), ?_⟩
    convert hs_mul using 1
    ext k
    rw [multichoose_eq_ascPochhammer_div]
    have hc_abs : |c k| = ((ascPochhammer ℝ k).eval ((m : ℝ) + 2) / (k ! : ℝ)) *
        (δ⁻¹) ^ (m + 2) * (δ⁻¹) ^ k := by
      dsimp [c]
      have h1 : 0 ≤ (ascPochhammer ℝ k).eval ((m : ℝ) + 2) / (k ! : ℝ) := by
        have := ascPochhammer_nonneg_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2) k
        positivity
      rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (by positivity),
        abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hδ0)]
    rw [hc_abs]
    ring
  have hf_base : ∀ k : ℕ,
      IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k) (Set.Ioo (0 : ℝ) 1) :=
    fun k ↦ by
      refine (integrableOn_rpow_half_mul_one_sub_pow m).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with t ht
      rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := by linarith
      have hnn : 0 ≤ t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (pow_nonneg h1t m)) (pow_nonneg ht0.le k)
      rw [Real.norm_of_nonneg hnn]
      have htk : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
      calc t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k
          ≤ t ^ (1 / 2 : ℝ) * (1 - t) ^ m * 1 := by gcongr
        _ = t ^ (1 / 2 : ℝ) * (1 - t) ^ m := mul_one _
  have hint_norm_le : ∀ k : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖ ≤ |c k| * B := by
    intro k
    have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖ =
        ∫ t in Set.Ioo (0 : ℝ) 1, |c k| * (t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k) := by
      refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
      rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := by linarith
      have hnn : 0 ≤ t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (pow_nonneg h1t m)) (pow_nonneg ht0.le k)
      dsimp [f]
      rw [abs_mul, abs_of_nonneg hnn]
    rw [hcongr, MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine MeasureTheory.setIntegral_mono_on (hf_base k)
      (integrableOn_rpow_half_mul_one_sub_pow m)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := by linarith
    have htk : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
    calc t ^ (1 / 2 : ℝ) * (1 - t) ^ m * t ^ k
        ≤ t ^ (1 / 2 : ℝ) * (1 - t) ^ m * 1 := by gcongr
      _ = t ^ (1 / 2 : ℝ) * (1 - t) ^ m := mul_one _
  have hint_norm_sum : Summable (fun k : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hint_norm_le hdom
  have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Set.Ioo (0 : ℝ) 1) := fun k ↦
    (hf_base k).const_mul (c k)
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hf_int hint_norm_sum
  have hae : (fun t : ℝ ↦ ∑' k : ℕ, f k t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ m * (δ + t) ^ (-((m : ℝ) + 2))) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with t ht
    exact (hpoint t ht).tsum_eq
  rw [← MeasureTheory.integral_congr_ae hae, ← hsum_int.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp [f, c]
  rw [MeasureTheory.integral_const_mul, integral_rpow_half_mul_one_sub_pow_mul_pow m k]
  have hδ2 : (δ⁻¹) ^ (m + 2) = (1 / δ ^ 2) * (δ⁻¹) ^ m := by
    rw [pow_add, inv_pow]
    ring
  rw [hδ2]
  ring

private def triIdxEquiv : (m : ℕ) × Fin (m + 1) ≃ ℕ × ℕ where
  toFun p := (p.1 - p.2.1, p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.2, Nat.lt_succ_of_le (Nat.le_add_left q.2 q.1)⟩⟩
  left_inv p := by
    rcases p with ⟨m, ⟨k, hk⟩⟩
    have hmk : m - k + k = m := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
    refine Sigma.ext hmk ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hmk)).mpr rfl
  right_inv q := by
    rcases q with ⟨j, k⟩
    exact Prod.ext (Nat.add_sub_cancel j k) rfl

private lemma summable_polyP_mul_coeff {u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ : 1 < δ) :
    Summable (fun m : ℕ ↦
      ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * u ^ m * polyP m δ) := by
  have hδ0 : 0 < δ := by linarith
  have hu_abs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have hud_abs : |-u / δ| < 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg hu0, abs_of_pos hδ0, div_lt_one hδ0]
    linarith
  have hsum_F1 : Summable (fun p : ℕ × ℕ ↦
      Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1 p.1 p.2 *
        u ^ p.1 * (-u / δ) ^ p.2) :=
    (Hypergeometric.hasSum_appellF1 (1 / 2) (3 / 2) (1 / 2) 1
      (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])).summable
  have hsum_sig : Summable (fun p : (m : ℕ) × Fin (m + 1) ↦
      Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1
        (triIdxEquiv p).1 (triIdxEquiv p).2 *
        u ^ (triIdxEquiv p).1 * (-u / δ) ^ (triIdxEquiv p).2) :=
    triIdxEquiv.summable_iff.mpr hsum_F1
  refine hsum_sig.sigma.congr fun m ↦ ?_
  rw [tsum_fintype]
  dsimp only [triIdxEquiv, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1 (m - k) k *
      u ^ (m - k) * (-u / δ) ^ k)]
  rw [polyP_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmk : m - k + k = m := Nat.sub_add_cancel hkle
  simp only [polyCoeff_def, appellF1Coeff_eq_div, hmk, ascPochhammer_eval_one]
  have hupow : u ^ (m - k) * (-u / δ) ^ k = u ^ m * (-δ⁻¹) ^ k := by
    have h1 : (-u / δ) ^ k = u ^ k * (-δ⁻¹) ^ k := by
      rw [div_eq_mul_inv, neg_mul, ← mul_neg, mul_pow]
    rw [h1, ← mul_assoc, ← pow_add, hmk]
  rw [mul_assoc _ (u ^ (m - k)), hupow]
  ring

private lemma tsum_polyP_eq_appellF1 {u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ : 1 < δ) :
    ∑' m : ℕ, ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * u ^ m * polyP m δ =
      Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1 u (-u / δ) := by
  have hδ0 : 0 < δ := by linarith
  have hu_abs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have hud_abs : |-u / δ| < 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg hu0, abs_of_pos hδ0, div_lt_one hδ0]
    linarith
  have hsum_F1 : Summable (fun p : ℕ × ℕ ↦
      Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1 p.1 p.2 *
        u ^ p.1 * (-u / δ) ^ p.2) :=
    (Hypergeometric.hasSum_appellF1 (1 / 2) (3 / 2) (1 / 2) 1
      (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])).summable
  have hsum_sig : Summable (fun p : (m : ℕ) × Fin (m + 1) ↦
      Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1
        (triIdxEquiv p).1 (triIdxEquiv p).2 *
        u ^ (triIdxEquiv p).1 * (-u / δ) ^ (triIdxEquiv p).2) :=
    triIdxEquiv.summable_iff.mpr hsum_F1
  have heq_tri := triIdxEquiv.tsum_eq (fun p : ℕ × ℕ ↦
    Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1 p.1 p.2 *
      u ^ p.1 * (-u / δ) ^ p.2)
  rw [Hypergeometric.appellF1_eq_tsum_prod, ← heq_tri, hsum_sig.tsum_sigma]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype]
  dsimp only [triIdxEquiv, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Hypergeometric.appellF1Coeff (1 / 2) (3 / 2) (1 / 2) 1 (m - k) k *
      u ^ (m - k) * (-u / δ) ^ k)]
  rw [polyP_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmk : m - k + k = m := Nat.sub_add_cancel hkle
  simp only [polyCoeff_def, appellF1Coeff_eq_div, hmk, ascPochhammer_eval_one]
  have hupow : u ^ (m - k) * (-u / δ) ^ k = u ^ m * (-δ⁻¹) ^ k := by
    have h1 : (-u / δ) ^ k = u ^ k * (-δ⁻¹) ^ k := by
      rw [div_eq_mul_inv, neg_mul, ← mul_neg, mul_pow]
    rw [h1, ← mul_assoc, ← pow_add, hmk]
  rw [mul_assoc _ (u ^ (m - k)), hupow]
  ring

private lemma tsum_intJ_eq_appellF1 {u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ : 1 < δ) :
    ∑' m : ℕ, ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * u ^ m *
      (2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ) =
      (4 / (3 * δ ^ 2)) *
        Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2) (-δ⁻¹) (-u / δ) := by
  have hδ0 : 0 < δ := by linarith
  have hdinv_abs : |-δ⁻¹| < 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr hδ0)]
    exact inv_lt_one_of_one_lt₀ hδ
  have hud_abs : |-u / δ| < 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg hu0, abs_of_pos hδ0, div_lt_one hδ0]
    linarith
  have hsum_F1 : Summable (fun p : ℕ × ℕ ↦
      Hypergeometric.appellF1Coeff 2 (3 / 2) (1 / 2) (5 / 2) p.1 p.2 *
        (-δ⁻¹) ^ p.1 * (-u / δ) ^ p.2) :=
    (Hypergeometric.hasSum_appellF1 2 (3 / 2) (1 / 2) (5 / 2)
      (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])).summable
  have hsum_swap : Summable (fun p : ℕ × ℕ ↦
      Hypergeometric.appellF1Coeff 2 (3 / 2) (1 / 2) (5 / 2) p.2 p.1 *
        (-δ⁻¹) ^ p.2 * (-u / δ) ^ p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum_F1
  have heq_swap := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
    Hypergeometric.appellF1Coeff 2 (3 / 2) (1 / 2) (5 / 2) p.1 p.2 *
      (-δ⁻¹) ^ p.1 * (-u / δ) ^ p.2)
  rw [Hypergeometric.appellF1_eq_tsum_prod, ← heq_swap]
  dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hsum_swap.tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [intJ_eq_tsum m hδ]
  simp only [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hm_fac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h2_mk : (ascPochhammer ℝ (k + m)).eval (2 : ℝ) =
      (ascPochhammer ℝ m).eval (2 : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 2) := by
    rw [Nat.add_comm k m, ← ascPochhammer_eval_add (2 : ℝ) m k, add_comm (2 : ℝ) (m : ℝ)]
  have h52_mk : (ascPochhammer ℝ (k + m)).eval (5 / 2 : ℝ) =
      (ascPochhammer ℝ (m + k)).eval (5 / 2 : ℝ) := by rw [Nat.add_comm k m]
  have hpow : u ^ m * ((-1 : ℝ) ^ m * (δ⁻¹) ^ m) = (-u / δ) ^ m := by
    rw [← mul_pow, ← mul_pow, div_eq_mul_inv]
    congr 1; ring
  simp only [appellF1Coeff_eq_div, h2_mk, h52_mk, ascPochhammer_eval_two]
  rw [Nat.factorial_succ, ← hpow]
  push_cast
  field_simp [hm_fac_ne]
  ring

end CaseTwoSeries

/-! ### 2. Theorem 6, Case II -/

section CaseTwoMain

private lemma intJ_le_intJ_zero (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    intJ m δ ≤ intJ 0 δ := by
  rw [intJ_def, intJ_def]
  have hJ0_int : IntegrableOn (fun s : ℝ ↦
      s ^ (0 : ℕ) * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-(((0 : ℕ) : ℝ) + 2)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    have hden : 1 ≤ δ + 1 - s := by linarith
    have hnn : 0 ≤ s ^ (0 : ℕ) * (1 - s) ^ (1 / 2 : ℝ) *
        (δ + 1 - s) ^ (-(((0 : ℕ) : ℝ) + 2)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hp1 : (1 - s) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h1s (by linarith) (by norm_num)
    have hp2 : (δ + 1 - s) ^ (-(((0 : ℕ) : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hden (by norm_num)
    simp only [pow_zero, one_mul]
    calc (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-(((0 : ℕ) : ℝ) + 2))
        ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have hJm_int : IntegrableOn (fun s : ℝ ↦
      s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    have hden : 1 ≤ δ + 1 - s := by linarith
    have hnn : 0 ≤ s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2)) := by
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hps : s ^ m ≤ 1 := pow_le_one₀ hs0.le hs1.le
    have hp1 : (1 - s) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h1s (by linarith) (by norm_num)
    have hp2 : (δ + 1 - s) ^ (-((m : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hden (by linarith)
    calc s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2))
        ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  refine MeasureTheory.setIntegral_mono_on hJm_int hJ0_int
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
  rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
  have h1s : 0 ≤ 1 - s := by linarith
  have hden : 1 ≤ δ + 1 - s := by linarith
  have hp1 : s ^ m ≤ s ^ 0 := pow_le_pow_of_le_one hs0.le hs1.le (Nat.zero_le m)
  have hp2 : (δ + 1 - s) ^ (-((m : ℝ) + 2)) ≤ (δ + 1 - s) ^ (-(((0 : ℕ) : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hden (by push_cast; linarith)
  have hnn2 : 0 ≤ (δ + 1 - s) ^ (-((m : ℝ) + 2)) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg h1s _)) hp2 hnn2
    (by positivity)

/-- **Theorem 6, Case II** ( of `arXiv:2210.02858v1`): for `a > b ≥ c > 0` with
`a² / b² > 2` (equivalently `|1 - a² / b²| > 1`), the exact curved surface area of the
hemiellipsoid `x = a √(1 - y²/b² - z²/c²)` above `x = 0` is given by `ellipsoidAreaFormS3 a b c`.
-/
theorem hemiellipsoidAreaX_eq_caseTwo {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b < a)
    (hgt : 2 < a ^ 2 / b ^ 2) :
    hemiellipsoidAreaX a b c = ellipsoidAreaFormS3 a b c := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have ha : 0 < a := lt_trans hb hba
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have ha2_sub_b2 : b ^ 2 < a ^ 2 := by nlinarith
  have hab_diff : 0 < a ^ 2 - b ^ 2 := sub_pos.mpr ha2_sub_b2
  let δ : ℝ := (a ^ 2 - b ^ 2) / b ^ 2
  let u : ℝ := (b ^ 2 - c ^ 2) / b ^ 2
  have hδ : 1 < δ := by
    dsimp [δ]
    rw [sub_div, div_self hb2.ne']
    linarith
  have hδ0 : 0 < δ := by linarith
  have hu0 : 0 ≤ u := by
    dsimp [u]
    refine div_nonneg ?_ hb2.le
    nlinarith
  have hu1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one hb2]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    linarith
  have hu_abs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have hsingle := hemiellipsoidGraphArea_eq_single_integral hb hc ha
  change hemiellipsoidAreaX a b c = _ at hsingle
  rw [hsingle]
  let w : ℝ → ℝ := fun s ↦ u * (1 - s) / (1 + δ * s)
  have hw_bounds : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w s ∧ w s ≤ u := by
    intro s hs
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have hden : 1 ≤ 1 + δ * s := by nlinarith
    have hden_pos : 0 < 1 + δ * s := by linarith
    refine ⟨div_nonneg (mul_nonneg hu0 h1s.le) hden_pos.le, ?_⟩
    dsimp [w]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hint_congr : ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ (-(1 / 2 : ℝ)) * (b ^ 2 * (1 - s) + c ^ 2 * (1 - s) + 2 * a ^ 2 * s) /
        ((b ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ) *
         (c ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ)) =
      (1 / b ^ 4) * ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
          ((2 - w s) * (1 - w s) ^ (-(3 / 2 : ℝ))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    rcases hw_bounds s hs with ⟨hw0, hwu⟩
    have h1w : 0 < 1 - w s := by linarith
    have hden : 0 < 1 + δ * s := by nlinarith
    have hba_eq : b ^ 2 * (1 - s) + a ^ 2 * s = b ^ 2 * (1 + δ * s) := by
      dsimp [δ]; field_simp [hb2.ne']; ring
    have hca_eq : c ^ 2 * (1 - s) + a ^ 2 * s = b ^ 2 * (1 + δ * s) * (1 - w s) := by
      dsimp [δ, u, w]; field_simp [hb2.ne', hden.ne']; ring
    have hnum_eq : b ^ 2 * (1 - s) + c ^ 2 * (1 - s) + 2 * a ^ 2 * s =
        b ^ 2 * (1 + δ * s) * (2 - w s) := by
      dsimp [δ, u, w]; field_simp [hb2.ne', hden.ne']; ring
    have hb3 : (b ^ 2) ^ (3 / 2 : ℝ) = b ^ 3 := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le,
        show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hden1 : (b ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ) =
        b ^ 3 * (1 + δ * s) ^ (3 / 2 : ℝ) := by
      rw [hba_eq, Real.mul_rpow hb2.le hden.le, hb3]
    have hden2 : (c ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ) =
        b ^ 3 * (1 + δ * s) ^ (3 / 2 : ℝ) * (1 - w s) ^ (3 / 2 : ℝ) := by
      rw [hca_eq, Real.mul_rpow (mul_nonneg hb2.le hden.le) h1w.le,
        Real.mul_rpow hb2.le hden.le, hb3]
    have hden_rpow : (1 + δ * s) ^ (3 / 2 : ℝ) * (1 + δ * s) ^ (3 / 2 : ℝ) =
        (1 + δ * s) ^ 3 := by
      rw [← Real.rpow_add hden,
        show (3 / 2 : ℝ) + (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hden_neg2 : (1 + δ * s) ^ (-2 : ℝ) = ((1 + δ * s) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden.le, Real.rpow_natCast]
    have h1w_neg : (1 - w s) ^ (-(3 / 2 : ℝ)) = ((1 - w s) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg h1w.le (3 / 2 : ℝ)
    rw [hnum_eq, hden1, hden2, hden_neg2, h1w_neg]
    calc s ^ (-(1 / 2 : ℝ)) * (b ^ 2 * (1 + δ * s) * (2 - w s)) /
          (b ^ 3 * (1 + δ * s) ^ (3 / 2 : ℝ) *
            (b ^ 3 * (1 + δ * s) ^ (3 / 2 : ℝ) * (1 - w s) ^ (3 / 2 : ℝ)))
        = s ^ (-(1 / 2 : ℝ)) * (b ^ 2 * (1 + δ * s) * (2 - w s)) /
            (b ^ 6 * ((1 + δ * s) ^ (3 / 2 : ℝ) * (1 + δ * s) ^ (3 / 2 : ℝ)) *
              (1 - w s) ^ (3 / 2 : ℝ)) := by ring
      _ = s ^ (-(1 / 2 : ℝ)) * (b ^ 2 * (1 + δ * s) * (2 - w s)) /
            (b ^ 6 * (1 + δ * s) ^ 3 * (1 - w s) ^ (3 / 2 : ℝ)) := by rw [hden_rpow]
      _ = 1 / b ^ 4 * (s ^ (-(1 / 2 : ℝ)) * ((1 + δ * s) ^ 2)⁻¹ *
            ((2 - w s) * ((1 - w s) ^ (3 / 2 : ℝ))⁻¹)) := by
          field_simp [hb.ne', hden.ne', (Real.rpow_pos_of_pos h1w _).ne']
  rw [hint_congr]
  let c_m : ℕ → ℝ := fun m ↦ ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * u ^ m
  let g_m : ℕ → ℝ → ℝ := fun m s ↦
    c_m m * (2 * ((m : ℝ) + 1) *
      (s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2))))
  have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun m ↦ g_m m s)
        (s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
          ((2 - w s) * (1 - w s) ^ (-(3 / 2 : ℝ)))) := by
    intro s hs
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    rcases hw_bounds s hs with ⟨hw0, hwu⟩
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have hden : 0 < 1 + δ * s := by nlinarith
    have hw_abs : |w s| < 1 := by rw [abs_of_nonneg hw0]; linarith
    have h1w : 0 < 1 - w s := by linarith
    have hs1_sum := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := (3 / 2 : ℝ)) hw_abs
    have hs2_sum := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := (1 / 2 : ℝ)) hw_abs
    have hadd := hs1_sum.add hs2_sum
    have hmul := hadd.mul_left (s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ))
    have hval : s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
        (1 / (1 - w s) ^ (3 / 2 : ℝ) + 1 / (1 - w s) ^ (1 / 2 : ℝ)) =
        s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
          ((2 - w s) * (1 - w s) ^ (-(3 / 2 : ℝ))) := by
      have h1 : 1 / (1 - w s) ^ (3 / 2 : ℝ) = (1 - w s) ^ (-(3 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg h1w.le]
      have h2 : 1 / (1 - w s) ^ (1 / 2 : ℝ) = (1 - w s) * (1 - w s) ^ (-(3 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg h1w.le,
          show (-(1 / 2 : ℝ)) = 1 + -(3 / 2 : ℝ) by ring, Real.rpow_add h1w, Real.rpow_one]
      rw [h1, h2]
      ring
    rw [hval] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    rw [multichoose_eq_ascPochhammer_div, multichoose_eq_ascPochhammer_div]
    have hw_pow : (w s) ^ m = u ^ m * (1 - s) ^ m * (1 + δ * s) ^ (-(m : ℝ)) := by
      dsimp [w]
      rw [div_pow, mul_pow, div_eq_mul_inv, ← Real.rpow_natCast (1 + δ * s) m,
        ← Real.rpow_neg hden.le]
    have hden_rpow : (1 + δ * s) ^ (-2 : ℝ) * (1 + δ * s) ^ (-(m : ℝ)) =
        (1 + δ * s) ^ (-((m : ℝ) + 2)) := by
      rw [← Real.rpow_add hden]
      congr 1; ring
    dsimp [g_m, c_m]
    symm
    calc s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
          ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) / (m ! : ℝ) * (w s) ^ m +
            (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) * (w s) ^ m)
        = s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
            (((ascPochhammer ℝ m).eval (3 / 2 : ℝ) + (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) /
              (m ! : ℝ) * (w s) ^ m) := by ring
      _ = s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
            ((2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) /
              (m ! : ℝ) * (u ^ m * (1 - s) ^ m * (1 + δ * s) ^ (-(m : ℝ)))) := by
          rw [ascPochhammer_three_half_add_half, hw_pow]
      _ = ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * u ^ m *
            (2 * ((m : ℝ) + 1) *
              (s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2)))) := by
          rw [← hden_rpow]; ring
  have hint_norm_eq : ∀ m : ℕ,
      ∫ s in Set.Ioo (0 : ℝ) 1, ‖g_m m s‖ = c_m m * (2 * ((m : ℝ) + 1) * intI m δ) := by
    intro m
    have hcm0 : 0 ≤ c_m m := by
      dsimp [c_m]
      have := ascPochhammer_nonneg_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
      positivity
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, ‖g_m m s‖ =
        ∫ s in Set.Ioo (0 : ℝ) 1, g_m m s := by
      refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
      rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
      have h1s : 0 ≤ 1 - s := by linarith
      have hden : 0 < 1 + δ * s := by nlinarith
      dsimp [g_m]
      rw [abs_of_nonneg (by positivity)]
    rw [hcongr]
    dsimp [g_m]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, intI_def]
  have hI_le : ∀ m : ℕ, intI m δ ≤ intI 0 δ := by
    intro m
    rw [intI_def, intI_def]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_intI_integrand m hδ0)
      (integrableOn_intI_integrand 0 hδ0)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    have hden : 1 ≤ 1 + δ * s := by nlinarith
    have hden_pos : 0 < 1 + δ * s := by linarith
    have hp1 : (1 - s) ^ m ≤ (1 - s) ^ 0 := pow_le_pow_of_le_one h1s (by linarith) (Nat.zero_le m)
    have hp2 : (1 + δ * s) ^ (-((m : ℝ) + 2)) ≤ (1 + δ * s) ^ (-(((0 : ℕ) : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le hden (by push_cast; linarith)
    have hnn2 : 0 ≤ (1 + δ * s) ^ (-((m : ℝ) + 2)) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg hs0.le _)) hp2 hnn2
      (by positivity)
  have hint_norm_sum : Summable (fun m : ℕ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, ‖g_m m s‖) := by
    have hs1 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (3 / 2 : ℝ)) hu_abs
    have hs2 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hu_abs
    have hdom : Summable (fun m : ℕ ↦ c_m m * (2 * ((m : ℝ) + 1) * intI 0 δ)) := by
      refine ⟨intI 0 δ * (1 / (1 - u) ^ (3 / 2 : ℝ) + 1 / (1 - u) ^ (1 / 2 : ℝ)),
        (hs1.add hs2).mul_left (intI 0 δ) |>.congr_fun fun m ↦ ?_⟩
      rw [multichoose_eq_ascPochhammer_div, multichoose_eq_ascPochhammer_div]
      dsimp [c_m]
      calc (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) * u ^ m *
            (2 * ((m : ℝ) + 1) * intI 0 δ)
          = intI 0 δ * ((2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) /
              (m ! : ℝ) * u ^ m) := by ring
        _ = intI 0 δ * (((ascPochhammer ℝ m).eval (3 / 2 : ℝ) +
              (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) / (m ! : ℝ) * u ^ m) := by
            rw [ascPochhammer_three_half_add_half]
        _ = intI 0 δ * ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) / (m ! : ℝ) * u ^ m +
              (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) * u ^ m) := by ring
    refine Summable.of_nonneg_of_le
      (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hdom
    rw [hint_norm_eq m]
    have hcm0 : 0 ≤ c_m m := by
      dsimp [c_m]
      have := ascPochhammer_nonneg_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
      positivity
    gcongr
    exact hI_le m
  have hg_int : ∀ m : ℕ, IntegrableOn (g_m m) (Set.Ioo (0 : ℝ) 1) := fun m ↦ by
    dsimp [g_m]
    exact ((integrableOn_intI_integrand m hδ0).const_mul _).const_mul _
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hg_int hint_norm_sum
  have hae : (fun s : ℝ ↦ ∑' m : ℕ, g_m m s) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * (1 + δ * s) ^ (-2 : ℝ) *
        ((2 - w s) * (1 - w s) ^ (-(3 / 2 : ℝ)))) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s ht
    exact (hpoint s ht).tsum_eq
  rw [← MeasureTheory.integral_congr_ae hae, ← hsum_int.tsum_eq]
  have hterm_rewrite : ∀ m : ℕ, (∫ s in Set.Ioo (0 : ℝ) 1, g_m m s) =
      c_m m * ((Real.pi / Real.sqrt δ) * polyP m δ) -
        c_m m * (2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ) := by
    intro m
    have h1 : (∫ s in Set.Ioo (0 : ℝ) 1, g_m m s) =
        c_m m * (2 * ((m : ℝ) + 1) * intI m δ) := by
      dsimp [g_m]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, intI_def]
    rw [h1, two_mul_succ_mul_intI m hδ]
    ring
  simp_rw [hterm_rewrite]
  have hsum1 : Summable (fun m : ℕ ↦ c_m m * ((Real.pi / Real.sqrt δ) * polyP m δ)) := by
    obtain ⟨S, hS⟩ := summable_polyP_mul_coeff hu0 hu1 hδ
    refine ⟨(Real.pi / Real.sqrt δ) * S, (hS.mul_left (Real.pi / Real.sqrt δ)).congr_fun fun m ↦ ?_⟩
    dsimp [c_m]; ring
  have hsum2 : Summable (fun m : ℕ ↦ c_m m * (2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ)) := by
    have hs1 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (3 / 2 : ℝ)) hu_abs
    have hs2 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hu_abs
    have hdomJ : Summable (fun m : ℕ ↦ c_m m * (2 * ((m : ℝ) + 1) * intJ 0 δ)) := by
      refine ⟨intJ 0 δ * (1 / (1 - u) ^ (3 / 2 : ℝ) + 1 / (1 - u) ^ (1 / 2 : ℝ)),
        (hs1.add hs2).mul_left (intJ 0 δ) |>.congr_fun fun m ↦ ?_⟩
      rw [multichoose_eq_ascPochhammer_div, multichoose_eq_ascPochhammer_div]
      dsimp [c_m]
      calc (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) * u ^ m *
            (2 * ((m : ℝ) + 1) * intJ 0 δ)
          = intJ 0 δ * ((2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) /
              (m ! : ℝ) * u ^ m) := by ring
        _ = intJ 0 δ * (((ascPochhammer ℝ m).eval (3 / 2 : ℝ) +
              (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) / (m ! : ℝ) * u ^ m) := by
            rw [ascPochhammer_three_half_add_half]
        _ = intJ 0 δ * ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) / (m ! : ℝ) * u ^ m +
              (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) * u ^ m) := by ring
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ c_m m * (2 * ((m : ℝ) + 1) * intJ 0 δ))
      hdomJ fun m ↦ ?_
    have hcm0 : 0 ≤ c_m m := by
      dsimp [c_m]
      have := ascPochhammer_nonneg_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
      positivity
    have hJ_nonneg : 0 ≤ intJ m δ := by
      rw [intJ_def]
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs
      rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
      have h1s : 0 ≤ 1 - s := by linarith
      have hden : 0 < δ + 1 - s := by linarith
      positivity
    have hJ_le : intJ m δ ≤ intJ 0 δ := intJ_le_intJ_zero m hδ
    have habs : |2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ| =
        2 * ((m : ℝ) + 1) * intJ m δ := by
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1),
        abs_of_nonneg hJ_nonneg]
    rw [Real.norm_eq_abs, abs_mul (c_m m), abs_of_nonneg hcm0, habs]
    gcongr
  rw [hsum1.tsum_sub hsum2]
  have htsum1 : ∑' m : ℕ, c_m m * ((Real.pi / Real.sqrt δ) * polyP m δ) =
      (Real.pi / Real.sqrt δ) *
        Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1 u (-u / δ) := by
    have h1 : (fun m : ℕ ↦ c_m m * ((Real.pi / Real.sqrt δ) * polyP m δ)) =
        fun m : ℕ ↦ (Real.pi / Real.sqrt δ) * (c_m m * polyP m δ) := by ext m; ring
    rw [h1, tsum_mul_left, tsum_polyP_eq_appellF1 hu0 hu1 hδ]
  have htsum2 : ∑' m : ℕ, c_m m * (2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ) =
      (4 / (3 * δ ^ 2)) *
        Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2) (-δ⁻¹) (-u / δ) :=
    tsum_intJ_eq_appellF1 hu0 hu1 hδ
  rw [htsum1, htsum2]
  have hu_eq : u = (b ^ 2 - c ^ 2) / b ^ 2 := rfl
  have hdinv_eq : -δ⁻¹ = b ^ 2 / (b ^ 2 - a ^ 2) := by
    dsimp [δ]
    have hba_ne : b ^ 2 - a ^ 2 ≠ 0 := by linarith
    field_simp [hb2.ne', hab_diff.ne', hba_ne]
    ring
  have hud_eq : -u / δ = (b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2) := by
    dsimp [u, δ]
    have hba_ne : b ^ 2 - a ^ 2 ≠ 0 := by linarith
    field_simp [hb2.ne', hab_diff.ne', hba_ne]
    ring
  have hpref1 : (Real.pi * b ^ 2 * c ^ 2 * a ^ 2 / 2) * (1 / b ^ 4) * (Real.pi / Real.sqrt δ) =
      Real.pi ^ 2 * a ^ 2 * c ^ 2 / (2 * b * Real.sqrt (a ^ 2 - b ^ 2)) := by
    have hsqδ : Real.sqrt δ = Real.sqrt (a ^ 2 - b ^ 2) / b := by
      dsimp [δ]
      rw [Real.sqrt_div hab_diff.le, Real.sqrt_sq hb.le]
    rw [hsqδ]
    have hsq_ne : Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hab_diff).ne'
    field_simp [hb.ne', hsq_ne]
  have hpref2 : (Real.pi * b ^ 2 * c ^ 2 * a ^ 2 / 2) * (1 / b ^ 4) * (4 / (3 * δ ^ 2)) =
      2 * Real.pi * a ^ 2 * b ^ 2 * c ^ 2 / (3 * (a ^ 2 - b ^ 2) ^ 2) := by
    dsimp [δ]
    field_simp [hb.ne', hab_diff.ne']
    ring
  rw [hu_eq, hdinv_eq, hud_eq, ellipsoidAreaFormS3_def]
  calc (Real.pi * b ^ 2 * c ^ 2 * a ^ 2 / 2) *
        (1 / b ^ 4 *
          ((Real.pi / Real.sqrt δ) *
              Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1
                ((b ^ 2 - c ^ 2) / b ^ 2) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) -
            (4 / (3 * δ ^ 2)) *
              Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2)
                (b ^ 2 / (b ^ 2 - a ^ 2)) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2))))
      = ((Real.pi * b ^ 2 * c ^ 2 * a ^ 2 / 2) * (1 / b ^ 4) * (Real.pi / Real.sqrt δ)) *
          Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1
            ((b ^ 2 - c ^ 2) / b ^ 2) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) -
        ((Real.pi * b ^ 2 * c ^ 2 * a ^ 2 / 2) * (1 / b ^ 4) * (4 / (3 * δ ^ 2))) *
          Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2)
            (b ^ 2 / (b ^ 2 - a ^ 2)) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) := by ring
    _ = (Real.pi ^ 2 * a ^ 2 * c ^ 2 / (2 * b * Real.sqrt (a ^ 2 - b ^ 2))) *
          Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1
            ((b ^ 2 - c ^ 2) / b ^ 2) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) -
        (2 * Real.pi * a ^ 2 * b ^ 2 * c ^ 2 / (3 * (a ^ 2 - b ^ 2) ^ 2)) *
          Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2)
            (b ^ 2 / (b ^ 2 - a ^ 2)) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) := by
        rw [hpref1, hpref2]

end CaseTwoMain

end Papers.arxiv_2210_02858
