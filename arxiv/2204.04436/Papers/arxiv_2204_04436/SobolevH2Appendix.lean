module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Calculations and Estimates for the `H²(0, 1)` Eigenbasis

This module formalizes the positive roots of `cosh(t) cos(t) = 1`, the `H²(0, 1)` basis
functions `η_k`, their monotonicity, symmetry around `1 / 2`, uniform `L_∞` bounds, and
`L₂((0, 1), dx)`-orthonormality from Felix Bartel, *Error Guarantees for Least Squares
Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v1`).

## Source correspondence

* `paper_expand.tex`: Theorem `\ref{h2basis}`, `\eqref{eq:1B}`,
  `\eqref{eq:h2I}`, `\eqref{eq:I}`, `\eqref{eq:II}`, and Lemmas `\ref{lemma:coszeros}`,
  `\ref{lemma:monotone}`, `\ref{lemma:sym}`.

## Formalization Notes

* In Lemma `\ref{lemma:coszeros}` (`arXiv:2204.04436v1`, Appendix A), the threshold
  `k ≥ (1 / π) log(π / ε)` is weakened in the wrong direction from `(1 / π) log(π / ε) + 1`,
  and the `k ≥ 2` bound `π exp(-2π)` fails at `k = 2` (holding for `k ≥ 3`, while
  `π exp(-π)` holds for `k ≥ 2`). Both sharp bounds and the repaired threshold are proved here.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped Real

/-! ### Positive Roots of `cosh(t) cos(t) = 1` and Root Estimates -/

/-- Asymptotic root approximation `t̃_k = (2k - 1)π / 2`. -/
noncomputable def tH2Approx (k : ℕ) : ℝ := (2 * (k : ℝ) - 1) / 2 * Real.pi

theorem tH2Approx_def : tH2Approx = fun k : ℕ ↦ (2 * (k : ℝ) - 1) / 2 * Real.pi := by rfl
@[simp] theorem tH2Approx_apply (k : ℕ) : tH2Approx k = (2 * (k : ℝ) - 1) / 2 * Real.pi := by rfl

private lemma one_div_cosh_lt_two_mul_exp_neg {t : ℝ} : 1 / Real.cosh t < 2 * Real.exp (-t) := by
  have hlt : Real.exp t / 2 < Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_lt_iff₀ (Real.cosh_pos t)]
  calc (1 : ℝ) = 2 * Real.exp (-t) * (Real.exp t / 2) := by linarith
    _ < 2 * Real.exp (-t) * Real.cosh t := mul_lt_mul_of_pos_left hlt (by positivity)

private lemma cosh_mul_cos_lt_one_on_Ioc_zero_pi_div_two {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 2) : Real.cosh t * Real.cos t < 1 := by
  let h : ℝ → ℝ := fun s ↦ Real.cosh s * Real.sin s - Real.sinh s * Real.cos s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (2 * Real.sinh s * Real.sin s) s := fun s ↦ by
    convert ((Real.hasDerivAt_cosh s).mul (Real.hasDerivAt_sin s)).fun_sub
      ((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cos s)) using 1; ring
  have hh_strict : StrictMonoOn h (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hs; rw [(hh_deriv s).deriv]
    exact mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr hs.1))
      (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  let f : ℝ → ℝ := fun s ↦ Real.cosh s * Real.cos s
  have hf_strict : StrictAntiOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2)) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hs
    have hd : HasDerivAt f (-h s) s := by
      convert (Real.hasDerivAt_cosh s).mul (Real.hasDerivAt_cos s) using 1; simp [h]; ring
    rw [hd.deriv, neg_lt_zero, ← show h 0 = 0 by simp [h]]
    exact hh_strict ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs.1.le, hs.2.le.trans (by linarith [Real.pi_pos])⟩
      hs.1
  rw [← show f 0 = 1 by simp [f]]
  exact hf_strict ⟨le_rfl, (div_pos Real.pi_pos two_pos).le⟩ ⟨ht0.le, ht1⟩ ht0

/-- No positive solution of `cosh(t) cos(t) = 1` lies in `(0, 3π / 2]`. -/
theorem no_tH2_root_le_three_mul_pi_div_two {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 3 * Real.pi / 2) : Real.cosh t * Real.cos t ≠ 1 := by
  rcases le_or_gt t (Real.pi / 2) with h | h
  · exact (cosh_mul_cos_lt_one_on_Ioc_zero_pi_div_two ht0 h).ne
  · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos t).le
      (Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith))]

/-- No integer multiple `mπ` (`m ≥ 1`) solves `cosh(t) cos(t) = 1`. -/
theorem no_tH2_root_nat_mul_pi {m : ℕ} (hm : 1 ≤ m) :
    Real.cosh ((m : ℝ) * Real.pi) * Real.cos ((m : ℝ) * Real.pi) ≠ 1 := by
  rw [Real.cos_nat_mul_pi]; rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow, mul_one]
    exact (Real.one_lt_cosh.mpr (mul_pos (Nat.cast_pos.mpr hm) Real.pi_pos).ne').ne'
  · rw [ho.neg_one_pow, mul_neg_one]; linarith [Real.cosh_pos ((m : ℝ) * Real.pi)]

private lemma sin_nat_mul_two_pi (m : ℕ) : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
  rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_nat_mul_pi (2 * m)

private lemma cosh_gt_two_of_two_pi_le {t : ℝ} (ht : 2 * Real.pi ≤ t) : 2 < Real.cosh t := by
  have h1 := Real.exp_lt_exp.mpr (by linarith [Real.two_le_pi] : 2 < t)
  have h2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_two]
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]

private lemma no_tH2_root_half_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ Real.pi / 2) :
    Real.cosh (((k - 1 : ℕ) : ℝ) * Real.pi + s) *
      Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi + s) ≠ 1 := by
  have hodd : (-1 : ℝ) ^ (k - 1) = -1 := by
    obtain ⟨m, rfl⟩ := heven; simp [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]
  rw [add_comm _ s, Real.cos_add_nat_mul_pi, hodd, neg_one_mul]
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs1⟩
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (Real.cosh_pos (s + ((k - 1 : ℕ) : ℝ) * Real.pi)).le (neg_nonpos.mpr hcos)]

private lemma no_tH2_root_half_odd {k : ℕ} (hodd : Odd k) {s : ℝ}
    (hs1 : Real.pi / 2 ≤ s) (hs2 : s < Real.pi) :
    Real.cosh (((k - 1 : ℕ) : ℝ) * Real.pi + s) *
      Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi + s) ≠ 1 := by
  have heven : (-1 : ℝ) ^ (k - 1) = 1 := by
    obtain ⟨m, rfl⟩ := hodd; simp [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]
  rw [add_comm _ s, Real.cos_add_nat_mul_pi, heven, one_mul]
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hs1 (by linarith [Real.pi_pos])
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (Real.cosh_pos (s + ((k - 1 : ℕ) : ℝ) * Real.pi)).le hcos]

/-- For every `k ≥ 2`, there is a unique solution `t` of `cosh(t) cos(t) = 1` in
`((k - 1)π, kπ)`. -/
theorem existsUnique_tH2_root {k : ℕ} (hk : 2 ≤ k) :
    ∃! t : ℝ, (((k : ℝ) - 1) * Real.pi < t ∧ t < (k : ℝ) * Real.pi) ∧
      Real.cosh t * Real.cos t = 1 := by
  let a0 : ℝ := ((k - 1 : ℕ) : ℝ) * Real.pi
  have ha0 : a0 = ((k : ℝ) - 1) * Real.pi := by
    simp only [a0, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have ha0_pos : 0 < a0 := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  have hcont_inv : Continuous (fun s : ℝ ↦ 1 / Real.cosh (a0 + s)) :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.add continuous_id))
      fun _ ↦ (Real.cosh_pos _).ne'
  rcases Nat.even_or_odd k with he | ho
  · have hodd : (-1 : ℝ) ^ (k - 1) = -1 := by
      obtain ⟨m, rfl⟩ := he; simp [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]
    have hcos : ∀ s : ℝ, Real.cos (a0 + s) = -Real.cos s := fun s ↦ by
      rw [add_comm, Real.cos_add_nat_mul_pi, hodd, neg_one_mul]
    let g : ℝ → ℝ := fun s ↦ -Real.cos s - 1 / Real.cosh (a0 + s)
    have hg_strict : StrictMonoOn g (Set.Icc (Real.pi / 2) Real.pi) := fun x hx y hy hxy ↦ by
      have hc := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
        ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩ hxy
      have hch := one_div_lt_one_div_of_lt (Real.cosh_pos (a0 + x))
        (Real.cosh_lt_cosh.mpr (show |a0 + x| < |a0 + y| by
          rw [abs_of_pos (by linarith [Real.pi_pos, hx.1]),
            abs_of_pos (by linarith [Real.pi_pos, hy.1])]; linarith))
      simp only [g]; linarith
    have hga : g (Real.pi / 2) < 0 := by
      simp only [g, Real.cos_pi_div_two, neg_zero, zero_sub, neg_lt_zero]
      exact one_div_pos.mpr (Real.cosh_pos _)
    have hgb : 0 < g Real.pi := by
      simp only [g, Real.cos_pi, neg_neg, sub_pos, div_lt_one (Real.cosh_pos _)]
      exact Real.one_lt_cosh.mpr (by linarith [Real.pi_pos])
    obtain ⟨s, hs_icc, hgs⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      (Real.continuous_cos.neg.sub hcont_inv).continuousOn ⟨hga.le, hgb.le⟩
    have hgs' : g s = 0 := hgs
    have hs1 : Real.pi / 2 < s := lt_of_le_of_ne hs_icc.1 (fun h ↦ by subst h; linarith)
    have hs2 : s < Real.pi := lt_of_le_of_ne hs_icc.2 (fun h ↦ by subst h; linarith)
    refine ⟨a0 + s, ⟨⟨ha0 ▸ (by linarith [Real.pi_pos]), by rw [ha0]; linarith⟩, ?_⟩, ?_⟩
    · rw [hcos s, show -Real.cos s = 1 / Real.cosh (a0 + s) from sub_eq_zero.mp hgs',
        mul_one_div_cancel (Real.cosh_pos _).ne']
    · rintro t' ⟨⟨ht'1, ht'2⟩, hroot'⟩; rw [← ha0] at ht'1
      rcases le_or_gt (t' - a0) (Real.pi / 2) with hle | hgt
      · exact absurd (by rwa [add_sub_cancel] : Real.cosh (a0 + (t' - a0)) *
          Real.cos (a0 + (t' - a0)) = 1) (no_tH2_root_half_even hk he (by linarith) hle)
      · have hroot2 : Real.cosh (a0 + (t' - a0)) * Real.cos (a0 + (t' - a0)) = 1 := by
          rwa [add_sub_cancel]
        rw [hcos (t' - a0)] at hroot2
        have hgs2 : g (t' - a0) = 0 :=
          sub_eq_zero.mpr (eq_div_of_mul_eq (Real.cosh_pos _).ne' (by linarith))
        linarith [hg_strict.injOn ⟨hgt.le, by linarith [ht'2, ha0]⟩ hs_icc (hgs2.trans hgs'.symm)]
  · have hk3 : 3 ≤ k := by obtain ⟨m, rfl⟩ := ho; omega
    have ha0_ge : 2 * Real.pi ≤ a0 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 2 ≤ k - 1)) Real.pi_pos.le
    have heven : (-1 : ℝ) ^ (k - 1) = 1 := by
      obtain ⟨m, rfl⟩ := ho; simp [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]
    have hcos : ∀ s : ℝ, Real.cos (a0 + s) = Real.cos s := fun s ↦ by
      rw [add_comm, Real.cos_add_nat_mul_pi, heven, one_mul]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    let g : ℝ → ℝ := fun s ↦ Real.cos s - 1 / Real.cosh (a0 + s)
    have hg_strict : StrictAntiOn g (Set.Icc (Real.pi / 4) (Real.pi / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (Real.continuous_cos.sub hcont_inv).continuousOn fun s hs ↦ ?_
      rw [interior_Icc, Set.mem_Ioo] at hs
      have h2 : HasDerivAt (fun y : ℝ ↦ 1 / Real.cosh (a0 + y))
          (-(Real.sinh (a0 + s) / Real.cosh (a0 + s) ^ 2)) s := by
        have ha : HasDerivAt (fun y ↦ a0 + y) 1 s := by simpa using (hasDerivAt_id s).const_add a0
        simpa [neg_div, one_div] using (((Real.hasDerivAt_cosh _).comp s ha).inv
          (Real.cosh_pos _).ne').congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ one_div (Real.cosh (a0 + y)))
      rw [((Real.hasDerivAt_cos s).fun_sub h2).deriv]
      have hsin_gt : 1 / 2 < Real.sin s := by
        have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.pi / 4) (y := s)
          (by linarith [Real.pi_pos]) hs.2.le hs.1.le
        rw [Real.sin_pi_div_four] at hle; linarith
      have hc_gt : 2 < Real.cosh (a0 + s) :=
        cosh_gt_two_of_two_pi_le (by linarith [Real.pi_pos, hs.1])
      have hhyp_lt : Real.sinh (a0 + s) / Real.cosh (a0 + s) ^ 2 < 1 / 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos (Real.cosh_pos _))]
        nlinarith [@Real.sinh_lt_cosh (a0 + s), Real.cosh_pos (a0 + s)]
      linarith
    have hga : 0 < g (Real.pi / 4) := by
      have hc_gt := cosh_gt_two_of_two_pi_le (by linarith [Real.pi_pos] :
        2 * Real.pi ≤ a0 + Real.pi / 4)
      simp only [g, Real.cos_pi_div_four, sub_pos]
      linarith [one_div_lt_one_div_of_lt (by norm_num) hc_gt]
    have hgb : g (Real.pi / 2) < 0 := by
      simp only [g, Real.cos_pi_div_two, zero_sub, neg_lt_zero]
      exact one_div_pos.mpr (Real.cosh_pos _)
    obtain ⟨s, hs_icc, hgs⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
      (Real.continuous_cos.sub hcont_inv).continuousOn ⟨hgb.le, hga.le⟩
    have hgs' : g s = 0 := hgs
    have hs1 : Real.pi / 4 < s := lt_of_le_of_ne hs_icc.1 (fun h ↦ by subst h; linarith)
    have hs2 : s < Real.pi / 2 := lt_of_le_of_ne hs_icc.2 (fun h ↦ by subst h; linarith)
    refine ⟨a0 + s, ⟨⟨ha0 ▸ (by linarith [Real.pi_pos]),
      by rw [ha0]; linarith [Real.pi_pos]⟩, ?_⟩, ?_⟩
    · rw [hcos s, show Real.cos s = 1 / Real.cosh (a0 + s) from sub_eq_zero.mp hgs',
        mul_one_div_cancel (Real.cosh_pos _).ne']
    · rintro t' ⟨⟨ht'1, ht'2⟩, hroot'⟩; rw [← ha0] at ht'1
      rcases le_or_gt (t' - a0) (Real.pi / 4) with hle | hgt
      · have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]) hle
        rw [Real.cos_pi_div_four] at hcos_ge
        have hc_gt : 2 < Real.cosh t' := by
          simpa only [add_sub_cancel] using cosh_gt_two_of_two_pi_le
            (by linarith : 2 * Real.pi ≤ a0 + (t' - a0))
        have hc1 : 1 / 2 < Real.cos t' := by rw [show t' = a0 + (t' - a0) by ring, hcos]; linarith
        linarith [show 1 < Real.cosh t' * Real.cos t' by nlinarith [Real.cosh_pos t']]
      · rcases le_or_gt (Real.pi / 2) (t' - a0) with hge | hlt
        · exact absurd (by rwa [add_sub_cancel] : Real.cosh (a0 + (t' - a0)) *
            Real.cos (a0 + (t' - a0)) = 1) (no_tH2_root_half_odd ho hge (by linarith [ht'2, ha0]))
        · have hroot2 : Real.cosh (a0 + (t' - a0)) * Real.cos (a0 + (t' - a0)) = 1 := by
            rwa [add_sub_cancel]
          rw [hcos (t' - a0)] at hroot2
          have hgs2 : g (t' - a0) = 0 :=
            sub_eq_zero.mpr (eq_div_of_mul_eq (Real.cosh_pos _).ne' (by linarith))
          linarith [hg_strict.injOn ⟨hgt.le, hlt.le⟩ hs_icc (hgs2.trans hgs'.symm)]

/-- The `k`-th positive root `t_k` of `cosh(t) cos(t) = 1` for `k ≥ 2` (and `0` for `k < 2`). -/
noncomputable def tH2 (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then Classical.choose (existsUnique_tH2_root hk) else 0

@[simp] theorem tH2_zero : tH2 0 = 0 := by simp [tH2]
@[simp] theorem tH2_one : tH2 1 = 0 := by simp [tH2]

theorem tH2_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) - 1) * Real.pi < tH2 k ∧ tH2 k < (k : ℝ) * Real.pi := by
  simp only [tH2, hk, ↓reduceDIte]; exact (Classical.choose_spec (existsUnique_tH2_root hk)).1.1

theorem tH2_cosh_mul_cos {k : ℕ} (hk : 2 ≤ k) : Real.cosh (tH2 k) * Real.cos (tH2 k) = 1 := by
  simp only [tH2, hk, ↓reduceDIte]; exact (Classical.choose_spec (existsUnique_tH2_root hk)).1.2

theorem tH2_eq_of_mem_Ioo {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht1 : ((k : ℝ) - 1) * Real.pi < t) (ht2 : t < (k : ℝ) * Real.pi)
    (hroot : Real.cosh t * Real.cos t = 1) : t = tH2 k := by
  simp only [tH2, hk, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_tH2_root hk)).2 t ⟨⟨ht1, ht2⟩, hroot⟩

/-- Every positive root of `cosh(t) cos(t) = 1` is `tH2 k` for some `k ≥ 2`. -/
theorem tH2_pos_root_iff {t : ℝ} (ht : 0 < t) :
    Real.cosh t * Real.cos t = 1 ↔ ∃ k : ℕ, 2 ≤ k ∧ t = tH2 k := by
  refine ⟨fun hroot ↦ ?_, fun ⟨k, hk, h⟩ ↦ h ▸ tH2_cosh_mul_cos hk⟩
  have hgt : 3 * Real.pi / 2 < t := by
    by_contra! hle; exact no_tH2_root_le_three_mul_pi_div_two ht hle hroot
  set m := Nat.floor (t / Real.pi)
  have hm_ge1 : 1 ≤ m := Nat.floor_pos.mpr (by rw [le_div_iff₀ Real.pi_pos]; linarith)
  have hne : t ≠ (m : ℝ) * Real.pi := fun heq ↦ no_tH2_root_nat_mul_pi hm_ge1 (heq ▸ hroot)
  have hmul_gt : (m : ℝ) * Real.pi < t := lt_of_le_of_ne
    ((le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg ht.le Real.pi_pos.le))) hne.symm
  have hmul_lt : t < ((m + 1 : ℕ) : ℝ) * Real.pi := by
    have h := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (t / Real.pi))
    push_cast; linarith
  refine ⟨m + 1, by omega, tH2_eq_of_mem_Ioo (by omega) ?_ hmul_lt hroot⟩; push_cast; linarith

theorem tH2_strictMonoOn : StrictMonoOn tH2 (Set.Ici 2) := fun j hj k hk hjk ↦ by
  have hle : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have hc : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc
  linarith [mul_le_mul_of_nonneg_right hle Real.pi_pos.le, (tH2_mem_Ioo hj).2, (tH2_mem_Ioo hk).1]

theorem tH2_even_bounds {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    tH2Approx k < tH2 k ∧ tH2 k < (k : ℝ) * Real.pi := by
  have hm := tH2_mem_Ioo hk; refine ⟨?_, hm.2⟩; by_contra! hle
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact no_tH2_root_half_even hk heven (s := tH2 k - ((k - 1 : ℕ) : ℝ) * Real.pi)
    (by rw [hk1]; linarith [hm.1]) (by rw [hk1]; simp only [tH2Approx_apply] at hle; linarith)
    (by rw [add_sub_cancel]; exact tH2_cosh_mul_cos hk)

theorem tH2_odd_bounds {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    ((k : ℝ) - 1) * Real.pi < tH2 k ∧ tH2 k < tH2Approx k := by
  have hm := tH2_mem_Ioo hk; refine ⟨hm.1, ?_⟩; by_contra! hge
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact no_tH2_root_half_odd hodd (s := tH2 k - ((k - 1 : ℕ) : ℝ) * Real.pi)
    (by rw [hk1]; simp only [tH2Approx_apply] at hge; linarith) (by rw [hk1]; linarith [hm.2])
    (by rw [add_sub_cancel]; exact tH2_cosh_mul_cos hk)

theorem three_mul_pi_div_two_lt_tH2_two : 3 * Real.pi / 2 < tH2 2 := by
  have h := (tH2_even_bounds le_rfl ⟨1, rfl⟩).1; rw [tH2Approx_apply] at h; linarith

theorem three_mul_pi_div_two_lt_tH2 {k : ℕ} (hk : 2 ≤ k) : 3 * Real.pi / 2 < tH2 k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact three_mul_pi_div_two_lt_tH2_two
  · exact three_mul_pi_div_two_lt_tH2_two.trans (tH2_strictMonoOn (by simp) (by simp [hk]) hlt)

private lemma jordan_cos_root_bound {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < Real.pi / 2) (hsin : Real.sin s = Real.cos (tH2 k)) :
    s ≤ Real.pi * Real.exp (-((k : ℝ) - 1) * Real.pi) := by
  have hjordan := Real.mul_le_sin hs_pos.le hs_lt.le
  have hcos_eq : Real.cos (tH2 k) = 1 / Real.cosh (tH2 k) :=
    eq_div_of_mul_eq (Real.cosh_pos _).ne' (by linarith [tH2_cosh_mul_cos hk])
  have hcos_le : Real.cos (tH2 k) ≤ 2 * Real.exp (-((k : ℝ) - 1) * Real.pi) := by
    rw [hcos_eq]
    have hexp := Real.exp_le_exp.mpr (by linarith [(tH2_mem_Ioo hk).1] :
      -tH2 k ≤ -((k : ℝ) - 1) * Real.pi)
    linarith [one_div_cosh_lt_two_mul_exp_neg (t := tH2 k)]
  have h2 := mul_le_mul_of_nonneg_left (by linarith : 2 / Real.pi * s ≤
    2 * Real.exp (-((k : ℝ) - 1) * Real.pi)) (div_pos Real.pi_pos two_pos).le
  have hl : Real.pi / 2 * (2 / Real.pi * s) = s := by field_simp [Real.pi_ne_zero]
  linarith

/-- Refined exponential root estimate: `|t̃_k - t_k| ≤ π exp(-(k - 1)π)` for all `k ≥ 2`. -/
theorem abs_tH2Approx_sub_tH2_le_exp {k : ℕ} (hk : 2 ≤ k) :
    |tH2Approx k - tH2 k| ≤ Real.pi * Real.exp (-((k : ℝ) - 1) * Real.pi) := by
  rcases Nat.even_or_odd k with he | ho
  · have hb := tH2_even_bounds hk he; set s := tH2 k - tH2Approx k
    have hs_pos : 0 < s := sub_pos.mpr hb.1
    have hsin : Real.sin s = Real.cos (tH2 k) := by
      obtain ⟨m, rfl⟩ := he
      rw [show tH2 (m + m) = (m : ℝ) * (2 * Real.pi) + (s - Real.pi / 2) by
        simp only [s, tH2Approx_apply]; push_cast; ring, Real.cos_add, Real.cos_nat_mul_two_pi,
        sin_nat_mul_two_pi, one_mul, zero_mul, sub_zero, Real.cos_sub_pi_div_two]
    rw [abs_sub_comm, abs_of_pos hs_pos]
    exact jordan_cos_root_bound hk hs_pos (by simp only [s, tH2Approx_apply]; linarith [hb.2]) hsin
  · have hb := tH2_odd_bounds hk ho; set s := tH2Approx k - tH2 k
    have hs_pos : 0 < s := sub_pos.mpr hb.2
    have hsin : Real.sin s = Real.cos (tH2 k) := by
      obtain ⟨m, rfl⟩ := ho
      rw [show tH2 (2 * m + 1) = (m : ℝ) * (2 * Real.pi) + (Real.pi / 2 - s) by
        simp only [s, tH2Approx_apply]; push_cast; ring, Real.cos_add, Real.cos_nat_mul_two_pi,
        sin_nat_mul_two_pi, one_mul, zero_mul, sub_zero, Real.cos_pi_div_two_sub]
    rw [abs_of_pos hs_pos]
    exact jordan_cos_root_bound hk hs_pos (by simp only [s, tH2Approx_apply]; linarith [hb.1]) hsin

/-- Repaired root-approximation threshold: `|t̃_k - t_k| ≤ ε` whenever `k ≥ log(π / ε) / π + 1`
and `k ≥ 2`. -/
theorem abs_tH2Approx_sub_tH2_le_of_ge {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : Real.log (Real.pi / ε) / Real.pi + 1 ≤ (k : ℝ)) : |tH2Approx k - tH2 k| ≤ ε := by
  refine (abs_tH2Approx_sub_tH2_le_exp hk).trans ?_
  have h1 : Real.log (Real.pi / ε) ≤ ((k : ℝ) - 1) * Real.pi := by
    have h := mul_le_mul_of_nonneg_right
      (by linarith : Real.log (Real.pi / ε) / Real.pi ≤ (k : ℝ) - 1) Real.pi_pos.le
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h
  have h2 := (Real.log_le_iff_le_exp (div_pos Real.pi_pos hε)).mp h1
  have h3 : Real.exp (-((k : ℝ) - 1) * Real.pi) ≤ ε / Real.pi := by
    rw [show -((k : ℝ) - 1) * Real.pi = -(((k : ℝ) - 1) * Real.pi) by ring, Real.exp_neg]
    exact (inv_anti₀ (div_pos Real.pi_pos hε) h2).trans_eq (inv_div Real.pi ε)
  exact (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le).trans_eq (mul_div_cancel₀ ε Real.pi_ne_zero)

theorem abs_tH2Approx_sub_tH2_le_two {k : ℕ} (hk : 2 ≤ k) :
    |tH2Approx k - tH2 k| ≤ Real.pi * Real.exp (-Real.pi) := by
  refine (abs_tH2Approx_sub_tH2_le_exp hk).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

theorem abs_tH2Approx_sub_tH2_le_three {k : ℕ} (hk : 3 ≤ k) :
    |tH2Approx k - tH2 k| ≤ Real.pi * Real.exp (-2 * Real.pi) := by
  refine (abs_tH2Approx_sub_tH2_le_exp (by omega)).trans
    (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

/-! ### `H²(0, 1)` Basis Functions, Monotonicity, Symmetry, and Bounds -/

/-- Coefficient `B(t) = (cosh(t) - cos(t)) / (sinh(t) - sin(t))` in the `H²(0, 1)` basis. -/
noncomputable def etaH2CoeffB (t : ℝ) : ℝ := (Real.cosh t - Real.cos t) / (Real.sinh t - Real.sin t)

theorem etaH2CoeffB_def :
    etaH2CoeffB = fun t : ℝ ↦ (Real.cosh t - Real.cos t) / (Real.sinh t - Real.sin t) := by rfl
@[simp] theorem etaH2CoeffB_apply (t : ℝ) :
    etaH2CoeffB t = (Real.cosh t - Real.cos t) / (Real.sinh t - Real.sin t) := by rfl

/-- Hyperbolic part `η_t^I(x) = cosh(tx) - B(t) sinh(tx)`. -/
noncomputable def etaH2I (t x : ℝ) : ℝ := Real.cosh (t * x) - etaH2CoeffB t * Real.sinh (t * x)

theorem etaH2I_def :
    etaH2I = fun t x : ℝ ↦ Real.cosh (t * x) - etaH2CoeffB t * Real.sinh (t * x) := by rfl
@[simp] theorem etaH2I_apply (t x : ℝ) :
    etaH2I t x = Real.cosh (t * x) - etaH2CoeffB t * Real.sinh (t * x) := by rfl

/-- Trigonometric part `η_t^{II}(x) = cos(tx) - B(t) sin(tx)`. -/
noncomputable def etaH2II (t x : ℝ) : ℝ := Real.cos (t * x) - etaH2CoeffB t * Real.sin (t * x)

theorem etaH2II_def :
    etaH2II = fun t x : ℝ ↦ Real.cos (t * x) - etaH2CoeffB t * Real.sin (t * x) := by rfl
@[simp] theorem etaH2II_apply (t x : ℝ) :
    etaH2II t x = Real.cos (t * x) - etaH2CoeffB t * Real.sin (t * x) := by rfl

/-- The `L₂((0, 1), dx)`-normalized eigenfunctions `η_k` of `W = Id* ∘ Id : H²(0, 1) → H²(0, 1)`. -/
noncomputable def etaH2 (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 2 * Real.sqrt 3 * x - Real.sqrt 3
  else etaH2I (tH2 k) x + etaH2II (tH2 k) x

@[simp] theorem etaH2_zero (x : ℝ) : etaH2 0 x = 1 := by simp [etaH2]
@[simp] theorem etaH2_one (x : ℝ) : etaH2 1 x = 2 * Real.sqrt 3 * x - Real.sqrt 3 := by simp [etaH2]

theorem etaH2_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    etaH2 k x = etaH2I (tH2 k) x + etaH2II (tH2 k) x := by
  simp [etaH2, show k ≠ 0 by omega, show k ≠ 1 by omega]

private lemma sinh_sub_sin_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t - Real.sin t := by
  linarith [Real.sin_le ht.le, Real.self_lt_sinh_iff.mpr ht]

theorem one_add_etaH2CoeffB_sq {t : ℝ} (ht : Real.cosh t * Real.cos t = 1)
    (hne : Real.sinh t - Real.sin t ≠ 0) :
    1 + etaH2CoeffB t ^ 2 = 2 * Real.sinh t / (Real.sinh t - Real.sin t) := by
  rw [etaH2CoeffB_apply]; field_simp [hne]
  linear_combination (Real.cosh_sq_sub_sinh_sq t) + (Real.sin_sq_add_cos_sq t) - 2 * ht

theorem one_sub_etaH2CoeffB_sq {t : ℝ} (ht : Real.cosh t * Real.cos t = 1)
    (hne : Real.sinh t - Real.sin t ≠ 0) :
    1 - etaH2CoeffB t ^ 2 = -2 * Real.sin t / (Real.sinh t - Real.sin t) := by
  rw [etaH2CoeffB_apply]; field_simp [hne]
  linear_combination -(Real.cosh_sq_sub_sinh_sq t) - (Real.sin_sq_add_cos_sq t) + 2 * ht

private lemma cos_sub_sin_eq_sqrt_two_mul_cos (t : ℝ) :
    Real.cos t - Real.sin t = Real.sqrt 2 * Real.cos (t + Real.pi / 4) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(Real.cos t - Real.sin t) / 2 * hsq

private lemma etaH2_monotone_sign_aux {k : ℕ} (hk : 2 ≤ k) :
    |Real.exp (-tH2 k) - Real.sqrt 2 * Real.cos (tH2 k + Real.pi / 4) -
        (-1 : ℝ) ^ (k + 1)| < 1 := by
  have happrox : Real.sqrt 2 * Real.cos (tH2Approx k + Real.pi / 4) = (-1 : ℝ) ^ k := by
    rw [show tH2Approx k + Real.pi / 4 = (k : ℝ) * Real.pi - Real.pi / 4 by
      simp only [tH2Approx_apply]; ring, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (-1 : ℝ) ^ k / 2 * hsq
  rw [show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ]; ring, ← happrox,
    show Real.exp (-tH2 k) - Real.sqrt 2 * Real.cos (tH2 k + Real.pi / 4) -
      -(Real.sqrt 2 * Real.cos (tH2Approx k + Real.pi / 4)) = Real.exp (-tH2 k) -
      Real.sqrt 2 * (Real.cos (tH2 k + Real.pi / 4) - Real.cos (tH2Approx k + Real.pi / 4)) by ring]
  have htri : |Real.exp (-tH2 k) - Real.sqrt 2 * (Real.cos (tH2 k + Real.pi / 4) -
        Real.cos (tH2Approx k + Real.pi / 4))| ≤
      Real.exp (-tH2 k) + Real.sqrt 2 * |tH2Approx k - tH2 k| := by
    refine (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (Real.exp_pos _)]) ?_)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using
      (Real.abs_cos_sub_cos_le (tH2 k + Real.pi / 4) (tH2Approx k + Real.pi / 4)))
      (Real.sqrt_nonneg 2)
  have hexp_t : Real.exp (-tH2 k) < 1 / 16 := by
    have h4 : (16 : ℝ) < Real.exp 4 := by
      have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (h4.trans (Real.exp_lt_exp.mpr
      (by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_gt_d2])))
  have hexp_pi : Real.exp (-Real.pi) < 1 / 8 := by
    have h3 : (8 : ℝ) < Real.exp 3 := by
      have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (h3.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_d2])))
  have hbd : Real.sqrt 2 * |tH2Approx k - tH2 k| < (3 / 2) * (3.15 * (1 / 8)) :=
    (mul_le_mul_of_nonneg_left (abs_tH2Approx_sub_tH2_le_two hk) (Real.sqrt_nonneg 2)).trans_lt
      (mul_lt_mul' ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
        (mul_lt_mul' Real.pi_lt_d2.le hexp_pi (Real.exp_pos _).le (by linarith [Real.pi_pos]))
        (by positivity) (by norm_num))
  linarith

theorem etaH2CoeffB_lt_one_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    etaH2CoeffB (tH2 k) < 1 := by
  rw [etaH2CoeffB_apply, div_lt_one (sinh_sub_sin_pos_of_pos
    (by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos]))]
  have hsign := etaH2_monotone_sign_aux hk
  rw [pow_succ, heven.neg_one_pow, one_mul, sub_neg_eq_add, abs_lt] at hsign
  have hdiff : Real.exp (-tH2 k) - Real.sqrt 2 * Real.cos (tH2 k + Real.pi / 4) < 0 := by
    linarith [hsign.2]
  rw [← cos_sub_sin_eq_sqrt_two_mul_cos, ← Real.cosh_sub_sinh] at hdiff; linarith

theorem one_lt_etaH2CoeffB_of_odd {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    1 < etaH2CoeffB (tH2 k) := by
  rw [etaH2CoeffB_apply, one_lt_div (sinh_sub_sin_pos_of_pos
    (by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos]))]
  have hsign := etaH2_monotone_sign_aux hk
  rw [pow_succ, hodd.neg_one_pow, neg_one_mul, neg_neg, abs_lt] at hsign
  have hdiff : 0 < Real.exp (-tH2 k) - Real.sqrt 2 * Real.cos (tH2 k + Real.pi / 4) := by
    linarith [hsign.1]
  rw [← cos_sub_sin_eq_sqrt_two_mul_cos, ← Real.cosh_sub_sinh] at hdiff; linarith

private lemma hasDerivAt_etaH2I (t x : ℝ) :
    HasDerivAt (etaH2I t) (t * (Real.sinh (t * x) - etaH2CoeffB t * Real.cosh (t * x))) x := by
  rw [etaH2I_def]
  have hmul : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
  convert hmul.cosh.fun_sub (hmul.sinh.const_mul (etaH2CoeffB t)) using 1; ring

theorem etaH2I_nonneg_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ etaH2I (tH2 k) x := by
  have ht_pos : 0 < tH2 k := by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos]
  have hB := etaH2CoeffB_lt_one_of_even hk heven
  have hsh : 0 ≤ Real.sinh (tH2 k * x) := Real.sinh_nonneg_iff.mpr (mul_nonneg ht_pos.le hx)
  rw [etaH2I_apply]; nlinarith [@Real.sinh_lt_cosh (tH2 k * x)]

theorem convexOn_etaH2I_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ConvexOn ℝ (Set.Ici 0) (etaH2I (tH2 k)) := by
  set t := tH2 k; set B := etaH2CoeffB t
  have hcont : Continuous (etaH2I t) := by rw [etaH2I_def]; fun_prop
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y ↦ t * (Real.sinh (t * y) - B * Real.cosh (t * y)))
      (t ^ 2 * etaH2I t x) x := fun x ↦ by
    have hmul : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
    convert (hmul.sinh.fun_sub (hmul.cosh.const_mul B)).const_mul t using 1; rw [etaH2I_apply]; ring
  have hderiv_eq : deriv (etaH2I t) = fun y ↦ t * (Real.sinh (t * y) - B * Real.cosh (t * y)) :=
    funext fun y ↦ (hasDerivAt_etaH2I t y).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont.continuousOn
    (fun x _ ↦ (hasDerivAt_etaH2I t x).differentiableAt.differentiableWithinAt)
    (by rw [hderiv_eq]; exact fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt) ?_
  intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
  change 0 ≤ deriv (deriv (etaH2I t)) x; rw [hderiv_eq, (hd2 x).deriv]
  exact mul_nonneg (sq_nonneg t) (etaH2I_nonneg_of_even hk heven hx.le)

theorem antitoneOn_etaH2I_of_odd {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    AntitoneOn (etaH2I (tH2 k)) (Set.Ici 0) := by
  set t := tH2 k
  have ht_pos : 0 < t := by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos]
  have hB := one_lt_etaH2CoeffB_of_odd hk hodd
  have hcont : Continuous (etaH2I t) := by rw [etaH2I_def]; fun_prop
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn
    (fun x _ ↦ (hasDerivAt_etaH2I t x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
  rw [(hasDerivAt_etaH2I t x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le
    (by nlinarith [Real.cosh_pos (t * x), @Real.sinh_lt_cosh (t * x)])

private lemma etaH2_one_sub_aux {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    etaH2I (tH2 k) (1 - x) = (-1 : ℝ) ^ k * etaH2I (tH2 k) x ∧
      etaH2II (tH2 k) (1 - x) = (-1 : ℝ) ^ k * etaH2II (tH2 k) x := by
  set t := tH2 k; set B := etaH2CoeffB t
  have ht := tH2_cosh_mul_cos hk
  have ht_pos : 0 < t := by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos]
  have hd : Real.sinh t - Real.sin t ≠ 0 := (sinh_sub_sin_pos_of_pos ht_pos).ne'
  set s := (Real.cos t * Real.sinh t - Real.cosh t * Real.sin t) / (Real.sinh t - Real.sin t)
  have hs_sq : s ^ 2 = 1 := by
    rw [← sub_eq_zero]; change s ^ 2 - 1 = 0; simp only [s]; field_simp [hd]
    linear_combination Real.sinh t ^ 2 * (Real.sin_sq_add_cos_sq t) +
      Real.sin t ^ 2 * (Real.cosh_sq_sub_sinh_sq t) - 2 * Real.sinh t * Real.sin t * ht
  have hα : Real.cosh t - B * Real.sinh t = s := by
    simp only [B, s, etaH2CoeffB_apply]; field_simp [hd]; ring
  have hα' : Real.cos t - B * Real.sin t = s := by
    simp only [B, s, etaH2CoeffB_apply]; field_simp [hd]; ring
  have hβ : B * Real.cosh t - Real.sinh t = -s * B := by
    simp only [B, s, etaH2CoeffB_apply]; field_simp [hd]
    linear_combination (Real.sinh t - 2 * Real.sin t) * (Real.cosh_sq_sub_sinh_sq t) -
      Real.sinh t * (Real.sin_sq_add_cos_sq t) + 2 * Real.sin t * ht
  have hβ' : Real.sin t + B * Real.cos t = B * Real.cosh t - Real.sinh t := by
    simp only [B, etaH2CoeffB_apply]; field_simp [hd]
    linear_combination -(Real.sin_sq_add_cos_sq t) - (Real.cosh_sq_sub_sinh_sq t) + 2 * ht
  have hI : ∀ y : ℝ, etaH2I t (1 - y) = s * etaH2I t y := fun y ↦ by
    simp only [etaH2I_apply, show t * (1 - y) = t - t * y by ring, Real.cosh_sub, Real.sinh_sub]
    linear_combination Real.cosh (t * y) * hα + Real.sinh (t * y) * hβ
  have hs_eq : s = (-1 : ℝ) ^ k := by
    have h1 : etaH2I t 1 = s := by simpa using hI 0
    rcases Nat.even_or_odd k with he | ho
    · have hs0 : 0 ≤ s := h1 ▸ etaH2I_nonneg_of_even hk he zero_le_one
      rw [he.neg_one_pow]; exact (sq_eq_one_iff.mp hs_sq).resolve_right (by linarith)
    · have hB := one_lt_etaH2CoeffB_of_odd hk ho
      have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
      have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hs_lt : s < 1 := by
        rw [← h1, etaH2I_apply, mul_one]; have := Real.cosh_sub_sinh t; nlinarith
      rw [ho.neg_one_pow]; exact (sq_eq_one_iff.mp hs_sq).resolve_left (by linarith)
  refine ⟨hs_eq ▸ hI x, ?_⟩
  simp only [etaH2II_apply, show t * (1 - x) = t - t * x by ring, Real.cos_sub, Real.sin_sub]
  rw [← hs_eq]
  linear_combination Real.cos (t * x) * hα' + Real.sin (t * x) * (hβ'.trans hβ)

theorem etaH2I_one_sub_of_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) (x : ℝ) :
    etaH2I (tH2 k) (1 - x) = etaH2I (tH2 k) x := by
  simpa [he.neg_one_pow] using (etaH2_one_sub_aux hk x).1

theorem etaH2I_one_sub_of_odd {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) (x : ℝ) :
    etaH2I (tH2 k) (1 - x) = -etaH2I (tH2 k) x := by
  simpa [ho.neg_one_pow] using (etaH2_one_sub_aux hk x).1

theorem etaH2II_one_sub_of_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) (x : ℝ) :
    etaH2II (tH2 k) (1 - x) = etaH2II (tH2 k) x := by
  simpa [he.neg_one_pow] using (etaH2_one_sub_aux hk x).2

theorem etaH2II_one_sub_of_odd {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) (x : ℝ) :
    etaH2II (tH2 k) (1 - x) = -etaH2II (tH2 k) x := by
  simpa [ho.neg_one_pow] using (etaH2_one_sub_aux hk x).2

theorem etaH2_one_sub (k : ℕ) (x : ℝ) : etaH2 k (1 - x) = (-1 : ℝ) ^ k * etaH2 k x := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  rcases eq_or_ne k 1 with rfl | hk1; · simp only [etaH2_one]; ring
  have hk2 : 2 ≤ k := by omega
  rw [etaH2_of_two_le hk2, etaH2_of_two_le hk2, (etaH2_one_sub_aux hk2 x).1,
    (etaH2_one_sub_aux hk2 x).2, mul_add]

theorem abs_etaH2I_le_one {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |etaH2I (tH2 k) x| ≤ 1 := by
  have h0 : etaH2I (tH2 k) 0 = 1 := by simp
  rcases Nat.even_or_odd k with he | ho
  · have h1 : etaH2I (tH2 k) 1 = 1 := by simpa [h0] using etaH2I_one_sub_of_even hk he 0
    have hnonneg := etaH2I_nonneg_of_even hk he hx.1
    have h := (convexOn_etaH2I_of_even hk he).2 (by simp : (0 : ℝ) ∈ Set.Ici 0)
      (by simp : (1 : ℝ) ∈ Set.Ici 0) (sub_nonneg.mpr hx.2) hx.1 (by ring)
    rw [show (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x by simp, smul_eq_mul, smul_eq_mul, h0, h1] at h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 : etaH2I (tH2 k) 1 = -1 := by simpa [h0] using etaH2I_one_sub_of_odd hk ho 0
    have ha := antitoneOn_etaH2I_of_odd hk ho
    exact abs_le.mpr ⟨h1 ▸ ha hx.1 (by norm_num) hx.2, h0 ▸ ha (by simp) hx.1 hx.1⟩

theorem abs_etaH2II_le_sqrt (t x : ℝ) :
    |etaH2II t x| ≤ Real.sqrt (1 + etaH2CoeffB t ^ 2) := by
  rw [etaH2II_apply]; refine Real.abs_le_sqrt ?_
  have hsq : (Real.cos (t * x) - etaH2CoeffB t * Real.sin (t * x)) ^ 2 ≤
      (1 + etaH2CoeffB t ^ 2) * (Real.cos (t * x) ^ 2 + Real.sin (t * x) ^ 2) := by
    nlinarith [sq_nonneg (etaH2CoeffB t * Real.cos (t * x) + Real.sin (t * x))]
  rwa [Real.cos_sq_add_sin_sq, mul_one] at hsq

theorem abs_etaH2_zero_le (x : ℝ) : |etaH2 0 x| ≤ 1 := by simp

theorem abs_etaH2_one_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |etaH2 1 x| ≤ Real.sqrt 3 := by
  rw [etaH2_one, show 2 * Real.sqrt 3 * x - Real.sqrt 3 = Real.sqrt 3 * (2 * x - 1) by ring,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 3)
    (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

theorem abs_etaH2_le_sqrt_six {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |etaH2 k x| ≤ Real.sqrt 6 := by
  rw [etaH2_of_two_le hk]
  have h1 := abs_etaH2I_le_one hk hx; have h2 := abs_etaH2II_le_sqrt (tH2 k) x
  have hexp4 : (53 : ℝ) < Real.exp 4 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
    linarith [show (53 : ℝ) < (2.7182818283 : ℝ) ^ 4 by norm_num]
  have hsh_gt : (26 : ℝ) < Real.sinh (tH2 k) := by
    have hexp_t := hexp4.trans (Real.exp_lt_exp.mpr
      (by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_gt_d2] : 4 < tH2 k))
    have hexp_neg : Real.exp (-tH2 k) < 1 := Real.exp_lt_one_iff.mpr
      (by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos])
    rw [Real.sinh_eq]; linarith
  have hne : Real.sinh (tH2 k) - Real.sin (tH2 k) ≠ 0 := by linarith [Real.sin_le_one (tH2 k)]
  have hB_sq : 1 + etaH2CoeffB (tH2 k) ^ 2 ≤ 52 / 25 := by
    rw [one_add_etaH2CoeffB_sq (tH2_cosh_mul_cos hk) hne,
      div_le_iff₀ (by linarith [Real.sin_le_one (tH2 k)])]
    linarith [Real.sin_le_one (tH2 k)]
  have hsqrt_le : Real.sqrt (1 + etaH2CoeffB (tH2 k) ^ 2) ≤ Real.sqrt 6 - 1 := by
    have : Real.sqrt 6 < 2.45 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have : (2 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, hB_sq.trans (by nlinarith)⟩
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Derivatives, Natural Boundary Conditions, and `L₂` Orthonormality -/

/-- First derivative of `etaH2 k` on `ℝ`. -/
noncomputable def etaH2D1 (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 2 * Real.sqrt 3
  else tH2 k * (Real.sinh (tH2 k * x) - etaH2CoeffB (tH2 k) * Real.cosh (tH2 k * x) -
    Real.sin (tH2 k * x) - etaH2CoeffB (tH2 k) * Real.cos (tH2 k * x))

/-- Second derivative of `etaH2 k` on `ℝ`. -/
noncomputable def etaH2D2 (k : ℕ) (x : ℝ) : ℝ :=
  if k < 2 then 0 else tH2 k ^ 2 * (etaH2I (tH2 k) x - etaH2II (tH2 k) x)

/-- Third derivative of `etaH2 k` on `ℝ`. -/
noncomputable def etaH2D3 (k : ℕ) (x : ℝ) : ℝ :=
  if k < 2 then 0 else tH2 k ^ 3 * (Real.sinh (tH2 k * x) -
    etaH2CoeffB (tH2 k) * Real.cosh (tH2 k * x) + Real.sin (tH2 k * x) +
    etaH2CoeffB (tH2 k) * Real.cos (tH2 k * x))

/-- Fourth derivative `t_k⁴ η_k` of `etaH2 k` on `ℝ`. -/
noncomputable def etaH2D4 (k : ℕ) (x : ℝ) : ℝ := tH2 k ^ 4 * etaH2 k x

theorem etaH2D1_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    etaH2D1 k x = tH2 k * (Real.sinh (tH2 k * x) - etaH2CoeffB (tH2 k) * Real.cosh (tH2 k * x) -
      Real.sin (tH2 k * x) - etaH2CoeffB (tH2 k) * Real.cos (tH2 k * x)) := by
  simp [etaH2D1, show k ≠ 0 by omega, show k ≠ 1 by omega]

theorem etaH2D2_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    etaH2D2 k x = tH2 k ^ 2 * (etaH2I (tH2 k) x - etaH2II (tH2 k) x) := by
  simp [etaH2D2, show ¬k < 2 by omega]

theorem etaH2D3_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    etaH2D3 k x = tH2 k ^ 3 * (Real.sinh (tH2 k * x) -
      etaH2CoeffB (tH2 k) * Real.cosh (tH2 k * x) + Real.sin (tH2 k * x) +
      etaH2CoeffB (tH2 k) * Real.cos (tH2 k * x)) := by
  simp [etaH2D3, show ¬k < 2 by omega]

theorem etaH2D4_apply (k : ℕ) (x : ℝ) : etaH2D4 k x = tH2 k ^ 4 * etaH2 k x := by rfl

private lemma hasDerivAt_hypTrig (t a b c d x : ℝ) :
    HasDerivAt (fun y ↦ a * Real.cosh (t * y) + b * Real.sinh (t * y) +
        c * Real.cos (t * y) + d * Real.sin (t * y))
      (t * (b * Real.cosh (t * x) + a * Real.sinh (t * x) +
        d * Real.cos (t * x) - c * Real.sin (t * x))) x := by
  have hm : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
  convert (((hm.cosh.const_mul a).fun_add (hm.sinh.const_mul b)).fun_add
    (hm.cos.const_mul c)).fun_add (hm.sin.const_mul d) using 1
  ring

theorem hasDerivAt_etaH2 (k : ℕ) (x : ℝ) : HasDerivAt (etaH2 k) (etaH2D1 k x) x := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [show etaH2 0 = fun _ ↦ 1 from funext etaH2_zero, etaH2D1] using
      hasDerivAt_const x (1 : ℝ)
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [show etaH2 1 = fun y ↦ 2 * Real.sqrt 3 * y - Real.sqrt 3 from funext etaH2_one,
      show etaH2D1 1 x = 2 * Real.sqrt 3 from by simp [etaH2D1]]
    simpa using ((hasDerivAt_id x).const_mul (2 * Real.sqrt 3)).sub_const (Real.sqrt 3)
  have hk2 : 2 ≤ k := by omega
  set t := tH2 k; set B := etaH2CoeffB t
  rw [show etaH2 k = fun y ↦ 1 * Real.cosh (t * y) + (-B) * Real.sinh (t * y) +
      1 * Real.cos (t * y) + (-B) * Real.sin (t * y) from funext fun y ↦ by
    rw [etaH2_of_two_le hk2]; simp only [etaH2I_apply, etaH2II_apply]; ring]
  convert hasDerivAt_hypTrig t 1 (-B) 1 (-B) x using 1; rw [etaH2D1_of_two_le hk2]; ring

theorem hasDerivAt_etaH2D1 (k : ℕ) (x : ℝ) : HasDerivAt (etaH2D1 k) (etaH2D2 k x) x := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [show etaH2D1 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [etaH2D1], etaH2D2] using
      hasDerivAt_const x (0 : ℝ)
  rcases eq_or_ne k 1 with rfl | hk1
  · simpa [show etaH2D1 1 = fun _ ↦ 2 * Real.sqrt 3 from funext fun _ ↦ by simp [etaH2D1],
      etaH2D2] using hasDerivAt_const x (2 * Real.sqrt 3)
  have hk2 : 2 ≤ k := by omega
  set t := tH2 k; set B := etaH2CoeffB t
  rw [show etaH2D1 k = fun y ↦ (-t * B) * Real.cosh (t * y) + t * Real.sinh (t * y) +
      (-t * B) * Real.cos (t * y) + (-t) * Real.sin (t * y) from funext fun y ↦ by
    rw [etaH2D1_of_two_le hk2]; ring]
  convert hasDerivAt_hypTrig t (-t * B) t (-t * B) (-t) x using 1
  rw [etaH2D2_of_two_le hk2]; simp only [etaH2I_apply, etaH2II_apply]; ring

theorem hasDerivAt_etaH2D2 (k : ℕ) (x : ℝ) : HasDerivAt (etaH2D2 k) (etaH2D3 k x) x := by
  rcases lt_or_ge k 2 with hk | hk2
  · simpa [show etaH2D2 k = fun _ ↦ 0 from funext fun _ ↦ by simp [etaH2D2, hk], etaH2D3, hk]
      using hasDerivAt_const x (0 : ℝ)
  set t := tH2 k; set B := etaH2CoeffB t
  rw [show etaH2D2 k = fun y ↦ t ^ 2 * Real.cosh (t * y) + (-t ^ 2 * B) * Real.sinh (t * y) +
      (-t ^ 2) * Real.cos (t * y) + (t ^ 2 * B) * Real.sin (t * y) from funext fun y ↦ by
    rw [etaH2D2_of_two_le hk2]; simp only [etaH2I_apply, etaH2II_apply]; ring]
  convert hasDerivAt_hypTrig t (t ^ 2) (-t ^ 2 * B) (-t ^ 2) (t ^ 2 * B) x using 1
  rw [etaH2D3_of_two_le hk2]; ring

theorem hasDerivAt_etaH2D3 (k : ℕ) (x : ℝ) : HasDerivAt (etaH2D3 k) (etaH2D4 k x) x := by
  rcases lt_or_ge k 2 with hk | hk2
  · have ht0 : tH2 k = 0 := by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    simpa [show etaH2D3 k = fun _ ↦ 0 from funext fun _ ↦ by simp [etaH2D3, hk],
      etaH2D4, ht0] using hasDerivAt_const x (0 : ℝ)
  set t := tH2 k; set B := etaH2CoeffB t
  rw [show etaH2D3 k = fun y ↦ (-t ^ 3 * B) * Real.cosh (t * y) + t ^ 3 * Real.sinh (t * y) +
      (t ^ 3 * B) * Real.cos (t * y) + t ^ 3 * Real.sin (t * y) from funext fun y ↦ by
    rw [etaH2D3_of_two_le hk2]; ring]
  convert hasDerivAt_hypTrig t (-t ^ 3 * B) (t ^ 3) (t ^ 3 * B) (t ^ 3) x using 1
  rw [etaH2D4_apply, etaH2_of_two_le hk2]; simp only [etaH2I_apply, etaH2II_apply]; ring

theorem continuous_etaH2 (k : ℕ) : Continuous (etaH2 k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_etaH2 k x).continuousAt
theorem continuous_etaH2D1 (k : ℕ) : Continuous (etaH2D1 k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_etaH2D1 k x).continuousAt
theorem continuous_etaH2D2 (k : ℕ) : Continuous (etaH2D2 k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_etaH2D2 k x).continuousAt
theorem continuous_etaH2D3 (k : ℕ) : Continuous (etaH2D3 k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_etaH2D3 k x).continuousAt
@[simp] theorem etaH2D2_zero_eq_zero (k : ℕ) : etaH2D2 k 0 = 0 := by simp [etaH2D2]
@[simp] theorem etaH2D3_zero_eq_zero (k : ℕ) : etaH2D3 k 0 = 0 := by simp [etaH2D3]

@[simp]
theorem etaH2D2_one_eq_zero (k : ℕ) : etaH2D2 k 1 = 0 := by
  rcases lt_or_ge k 2 with hk | hk2; · simp [etaH2D2, hk]
  have hne : Real.sinh (tH2 k) - Real.sin (tH2 k) ≠ 0 :=
    (sinh_sub_sin_pos_of_pos (by linarith [three_mul_pi_div_two_lt_tH2 hk2, Real.pi_pos])).ne'
  rw [etaH2D2_of_two_le hk2, show etaH2II (tH2 k) 1 = etaH2I (tH2 k) 1 by
    simp only [etaH2II_apply, etaH2I_apply, etaH2CoeffB_apply, mul_one]; field_simp [hne]; ring,
    sub_self, mul_zero]

@[simp]
theorem etaH2D3_one_eq_zero (k : ℕ) : etaH2D3 k 1 = 0 := by
  rcases lt_or_ge k 2 with hk | hk2; · simp [etaH2D3, hk]
  set t := tH2 k
  have hne : Real.sinh t - Real.sin t ≠ 0 :=
    (sinh_sub_sin_pos_of_pos (by linarith [three_mul_pi_div_two_lt_tH2 hk2, Real.pi_pos])).ne'
  rw [etaH2D3_of_two_le hk2, etaH2CoeffB_apply, mul_one]
  have hnum : Real.sinh t - (Real.cosh t - Real.cos t) / (Real.sinh t - Real.sin t) *
      Real.cosh t + Real.sin t +
      (Real.cosh t - Real.cos t) / (Real.sinh t - Real.sin t) * Real.cos t = 0 := by
    field_simp [hne]
    linear_combination -(Real.cosh_sq_sub_sinh_sq t) - (Real.sin_sq_add_cos_sq t) +
      2 * tH2_cosh_mul_cos hk2
  rw [hnum, mul_zero]

private lemma integral_etaH2D2_mul (k l : ℕ) :
    ∫ x in (0 : ℝ)..1, etaH2D2 k x * etaH2D2 l x =
      tH2 k ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 l x := by
  have hint4 : IntervalIntegrable (etaH2D4 k) volume 0 1 := by
    rw [show etaH2D4 k = fun x ↦ tH2 k ^ 4 * etaH2 k x from funext (etaH2D4_apply k)]
    exact ((continuous_etaH2 k).const_mul _).intervalIntegrable 0 1
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_etaH2D3 k x) (fun x _ ↦ hasDerivAt_etaH2 l x)
    hint4 ((continuous_etaH2D1 l).intervalIntegrable 0 1)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_etaH2D2 k x) (fun x _ ↦ hasDerivAt_etaH2D1 l x)
    ((continuous_etaH2D3 k).intervalIntegrable 0 1) ((continuous_etaH2D2 l).intervalIntegrable 0 1)
  simp only [etaH2D3_one_eq_zero, etaH2D3_zero_eq_zero, etaH2D2_one_eq_zero, etaH2D2_zero_eq_zero,
    zero_mul, sub_zero, zero_sub] at hibp1 hibp2
  have h1 : (∫ x in (0 : ℝ)..1, etaH2D4 k x * etaH2 l x) =
      tH2 k ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 l x := by
    simp_rw [etaH2D4_apply, mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  linarith

/-- `L₂((0, 1), dx)`-orthonormality of the `H²(0, 1)` eigenbasis `{etaH2 k}_{k ∈ ℕ}`. -/
theorem etaH2_orthonormal_L2 (k l : ℕ) :
    (∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 l x) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases eq_or_ne k 1 with rfl | hk1
    · have hprod : ∀ x : ℝ, etaH2 1 x * etaH2 1 x = 12 * x ^ 2 - 12 * x + 3 := fun x ↦ by
        rw [etaH2_one]
        linear_combination 4 * (x ^ 2 - x + 1 / 4) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
          (fun y : ℝ ↦ 4 * y ^ 3 - 6 * y ^ 2 + 3 * y) (etaH2 1 x * etaH2 1 x) x := fun x _ ↦ by
        rw [hprod]
        convert (((hasDerivAt_pow 3 x).const_mul 4).fun_sub
          ((hasDerivAt_pow 2 x).const_mul 6)).fun_add ((hasDerivAt_id x).const_mul 3) using 1
        · rfl
        · simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_etaH2 1).mul (continuous_etaH2 1)).intervalIntegrable 0 1)]; norm_num
    · have hk2 : 2 ≤ k := by omega
      set t := tH2 k
      have ht_pos : 0 < t := by linarith [three_mul_pi_div_two_lt_tH2 hk2, Real.pi_pos]
      let E : ℝ → ℝ := fun x ↦
        t ^ 4 * etaH2 k x ^ 2 + etaH2D2 k x ^ 2 - 2 * etaH2D1 k x * etaH2D3 k x
      have hE_deriv : ∀ x : ℝ, HasDerivAt E 0 x := fun x ↦ by
        convert ((((hasDerivAt_etaH2 k x).pow 2).const_mul (t ^ 4)).fun_add
          ((hasDerivAt_etaH2D2 k x).pow 2)).fun_sub
          (((hasDerivAt_etaH2D1 k x).const_mul 2).mul (hasDerivAt_etaH2D3 k x)) using 1
        simp only [etaH2D4_apply]; ring
      have hE_int : ∫ x in (0 : ℝ)..1, E x = 4 * t ^ 4 := by
        have h0 : etaH2 k 0 = 2 := by rw [etaH2_of_two_le hk2]; simp; norm_num
        have hE0 : E 0 = 4 * t ^ 4 := by
          simp only [E, h0, etaH2D2_zero_eq_zero, etaH2D3_zero_eq_zero]; ring
        have hc : ∀ x : ℝ, E x = E 0 := fun x ↦ is_const_of_deriv_eq_zero
          (fun y ↦ (hE_deriv y).differentiableAt) (fun y ↦ (hE_deriv y).deriv) x 0
        rw [intervalIntegral.integral_congr (fun x _ ↦ (hc x).trans hE0)]; simp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ hasDerivAt_etaH2D1 k x) (fun x _ ↦ hasDerivAt_etaH2D2 k x)
        ((continuous_etaH2D2 k).intervalIntegrable 0 1)
        ((continuous_etaH2D3 k).intervalIntegrable 0 1)
      simp only [etaH2D2_one_eq_zero, etaH2D2_zero_eq_zero, mul_zero, sub_self] at hibp
      have hd2_int := integral_etaH2D2_mul k k
      have hc1 : Continuous fun x ↦ t ^ 4 * etaH2 k x ^ 2 :=
        ((continuous_etaH2 k).pow 2).const_mul _
      have hc2 : Continuous fun x ↦ etaH2D2 k x ^ 2 := (continuous_etaH2D2 k).pow 2
      have hc3 : Continuous fun x ↦ 2 * etaH2D1 k x * etaH2D3 k x :=
        ((continuous_etaH2D1 k).const_mul 2).mul (continuous_etaH2D3 k)
      have hc12 : Continuous fun x ↦ t ^ 4 * etaH2 k x ^ 2 + etaH2D2 k x ^ 2 := hc1.add hc2
      have hE_exp : (∫ x in (0 : ℝ)..1, E x) =
          (∫ x in (0 : ℝ)..1, t ^ 4 * etaH2 k x ^ 2) + (∫ x in (0 : ℝ)..1, etaH2D2 k x ^ 2) -
          (∫ x in (0 : ℝ)..1, 2 * etaH2D1 k x * etaH2D3 k x) := by
        dsimp only [E]
        rw [intervalIntegral.integral_sub (hc12.intervalIntegrable 0 1)
          (hc3.intervalIntegrable 0 1),
          intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
      have hI1 : (∫ x in (0 : ℝ)..1, t ^ 4 * etaH2 k x ^ 2) =
          t ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 k x := by
        simp_rw [sq, intervalIntegral.integral_const_mul]
      have hI2 : (∫ x in (0 : ℝ)..1, etaH2D2 k x ^ 2) =
          t ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 k x := by simpa only [sq] using hd2_int
      have hI3 : (∫ x in (0 : ℝ)..1, 2 * etaH2D1 k x * etaH2D3 k x) =
          -2 * (t ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 k x) := by
        rw [show (fun x ↦ 2 * etaH2D1 k x * etaH2D3 k x) =
            fun x ↦ 2 * (etaH2D1 k x * etaH2D3 k x) by ext x; ring,
          intervalIntegral.integral_const_mul]; linarith [hibp, hd2_int]
      exact mul_left_cancel₀ (by positivity : (4 : ℝ) * t ^ 4 ≠ 0) (by linarith)
  · simp only [hkl, ↓reduceIte]
    wlog hlt : k < l generalizing k l
    · rw [intervalIntegral.integral_congr (fun x _ ↦ mul_comm _ _)]
      exact this l k (Ne.symm hkl) (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hkl))
    by_cases hl2 : l < 2
    · have hk0 : k = 0 := by omega
      have hl1 : l = 1 := by omega
      subst hk0 hl1
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
          (fun y : ℝ ↦ Real.sqrt 3 * y ^ 2 - Real.sqrt 3 * y) (etaH2 0 x * etaH2 1 x) x :=
        fun x _ ↦ by
          rw [show etaH2 0 x * etaH2 1 x = 2 * Real.sqrt 3 * x - Real.sqrt 3 by
            rw [etaH2_zero, etaH2_one, one_mul]]
          convert ((hasDerivAt_pow 2 x).const_mul (Real.sqrt 3)).fun_sub
            ((hasDerivAt_id x).const_mul (Real.sqrt 3)) using 1
          · rfl
          · simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_etaH2 0).mul (continuous_etaH2 1)).intervalIntegrable 0 1)]; ring
    · have hl2' : 2 ≤ l := Nat.le_of_not_lt hl2
      have htl_pos : 0 < tH2 l := by linarith [three_mul_pi_div_two_lt_tH2 hl2', Real.pi_pos]
      have hlam_ne : tH2 k ^ 4 ≠ tH2 l ^ 4 := by
        intro heq
        by_cases hk2 : 2 ≤ k
        · have hlt_t := tH2_strictMonoOn (by simp [hk2]) (by simp [hl2']) hlt
          linarith [pow_lt_pow_left₀ hlt_t
            (by linarith [three_mul_pi_div_two_lt_tH2 hk2, Real.pi_pos]) (by norm_num : 4 ≠ 0)]
        · have hk0 : tH2 k = 0 := by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
          rw [hk0, zero_pow (by norm_num)] at heq; exact (pow_pos htl_pos 4).ne heq
      have h1 := integral_etaH2D2_mul k l; have h2 := integral_etaH2D2_mul l k
      have hsym1 : (∫ x in (0 : ℝ)..1, etaH2D2 k x * etaH2D2 l x) =
          ∫ x in (0 : ℝ)..1, etaH2D2 l x * etaH2D2 k x :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      have hsym2 : (∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 l x) =
          ∫ x in (0 : ℝ)..1, etaH2 l x * etaH2 k x :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      have hmul0 : (tH2 k ^ 4 - tH2 l ^ 4) * ∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 l x = 0 := by
        rw [sub_mul, ← h1, hsym1, h2, hsym2, sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hlam_ne)

end Papers.arxiv_2204_04436
