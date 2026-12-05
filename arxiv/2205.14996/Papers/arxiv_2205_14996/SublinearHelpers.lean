module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Analytic and Trigonometric Helpers for Sublinear Polynomial-Floor Walks

This module provides the elementary trigonometric, Gaussian, plateau-difference, and power-sum
estimates supporting Appendix 2 (`lemSUL`) and Section 2 (`prop:SUL`, `thm:beta`) of Bhattacharya
and Volkov (`arXiv:2205.14996`) in `Papers.arxiv_2205_14996.SublinearWalks`.

## Main declarations

- `Papers.arxiv_2205_14996.floorRpowSeq`: 0-based integer step sequence
  `floorRpowSeq β i = ⌊((i + 1 : ℕ) : ℝ) ^ β⌋`.
- `Papers.arxiv_2205_14996.one_le_floorRpowSeq`,
  `Papers.arxiv_2205_14996.floorRpowSeq_mono`,
  `Papers.arxiv_2205_14996.floorRpowSeq_strictMono`: positivity, monotonicity (`0 ≤ β`), and
  strict monotonicity (`1 ≤ β`) of `floorRpowSeq`.

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Section 2 & Appendix 2).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

/-- The 0-based integer weight sequence $a_i = \lfloor (i + 1)^\beta \rfloor$ corresponding to
1-based $a_k = \lfloor k^\beta \rfloor$ ($k \ge 1$). -/
noncomputable def floorRpowSeq (β : ℝ) (i : ℕ) : ℤ :=
  ⌊((i + 1 : ℕ) : ℝ) ^ β⌋

/-- Definitional unfolding of `floorRpowSeq`. -/
theorem floorRpowSeq_def (β : ℝ) (i : ℕ) :
    floorRpowSeq β i = ⌊((i + 1 : ℕ) : ℝ) ^ β⌋ :=
  rfl

/-- Positivity of `floorRpowSeq β i` for `0 ≤ β`. -/
theorem one_le_floorRpowSeq {β : ℝ} (hβ : 0 ≤ β) (i : ℕ) : 1 ≤ floorRpowSeq β i := by
  dsimp [floorRpowSeq]
  rw [Int.le_floor, Int.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ i + 1 by omega)) hβ

/-- Monotonicity of `floorRpowSeq β` for `0 ≤ β`. -/
theorem floorRpowSeq_mono {β : ℝ} (hβ : 0 ≤ β) : Monotone (floorRpowSeq β) := by
  intro i j hij
  dsimp [floorRpowSeq]
  exact Int.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.add_le_add_right hij 1)) hβ)

/-- Strict monotonicity of `floorRpowSeq β` for `1 ≤ β`. -/
theorem floorRpowSeq_strictMono {β : ℝ} (hβ : 1 ≤ β) : StrictMono (floorRpowSeq β) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  dsimp [floorRpowSeq]
  have hx_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have hx_ge1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i + 1 by omega)
  have h1 : (((i + 1 : ℕ) : ℝ) + 1) ^ β =
      (((i + 1 : ℕ) : ℝ) + 1) * (((i + 1 : ℕ) : ℝ) + 1) ^ (β - 1) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp
  have h2 : ((i + 1 : ℕ) : ℝ) ^ (β - 1) ≤ (((i + 1 : ℕ) : ℝ) + 1) ^ (β - 1) :=
    Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith)
  have h3 : ((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (β - 1) = ((i + 1 : ℕ) : ℝ) ^ β := by
    rw [Real.rpow_sub hx_pos, Real.rpow_one]
    field_simp
  have h4 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ (β - 1) := Real.one_le_rpow hx_ge1 (by linarith)
  have hstep : ((i + 1 : ℕ) : ℝ) ^ β + 1 ≤ ((i + 1 + 1 : ℕ) : ℝ) ^ β := by
    have hcast : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  have hfl : ⌊((i + 1 : ℕ) : ℝ) ^ β⌋ + 1 ≤ ⌊((i + 1 + 1 : ℕ) : ℝ) ^ β⌋ := by
    rw [Int.le_floor, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (((i + 1 : ℕ) : ℝ) ^ β)]
  omega

theorem floorRpowSeq_bounds {β : ℝ} (hβ : 0 ≤ β) (i : ℕ) :
    ((i + 1 : ℕ) : ℝ) ^ β - 1 < (floorRpowSeq β i : ℝ) ∧
      (floorRpowSeq β i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ β := by
  have _ := hβ
  dsimp [floorRpowSeq]
  exact ⟨Int.sub_one_lt_floor _, Int.floor_le _⟩

theorem continuous_prod_finset_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
        ext x; rw [Finset.prod_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x by
    rcases le_or_gt 0 u with hu | hu
    · exact hnonneg u hu
    · have h := hnonneg (-u) (by linarith)
      simpa using h
  intro x hx
  have h2 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    (fun z _ ↦ ((Real.hasDerivAt_cos z).sub
      ((hasDerivAt_const z (1 : ℝ)).sub
        ((hasDerivAt_pow 2 z).div_const 2))).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [((Real.hasDerivAt_cos z).sub
        ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2))).deriv]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [interior_Ici] at hz
      linarith [Real.sin_le hz.le])
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [Pi.sub_apply] at h2
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at h2
  linarith

theorem abs_cos_le_exp_neg_half_sq {u : ℝ} (hu : |u| ≤ 1) :
    |Real.cos u| ≤ Real.exp (-u ^ 2 / 2) := by
  have hu2 : u ^ 2 ≤ 1 := by
    have hsq : u ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by rw [abs_one]; exact hu)
    linarith
  have hcos_nonneg : 0 ≤ Real.cos u := by linarith [one_sub_sq_div_two_le_cos u]
  rw [abs_of_nonneg hcos_nonneg]
  have hcos_le : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    have h4 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
      intro x hx
      have h3 : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y := by
        intro y hy
        have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
          (Real.continuous_sin.sub
            (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
          (fun z _ ↦ ((Real.hasDerivAt_sin z).sub
            ((hasDerivAt_id z).sub
              ((hasDerivAt_pow 3 z).div_const 6))).differentiableAt.differentiableWithinAt)
          (fun z _ ↦ by
            rw [((Real.hasDerivAt_sin z).sub
              ((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6))).deriv]
            simp only [Nat.cast_ofNat, Nat.reduceSub]
            linarith [one_sub_sq_div_two_le_cos z])
          (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
        dsimp only [Pi.sub_apply, id_eq] at h
        simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, sub_self] at h
        linarith
      have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
          ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
        (fun z _ ↦ ((((hasDerivAt_const z (1 : ℝ)).sub
          ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 4 z).div_const 24)).sub
          (Real.hasDerivAt_cos z)).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ by
          rw [((((hasDerivAt_const z (1 : ℝ)).sub
            ((hasDerivAt_pow 2 z).div_const 2)).add
            ((hasDerivAt_pow 4 z).div_const 24)).sub (Real.hasDerivAt_cos z)).deriv]
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
          rw [interior_Ici] at hz
          linarith [h3 z hz.le])
        (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
      dsimp only [Pi.sub_apply, Pi.add_apply] at h
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
        add_zero, Real.cos_zero, sub_self] at h
      linarith
    rcases le_or_gt 0 u with hu0 | hu0
    · exact h4 u hu0
    · have h := h4 (-u) (by linarith)
      have hneg4 : (-u) ^ 4 = u ^ 4 := by ring
      rw [Real.cos_neg, neg_sq, hneg4] at h
      exact h
  have hexp_ge : 1 - u ^ 2 / 2 + u ^ 4 / 24 ≤ Real.exp (-u ^ 2 / 2) := by
    have hq : 1 - u ^ 2 / 4 ≤ Real.exp (-u ^ 2 / 4) := by
      have := Real.add_one_le_exp (-u ^ 2 / 4)
      linarith
    have hq_nonneg : 0 ≤ 1 - u ^ 2 / 4 := by linarith
    have hsq_exp : (1 - u ^ 2 / 4) ^ 2 ≤ Real.exp (-u ^ 2 / 2) := by
      have hexp2 : Real.exp (-u ^ 2 / 4) * Real.exp (-u ^ 2 / 4) = Real.exp (-u ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [sq, ← hexp2]
      exact mul_self_le_mul_self hq_nonneg hq
    have hu4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u ^ 2)]
  linarith

theorem exp_neg_half_sq_sub_quartic_le_cos {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.exp (-u ^ 2 / 2 - u ^ 4) ≤ Real.cos u := by
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have hsq : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hu)
    linarith
  have h1 : Real.exp (-u ^ 2 / 2 - u ^ 4) ≤ 1 - u ^ 2 / 2 := by
    have h_eq : -u ^ 2 / 2 - u ^ 4 = -(u ^ 2 / 2 + u ^ 4) := by ring
    rw [h_eq, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hexp := Real.add_one_le_exp (u ^ 2 / 2 + u ^ 4)
    have hnonneg : 0 ≤ 1 - u ^ 2 / 2 := by linarith
    have hu4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    have hu4_le : u ^ 4 ≤ 1 / 16 := by
      rw [hu4]
      nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  exact le_trans h1 (one_sub_sq_div_two_le_cos u)

theorem intervalIntegral_abs_prod_cos_symm (a : ℕ → ℤ) (n : ℕ) :
    ∫ t in (-Real.pi)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| =
      4 * ∫ t in (0 : ℝ)..(Real.pi / 2), ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| := by
  let f : ℝ → ℝ := fun t ↦ ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))|
  have hf_cont : Continuous f :=
    continuous_prod_finset_sub (Finset.range n) _ fun k _ ↦
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    dsimp [f]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [neg_mul, Real.cos_neg]
  have hf_pi_sub : ∀ t : ℝ, f (Real.pi - t) = f t := fun t ↦ by
    dsimp [f]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have harg : (Real.pi - t) * (a k : ℝ) = (a k : ℝ) * Real.pi - t * (a k : ℝ) := by ring
    rw [harg, Real.cos_int_mul_pi_sub, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h_split1 : ∫ t in (-Real.pi)..Real.pi, f t =
      (∫ t in (-Real.pi)..0, f t) + ∫ t in (0 : ℝ)..Real.pi, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have h_neg_part : ∫ t in (-Real.pi)..0, f t = ∫ t in (0 : ℝ)..Real.pi, f t := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hcomp
    exact (intervalIntegral.integral_congr fun t _ ↦ (hf_even t).symm).trans hcomp
  have h_split2 : ∫ t in (0 : ℝ)..Real.pi, f t =
      (∫ t in (0 : ℝ)..(Real.pi / 2), f t) + ∫ t in (Real.pi / 2)..Real.pi, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have h_half_part : ∫ t in (Real.pi / 2)..Real.pi, f t = ∫ t in (0 : ℝ)..(Real.pi / 2), f t := by
    have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
    have hpi_half : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hpi_half] at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun t _ ↦ hf_pi_sub t)
  linarith

theorem tendsto_integral_exp_neg_sq :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.exp (-x ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
  have hg_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Set.Ioi 0) := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq zero_lt_one
    simpa using h1.integrableOn (s := Set.Ioi 0)
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  rw [← hval]
  have h_eq_set : ∀ᶠ R : ℝ in atTop,
      (∫ x in (0 : ℝ)..R, Real.exp (-x ^ 2)) =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc 0 R).indicator (fun y ↦ Real.exp (-y ^ 2)) x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 R = Set.Ioc 0 R :=
      Set.inter_eq_right.mpr (fun _ hx ↦ hx.1)
    rw [intervalIntegral.integral_of_le hR]
    conv_lhs => rw [← hinter]
    rw [← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine Tendsto.congr' (Eventually.mono h_eq_set fun R h ↦ h.symm) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ Real.exp (-x ^ 2)) ?_ ?_ hg_int ?_
  · exact Eventually.of_forall fun R ↦
      (Real.continuous_exp.comp (continuous_pow 2).neg).aestronglyMeasurable.indicator
        measurableSet_Ioc
  · refine Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _)]
    unfold Set.indicator
    split_ifs
    · exact le_rfl
    · exact Real.exp_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with R hR
    simp [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hR⟩)]

theorem tendsto_sum_sq_floorRpowSeq {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 2) / (n : ℝ) ^ (2 * β + 1))
      atTop (𝓝 (1 / (2 * β + 1))) := by
  have h2β_pos : 0 < 2 * β + 1 := by linarith
  have h_upper_rpow : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) ^ (2 * β + 1) / (2 * β + 1) := by
    intro n _
    have hsum_le : ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 ≤
        ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (2 * β) := by
      have h_each : ∀ k ∈ Finset.range n,
          (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 ≤
            ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (2 * β) := by
        intro k _
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 1 ≤ k + 2 by omega)
        have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (2 * β))
            (Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
          intro x _
          exact (Real.continuousAt_rpow_const x (2 * β)
            (Or.inr (by linarith))).continuousWithinAt
        have hcont_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * β)) volume
            ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := hcont.intervalIntegrable
        have hint := intervalIntegral.integral_mono_on hle
          ((continuous_const (y := (((k + 1 : ℕ) : ℝ) ^ β) ^ 2)).intervalIntegrable _ _)
          hcont_int fun x hx ↦ ?_
        · simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
          have hdiff : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [hdiff, one_mul] at hint
          exact hint
        · rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ β) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm β 2]
          exact Real.rpow_le_rpow (by positivity) hx.1 (by positivity)
      calc ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2
          ≤ ∑ k ∈ Finset.range n,
              ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (2 * β) :=
            Finset.sum_le_sum h_each
        _ = ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (2 * β) := by
            clear * - hβ
            induction n with
            | zero => simp
            | succ m ihm =>
                rw [Finset.sum_range_succ, ihm]
                have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (2 * β))
                    (Set.Icc 1 ((m + 2 : ℕ) : ℝ)) := by
                  intro x _
                  exact (Real.continuousAt_rpow_const _ _
                    (Or.inr (by linarith))).continuousWithinAt
                have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show 1 ≤ m + 1 by omega)
                have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (show m + 1 ≤ m + 2 by omega)
                have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  ((hcont.mono (Set.Icc_subset_Icc_right hm2)).intervalIntegrable_of_Icc h1m)
                  ((hcont.mono (Set.Icc_subset_Icc_left h1m)).intervalIntegrable_of_Icc hm2)
                have htop : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
                  push_cast; ring
                rw [htop]
                exact hadj
    have hint_val : ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (2 * β) =
        (((n + 1 : ℕ) : ℝ) ^ (2 * β + 1) - 1) / (2 * β + 1) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp
    linarith [div_le_div_of_nonneg_right
      (show ((n + 1 : ℕ) : ℝ) ^ (2 * β + 1) - 1 ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * β + 1) by linarith)
      h2β_pos.le]
  have h_lower_rpow : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (2 * β + 1) / (2 * β + 1) ≤
        ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 := by
    intro n _
    have hint_le : ∫ x in (0 : ℝ)..(n : ℝ), x ^ (2 * β) ≤
        ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 := by
      have h_each : ∀ k ∈ Finset.range n,
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (2 * β) ≤
            (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 := by
        intro k _
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ k + 1 by omega)
        have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (2 * β))
            (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
          intro x _
          exact (Real.continuousAt_rpow_const x (2 * β)
            (Or.inr (by linarith))).continuousWithinAt
        have hcont_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * β)) volume
            (k : ℝ) ((k + 1 : ℕ) : ℝ) := hcont.intervalIntegrable_of_Icc hle
        have hint := intervalIntegral.integral_mono_on hle
          hcont_int
          ((continuous_const (y := (((k + 1 : ℕ) : ℝ) ^ β) ^ 2)).intervalIntegrable _ _)
          fun x hx ↦ ?_
        · simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
          have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
          rw [hdiff, one_mul] at hint
          exact hint
        · rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ β) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm β 2]
          exact Real.rpow_le_rpow (le_trans (Nat.cast_nonneg k) hx.1) hx.2 (by positivity)
      calc ∫ x in (0 : ℝ)..(n : ℝ), x ^ (2 * β)
          = ∑ k ∈ Finset.range n, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (2 * β) := by
              clear * - hβ
              induction n with
              | zero => simp
              | succ m ihm =>
                  rw [Finset.sum_range_succ, ← ihm]
                  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (2 * β))
                      (Set.Icc 0 ((m + 1 : ℕ) : ℝ)) := by
                    intro x _
                    exact (Real.continuousAt_rpow_const x (2 * β)
                      (Or.inr (by linarith))).continuousWithinAt
                  have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show m ≤ m + 1 by omega)
                  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                    ((hcont.mono (Set.Icc_subset_Icc_right hm1)).intervalIntegrable_of_Icc
                      (Nat.cast_nonneg m))
                    ((hcont.mono
                      (Set.Icc_subset_Icc_left (Nat.cast_nonneg m))).intervalIntegrable_of_Icc
                      hm1)
                  exact hadj.symm
        _ ≤ ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 := Finset.sum_le_sum h_each
    have hint_val : ∫ x in (0 : ℝ)..(n : ℝ), x ^ (2 * β) = (n : ℝ) ^ (2 * β + 1) / (2 * β + 1) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow (by linarith : 2 * β + 1 ≠ 0)]
    linarith
  have h_diff_bound : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 -
        ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 2 ≤
          2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β := by
    intro n _
    rw [← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) ^ β) ^ 2 - ((floorRpowSeq β k : ℝ)) ^ 2)
        ≤ ∑ _k ∈ Finset.range n, 2 * ((n + 1 : ℕ) : ℝ) ^ β := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          obtain ⟨hlo, hhi⟩ := floorRpowSeq_bounds hβ.le k
          have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
            exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ.le k)
          have hr_le : ((k + 1 : ℕ) : ℝ) ^ β ≤ ((n + 1 : ℕ) : ℝ) ^ β :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hβ.le
          nlinarith
      _ = 2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h_ratio_upper : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ (2 * β + 1) / (2 * β + 1)) / (n : ℝ) ^ (2 * β + 1))
      atTop (𝓝 (1 / (2 * β + 1))) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      push_cast; field_simp
    have hrpow := (hbase.rpow_const (p := 2 * β + 1) (Or.inl one_ne_zero)).div_const (2 * β + 1)
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.div_rpow (by positivity) hn_pos.le]
    ring
  have h_err_tendsto : Tendsto (fun n : ℕ ↦
      (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β) / (n : ℝ) ^ (2 * β + 1))
      atTop (𝓝 0) := by
    have h_bound : Tendsto (fun n : ℕ ↦ (2 * (2 : ℝ) ^ β) * (n : ℝ) ^ (-β)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul
        (2 * (2 : ℝ) ^ β)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bound
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * (n : ℝ) ^ β := by
      rw [← Real.mul_rpow (by norm_num) hn_pos.le]
      exact Real.rpow_le_rpow (by positivity) hn1_le hβ.le
    have hsplit : (n : ℝ) ^ (2 * β + 1) = (n : ℝ) * (n : ℝ) ^ β * (n : ℝ) ^ β := by
      have heq : 2 * β + 1 = 1 + β + β := by ring
      rw [heq, Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]
    calc (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β) / (n : ℝ) ^ (2 * β + 1)
        ≤ (2 * (n : ℝ) * ((2 : ℝ) ^ β * (n : ℝ) ^ β)) / ((n : ℝ) * (n : ℝ) ^ β * (n : ℝ) ^ β) := by
          rw [hsplit]
          exact div_le_div_of_nonneg_right (by gcongr) (by positivity)
      _ = (2 * (2 : ℝ) ^ β) * (n : ℝ) ^ (-β) := by
          rw [Real.rpow_neg hn_pos.le]
          have h1 : (n : ℝ) ≠ 0 := hn_pos.ne'
          have h2 : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn_pos β).ne'
          field_simp
  have h_lower_lim : Tendsto (fun n : ℕ ↦
      (1 / (2 * β + 1)) - (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β) / (n : ℝ) ^ (2 * β + 1))
      atTop (𝓝 (1 / (2 * β + 1))) := by
    simpa using tendsto_const_nhds.sub h_err_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim h_ratio_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_pos : 0 < (n : ℝ) ^ (2 * β + 1) := Real.rpow_pos_of_pos hn_pos _
    have h1 := h_lower_rpow n hn
    have h2 := h_diff_bound n hn
    have h4 : 1 / (2 * β + 1) =
        ((n : ℝ) ^ (2 * β + 1) / (2 * β + 1)) / (n : ℝ) ^ (2 * β + 1) := by
      field_simp
    rw [h4, div_sub_div_same, div_le_div_iff_of_pos_right hden_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_pos : 0 < (n : ℝ) ^ (2 * β + 1) := Real.rpow_pos_of_pos hn_pos _
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hle_sum : ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 2 ≤
        ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ β) ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
        exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ.le k)
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg ha_nonneg, abs_of_nonneg (by positivity)]
        exact (floorRpowSeq_bounds hβ.le k).2)
    exact le_trans hle_sum (h_upper_rpow n hn)

theorem prod_le_mean_pow {n : ℕ} (hn : 1 ≤ n) {y : ℕ → ℝ} (hy : ∀ k < n, 0 ≤ y k) :
    ∏ k ∈ Finset.range n, y k ≤ ((∑ k ∈ Finset.range n, y k) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hex0 : ∃ k < n, y k = 0
  · obtain ⟨k₀, hk₀, hy0⟩ := hex0
    have hprod0 : ∏ k ∈ Finset.range n, y k = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hk₀) hy0
    rw [hprod0]
    exact pow_nonneg (div_nonneg (Finset.sum_nonneg fun k hk ↦ hy k (Finset.mem_range.mp hk))
      hn_pos.le) n
  push Not at hex0
  have hy_pos : ∀ k < n, 0 < y k := fun k hk ↦ lt_of_le_of_ne (hy k hk) (Ne.symm (hex0 k hk))
  let μ : ℝ := (∑ k ∈ Finset.range n, y k) / (n : ℝ)
  have hμ_pos : 0 < μ := div_pos
    (Finset.sum_pos (fun k hk ↦ hy_pos k (Finset.mem_range.mp hk))
      ⟨0, Finset.mem_range.mpr hn⟩) hn_pos
  have hprod_div : (∏ k ∈ Finset.range n, y k) / μ ^ n ≤ 1 := by
    have heq : (∏ k ∈ Finset.range n, y k) / μ ^ n = ∏ k ∈ Finset.range n, (y k / μ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [heq]
    have hprod_exp : ∏ k ∈ Finset.range n, (y k / μ) ≤
        ∏ k ∈ Finset.range n, Real.exp (y k / μ - 1) := by
      have hind : ∀ s : Finset ℕ, (∀ k ∈ s, 0 ≤ y k / μ) →
          ∏ k ∈ s, (y k / μ) ≤ ∏ k ∈ s, Real.exp (y k / μ - 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
            intro hs
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul
              (by linarith [Real.add_one_le_exp (y a / μ - 1)])
              (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
              (Finset.prod_nonneg fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
              (Real.exp_nonneg _)
      exact hind (Finset.range n) fun k hk ↦ div_nonneg (hy k (Finset.mem_range.mp hk)) hμ_pos.le
    rw [← Real.exp_sum] at hprod_exp
    have hsum0 : ∑ k ∈ Finset.range n, (y k / μ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have hsum_y : ∑ i ∈ Finset.range n, y i ≠ 0 :=
        (Finset.sum_pos (fun k hk ↦ hy_pos k (Finset.mem_range.mp hk))
          ⟨0, Finset.mem_range.mpr hn⟩).ne'
      dsimp [μ]
      field_simp; ring
    rwa [hsum0, Real.exp_zero] at hprod_exp
  rwa [div_le_one (pow_pos hμ_pos n)] at hprod_div

theorem abs_sum_cos_two_mul_le {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi / 2)
    (P Q : ℕ) (hPQ : P ≤ Q) :
    |∑ m ∈ Finset.Icc P Q, Real.cos (2 * t * (m : ℝ))| ≤ Real.pi / (2 * t) := by
  have hsin_ge : (2 / Real.pi) * t ≤ Real.sin t := Real.mul_le_sin ht0.le htpi
  have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hsin_ge
  have h_tele : ∀ m : ℕ,
      2 * Real.sin t * Real.cos (2 * t * (m : ℝ)) =
        Real.sin (t * (2 * (m : ℝ) + 1)) - Real.sin (t * (2 * (m : ℝ) - 1)) := by
    intro m
    have h1 := Real.sin_add (2 * t * (m : ℝ)) t
    have h2 := Real.sin_sub (2 * t * (m : ℝ)) t
    have ha1 : 2 * t * (m : ℝ) + t = t * (2 * (m : ℝ) + 1) := by ring
    have ha2 : 2 * t * (m : ℝ) - t = t * (2 * (m : ℝ) - 1) := by ring
    rw [ha1] at h1
    rw [ha2] at h2
    linarith
  have h_sum_id :
      2 * Real.sin t * ∑ m ∈ Finset.Icc P Q, Real.cos (2 * t * (m : ℝ)) =
        Real.sin (t * (2 * (Q : ℝ) + 1)) - Real.sin (t * (2 * (P : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    simp_rw [h_tele]
    induction Q, hPQ using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : P ≤ k + 1), ih]
        push_cast; ring_nf
  have habs_num :
      |Real.sin (t * (2 * (Q : ℝ) + 1)) - Real.sin (t * (2 * (P : ℝ) - 1))| ≤ 2 := by
    calc |Real.sin (t * (2 * (Q : ℝ) + 1)) - Real.sin (t * (2 * (P : ℝ) - 1))|
        ≤ |Real.sin (t * (2 * (Q : ℝ) + 1))| + |Real.sin (t * (2 * (P : ℝ) - 1))| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have h1 : |∑ m ∈ Finset.Icc P Q, Real.cos (2 * t * (m : ℝ))| ≤ 1 / Real.sin t := by
    rw [le_div_iff₀ hsin_pos, mul_comm]
    have h2 : |2 * Real.sin t * ∑ m ∈ Finset.Icc P Q, Real.cos (2 * t * (m : ℝ))| =
        2 * Real.sin t * |∑ m ∈ Finset.Icc P Q, Real.cos (2 * t * (m : ℝ))| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    linarith [h_sum_id ▸ habs_num]
  have h2 : 1 / Real.sin t ≤ Real.pi / (2 * t) := by
    rw [div_le_div_iff₀ hsin_pos (by positivity)]
    have : (2 / Real.pi * t) * Real.pi = 2 * t := by field_simp
    nlinarith [Real.pi_pos]
  exact le_trans h1 h2

theorem rpow_plateau_diff_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / β) * (m : ℝ) ^ (1 / β - 1) - 1 ≤
      ((Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) - Nat.ceil ((m : ℝ) ^ (1 / β)) : ℕ) : ℝ) ∧
    ((Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) - Nat.ceil ((m : ℝ) ^ (1 / β)) : ℕ) : ℝ) ≤
      (1 / β) * ((m + 1 : ℕ) : ℝ) ^ (1 / β - 1) + 1 := by
  have hinv_gt1 : 1 < 1 / β := one_lt_one_div hβ0 hβ1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ m)
  have hrpow_mono : (m : ℝ) ^ (1 / β) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / β) :=
    Real.rpow_le_rpow hm_pos.le hm1_le (by positivity)
  have hceil_mono : Nat.ceil ((m : ℝ) ^ (1 / β)) ≤ Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) :=
    Nat.ceil_mono hrpow_mono
  rw [Nat.cast_sub hceil_mono]
  have hlt_m : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h_mvt : ∃ ξ ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      ((m + 1 : ℕ) : ℝ) ^ (1 / β) - (m : ℝ) ^ (1 / β) =
        (1 / β) * ξ ^ (1 / β - 1) * (((m + 1 : ℕ) : ℝ) - (m : ℝ)) := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / β))
      (fun x : ℝ ↦ (1 / β) * x ^ (1 / β - 1)) hlt_m
      (fun x hx ↦ (Real.continuousAt_rpow_const x (1 / β)
        (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm_pos hx.1).ne'))
    exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hlt_m.ne')).mp hslope).symm⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := h_mvt
  have hdiff1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hdiff1, mul_one] at hξ_eq
  have hderiv_lo : (1 / β) * (m : ℝ) ^ (1 / β - 1) ≤ (1 / β) * ξ ^ (1 / β - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hξ.1.le (by linarith)) (by positivity)
  have hderiv_hi : (1 / β) * ξ ^ (1 / β - 1) ≤ (1 / β) * ((m + 1 : ℕ) : ℝ) ^ (1 / β - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (lt_trans hm_pos hξ.1).le hξ.2.le
      (by linarith)) (by positivity)
  have hc1_lo : ((m + 1 : ℕ) : ℝ) ^ (1 / β) ≤
      (Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) : ℝ) := Nat.le_ceil _
  have hc1_hi : (Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 / β) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0_lo : (m : ℝ) ^ (1 / β) ≤ (Nat.ceil ((m : ℝ) ^ (1 / β)) : ℝ) := Nat.le_ceil _
  have hc0_hi : (Nat.ceil ((m : ℝ) ^ (1 / β)) : ℝ) ≤ (m : ℝ) ^ (1 / β) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  exact ⟨by linarith, by linarith⟩

theorem one_sub_beta_rpow_ge_third {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 / 3 : ℝ) ≤ (1 - β) ^ (1 / β - 1) := by
  have h1β_pos : 0 < 1 - β := by linarith
  have hexp_eq : (1 - β) ^ (1 / β - 1) = Real.exp ((1 / β - 1) * Real.log (1 - β)) := by
    rw [Real.rpow_def_of_pos h1β_pos, mul_comm]
  have hlog_ge : -(β / (1 - β)) ≤ Real.log (1 - β) := by
    have hinv_pos : 0 < 1 / (1 - β) := one_div_pos.mpr h1β_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - β)⁻¹ - 1 = β / (1 - β) := by field_simp; ring
    linarith
  have harg_ge : -1 ≤ (1 / β - 1) * Real.log (1 - β) := by
    have hpos : 0 < 1 / β - 1 := by
      have : 1 < 1 / β := one_lt_one_div hβ0 hβ1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hpos.le
    have hid : (1 / β - 1) * (-(β / (1 - β))) = -1 := by field_simp
    linarith
  have h3_le_exp1 : Real.exp 1 ≤ 3 := by
    have heighth : (7 / 8 : ℝ) * Real.exp (1 / 8) ≤ 1 := by
      have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1
      linarith
    have he_le : Real.exp (1 / 8) ≤ 8 / 7 := by linarith
    have heq1 : Real.exp 1 = (Real.exp (1 / 8)) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq1]
    have h8 : (8 / 7 : ℝ) ^ 8 ≤ 3 := by norm_num
    exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg _) he_le 8) h8
  have hthird : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  rw [hexp_eq]
  exact le_trans hthird (Real.exp_le_exp.mpr harg_ge)

theorem exp_neg_pow_mul_rpow_tendsto_zero {c p A : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ A * Real.exp (-c * (n : ℝ) ^ p)) atTop (𝓝 0) := by
  let M : ℕ := Nat.ceil ((max A 0 + 1) / p) + 1
  have hMp : max A 0 + 1 ≤ (M : ℝ) * p := by
    have h1 : (max A 0 + 1) / p ≤ (M : ℝ) := by
      have := Nat.le_ceil ((max A 0 + 1) / p)
      dsimp [M]; push_cast; linarith
    exact (div_le_iff₀ hp).mp h1
  have h_dom : Tendsto (fun n : ℕ ↦ ((M.factorial : ℝ) / c ^ M) * (n : ℝ) ^ (-1 : ℝ))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop).const_mul
      ((M.factorial : ℝ) / c ^ M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := c * (n : ℝ) ^ p
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hexp_le : Real.exp (-u) ≤ (M.factorial : ℝ) / u ^ M := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos M)]
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le (M + 1)
    have hterm := Finset.single_le_sum (f := fun j ↦ u ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
    have hM_le : u ^ M / (M.factorial : ℝ) ≤ Real.exp u := le_trans hterm hsum
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))).mp hM_le
    linarith
  have hu_pow : u ^ M = c ^ M * (n : ℝ) ^ ((M : ℝ) * p) := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ p) M, ← Real.rpow_mul hn_pos.le, mul_comm p]
  have hpow_le : (n : ℝ) ^ A ≤ (n : ℝ) ^ ((M : ℝ) * p - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [le_max_left A 0])
  have h_exp_eq : -c * (n : ℝ) ^ p = -u := by dsimp [u]; ring
  rw [h_exp_eq]
  calc (n : ℝ) ^ A * Real.exp (-u)
      ≤ (n : ℝ) ^ ((M : ℝ) * p - 1) * ((M.factorial : ℝ) / u ^ M) :=
        mul_le_mul hpow_le hexp_le (Real.exp_nonneg _) (by positivity)
    _ = ((M.factorial : ℝ) / c ^ M) * ((n : ℝ) ^ ((M : ℝ) * p - 1) / (n : ℝ) ^ ((M : ℝ) * p)) := by
        rw [hu_pow]; ring
    _ = ((M.factorial : ℝ) / c ^ M) * (n : ℝ) ^ (-1 : ℝ) := by
        congr 1
        rw [← Real.rpow_sub hn_pos]
        congr 1; ring

end Papers.arxiv_2205_14996
