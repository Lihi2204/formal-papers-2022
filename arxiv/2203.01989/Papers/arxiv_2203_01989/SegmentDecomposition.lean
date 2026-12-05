module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.MainEstimates

import Mathlib.MeasureTheory.Integral.Prod

/-!
# 6-Segment Partition and 36-Rectangle 2D Kernel Decomposition

This module extends the 5-segment half-step integral decomposition on $(\pi / m, \pi)$ from
`MainEstimates` to a 6-segment partition of $(0, \pi)$, establishes uniform 1D weight domination
`segGrowthBound` on each segment, and decomposes 2D double kernel integrals over $(0, \pi)^2$
into a $6 \times 6$ sum of rectangle integrals (`double_kernel_integral_eq`).

## Main declarations

* `fullSegA`, `fullSegB`, `fullSegW`, `fullSegOp`, `fullSeg_kernel_integral_eq`: 6-segment
  decomposition of $\int_0^\pi F(t) K_{m, 2am}(t)\,dt$.
* `segGrowthBound`, `segGrowthBound_nonneg`, `segGrowthBound_integrableOn`,
  `integral_segGrowthBound_le`, `abs_fullSegW_le_segGrowthBound`: uniform 1D segment domination.
* `segComb2D`, `segComb2D_aemeas`, `segComb2D_memLp`, `double_kernel_integral_eq`: 36-rectangle
  2D kernel decomposition.

## Source correspondence

Corresponds to Section 4 (eqs. (14)–(23) and (b1)–(b13), lines 639–1854) of `arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. 6-Segment Partition of `(0, π)` -/

/-- Left endpoints of the 6 segments covering `(0, π)` (`0..4` on `(h, π)`, `5` on `(0, h)`). -/
def fullSegA (h : ℝ) : Fin 6 → ℝ
  | 0 => h
  | 1 => h
  | 2 => h
  | 3 => 0
  | 4 => Real.pi - h
  | 5 => 0

/-- Right endpoints of the 6 segments covering `(0, π)`. -/
def fullSegB (h : ℝ) : Fin 6 → ℝ
  | 0 => Real.pi
  | 1 => Real.pi
  | 2 => Real.pi
  | 3 => h
  | 4 => Real.pi
  | 5 => h

/-- Kernel weights for the 6 segments covering `(0, π)`. -/
def fullSegW (m a : ℕ) : Fin 6 → ℝ → ℝ
  | 0 => fun t ↦ K1D m a t - N1D m a t / t ^ 2
  | 1 => fun t ↦ (1 / 2 : ℝ) * (N1D m a t / t ^ 2)
  | 2 => fun t ↦ (1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + Real.pi / m) ^ 2)
  | 3 => fun t ↦ -(1 / 2 : ℝ) * (N1D m a t / (t + Real.pi / m) ^ 2)
  | 4 => fun t ↦ (1 / 2 : ℝ) * (N1D m a t / (t + Real.pi / m) ^ 2)
  | 5 => fun t ↦ K1D m a t

/-- Function transformation for each of the 6 segments covering `(0, π)`. -/
def fullSegOp (h : ℝ) (F : ℝ → ℝ) : Fin 6 → ℝ → ℝ
  | 0 => fun t ↦ F t
  | 1 => fun t ↦ F t - F (t + h)
  | 2 => fun t ↦ F (t + h)
  | 3 => fun t ↦ F (t + h)
  | 4 => fun t ↦ F (t + h)
  | 5 => fun t ↦ F t

@[simp] theorem fullSegA_0 (h : ℝ) : fullSegA h 0 = h := by rfl
@[simp] theorem fullSegA_1 (h : ℝ) : fullSegA h 1 = h := by rfl
@[simp] theorem fullSegA_2 (h : ℝ) : fullSegA h 2 = h := by rfl
@[simp] theorem fullSegA_3 (h : ℝ) : fullSegA h 3 = 0 := by rfl
@[simp] theorem fullSegA_4 (h : ℝ) : fullSegA h 4 = Real.pi - h := by rfl
@[simp] theorem fullSegA_5 (h : ℝ) : fullSegA h 5 = 0 := by rfl

@[simp] theorem fullSegB_0 (h : ℝ) : fullSegB h 0 = Real.pi := by rfl
@[simp] theorem fullSegB_1 (h : ℝ) : fullSegB h 1 = Real.pi := by rfl
@[simp] theorem fullSegB_2 (h : ℝ) : fullSegB h 2 = Real.pi := by rfl
@[simp] theorem fullSegB_3 (h : ℝ) : fullSegB h 3 = h := by rfl
@[simp] theorem fullSegB_4 (h : ℝ) : fullSegB h 4 = Real.pi := by rfl
@[simp] theorem fullSegB_5 (h : ℝ) : fullSegB h 5 = h := by rfl

@[simp] theorem fullSegOp_0 (h : ℝ) (F : ℝ → ℝ) : fullSegOp h F 0 = fun t ↦ F t := by rfl
@[simp] theorem fullSegOp_1 (h : ℝ) (F : ℝ → ℝ) :
    fullSegOp h F 1 = fun t ↦ F t - F (t + h) := by rfl
@[simp] theorem fullSegOp_2 (h : ℝ) (F : ℝ → ℝ) : fullSegOp h F 2 = fun t ↦ F (t + h) := by rfl
@[simp] theorem fullSegOp_3 (h : ℝ) (F : ℝ → ℝ) : fullSegOp h F 3 = fun t ↦ F (t + h) := by rfl
@[simp] theorem fullSegOp_4 (h : ℝ) (F : ℝ → ℝ) : fullSegOp h F 4 = fun t ↦ F (t + h) := by rfl
@[simp] theorem fullSegOp_5 (h : ℝ) (F : ℝ → ℝ) : fullSegOp h F 5 = fun t ↦ F t := by rfl

@[simp] theorem fullSegW_0 (m a : ℕ) :
    fullSegW m a 0 = fun t ↦ K1D m a t - N1D m a t / t ^ 2 := by rfl
@[simp] theorem fullSegW_1 (m a : ℕ) :
    fullSegW m a 1 = fun t ↦ (1 / 2 : ℝ) * (N1D m a t / t ^ 2) := by rfl
@[simp] theorem fullSegW_2 (m a : ℕ) :
    fullSegW m a 2 = fun t ↦ (1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + Real.pi / m) ^ 2) := by
  rfl
@[simp] theorem fullSegW_3 (m a : ℕ) :
    fullSegW m a 3 = fun t ↦ -(1 / 2 : ℝ) * (N1D m a t / (t + Real.pi / m) ^ 2) := by rfl
@[simp] theorem fullSegW_4 (m a : ℕ) :
    fullSegW m a 4 = fun t ↦ (1 / 2 : ℝ) * (N1D m a t / (t + Real.pi / m) ^ 2) := by rfl
@[simp] theorem fullSegW_5 (m a : ℕ) :
    fullSegW m a 5 = fun t ↦ K1D m a t := by rfl

theorem fullSegA_le_fullSegB {m : ℕ} (hm : 0 < m) (i : Fin 6) :
    fullSegA (Real.pi / m) i ≤ fullSegB (Real.pi / m) i := by
  have hpi := Real.pi_pos
  have hh_pos : 0 < Real.pi / m := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh_le : Real.pi / m ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  fin_cases i <;> dsimp only [fullSegA, fullSegB] <;> linarith

/-- `K1D m a` is `AEStronglyMeasurable` on `(0, π]`. -/
theorem aestronglyMeasurable_K1D_Ioc (m a : ℕ) :
    AEStronglyMeasurable (K1D m a) (volume.restrict (Ioc 0 Real.pi)) := by
  have hunion : Ioc (0 : ℝ) Real.pi = ⋃ k : ℕ, Icc (Real.pi / ((k : ℝ) + 1)) Real.pi := by
    ext t
    simp only [mem_Ioc, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨ht0, htpi⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / t)
      refine ⟨k, ?_, htpi⟩
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.pi < (k : ℝ) * t := (div_lt_iff₀ ht0).mp hk
      nlinarith [ht0]
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨lt_of_lt_of_le (by positivity) hk1, hk2⟩
  rw [hunion, aestronglyMeasurable_iUnion_iff]
  intro k
  exact (K1D_continuousOn_Icc (by positivity) m a).aestronglyMeasurable measurableSet_Icc

theorem fullSeg_kernel_integral_eq {m a : ℕ} (hm : 0 < m) (ha : 0 < a) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 (2 * Real.pi)) :
    ∫ t in (0)..Real.pi, F t * K1D m a t =
      ∑ i : Fin 6, ∫ t in fullSegA (Real.pi / m) i..fullSegB (Real.pi / m) i,
        fullSegOp (Real.pi / m) F i t * fullSegW m a i t := by
  have hpi := Real.pi_pos
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  have hF_Ioc : IntegrableOn F (Ioc 0 Real.pi) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hF).mono_set ?_
    exact Ioc_subset_Ioc_right (by linarith)
  have hFK_Ioc : IntegrableOn (fun t ↦ F t * K1D m a t) (Ioc 0 Real.pi) := by
    have hmul := hF_Ioc.bdd_mul (aestronglyMeasurable_K1D_Ioc m a)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact abs_K1D_le_small ha m ht.1 ht.2)
    exact hmul.congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hadj : ∫ t in (0)..Real.pi, F t * K1D m a t =
      (∫ t in (0)..h, F t * K1D m a t) + (∫ t in h..Real.pi, F t * K1D m a t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mpr
        (hFK_Ioc.mono_set (Ioc_subset_Ioc_right hh_le_pi)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_le_pi).mpr
        (hFK_Ioc.mono_set (Ioc_subset_Ioc_left hh_pos.le)))).symm
  have hF_sub : IntervalIntegrable F volume h Real.pi := by
    refine hF.mono_set ?_
    rw [uIcc_of_le hh_le_pi, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hh_pos.le (by linarith)
  have hN_cont : Continuous (N1D m a) := N1D_continuous m a
  have h1_int :
      IntervalIntegrable (fun t ↦ F t * (K1D m a t - N1D m a t / t ^ 2)) volume h Real.pi := by
    refine hF_sub.mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine (K1D_continuousOn_Icc hh_pos m a).sub
      (hN_cont.continuousOn.div (continuous_id.pow 2).continuousOn (s := Icc h Real.pi)
        fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
  have h2_int : IntervalIntegrable (fun t ↦ F t * (N1D m a t / t ^ 2)) volume h Real.pi := by
    refine hF_sub.mul_continuousOn ?_
    rw [uIcc_of_le hh_le_pi]
    refine hN_cont.continuousOn.div (continuous_id.pow 2).continuousOn (s := Icc h Real.pi)
      fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
  have hsplit : (∫ t in h..Real.pi, F t * K1D m a t) =
      (∫ t in h..Real.pi, F t * (K1D m a t - N1D m a t / t ^ 2)) +
      (∫ t in h..Real.pi, F t * (N1D m a t / t ^ 2)) := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    ring
  rw [hadj, hsplit, halfStep_integral_eq hm hF, Fin.sum_univ_six]
  dsimp only [fullSegA, fullSegB, fullSegW, fullSegOp]
  have h1 : (∫ t in h..Real.pi, (F t - F (t + h)) * ((1 / 2 : ℝ) * (N1D m a t / t ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in h..Real.pi, (F t - F (t + h)) * (N1D m a t / t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  have h2 : (∫ t in h..Real.pi,
        F (t + h) * ((1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in h..Real.pi,
        F (t + h) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  have h3 : (∫ t in (0)..h, F (t + h) * (-(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2))) =
      -(1 / 2 : ℝ) * ∫ t in (0)..h, F (t + h) * (N1D m a t / (t + h) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  have h4 : (∫ t in (Real.pi - h)..Real.pi,
        F (t + h) * ((1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in (Real.pi - h)..Real.pi, F (t + h) * (N1D m a t / (t + h) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by ring)
  rw [h1, h2, h3, h4]
  ring

/-! ### 2. Uniform Segment Weight Bounds -/

/-- Dominating 1D weight on each of the 6 segments of `(0, π)` after absorbing modulus growth. -/
def segGrowthBound (m a : ℕ) : Fin 6 → ℝ → ℝ
  | 0 => fun _ ↦ (Real.pi ^ 2 / 48) * (m : ℝ)
  | 1 => fun t ↦ (1 / 2 : ℝ) * (1 / t ^ 2)
  | 2 => fun t ↦ 6 * (1 / t ^ 2)
  | 3 => fun _ ↦ 4 * (a : ℝ) * (m : ℝ) ^ 2
  | 4 => fun _ ↦ (1 / Real.pi ^ 2) * (m : ℝ)
  | 5 => fun t ↦ |K1D m a t|

theorem segGrowthBound_nonneg (m a : ℕ) (i : Fin 6) (t : ℝ) : 0 ≤ segGrowthBound m a i t := by
  fin_cases i <;> dsimp only [segGrowthBound] <;> positivity

theorem segGrowthBound_integrableOn {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6) :
    IntegrableOn (segGrowthBound m a i)
      (Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) := by
  have hpi := Real.pi_pos
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  fin_cases i
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 / t ^ 2)) (Icc h Real.pi) :=
      continuousOn_const.mul (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (s := Icc h Real.pi) fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    have hcont : ContinuousOn (fun t : ℝ ↦ 6 * (1 / t ^ 2)) (Icc h Real.pi) :=
      continuousOn_const.mul (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (s := Icc h Real.pi) fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · exact integrableOn_abs_K1D_Ioc hm ha

theorem integral_segGrowthBound_le {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6) :
    ∫ t in fullSegA (Real.pi / m) i..fullSegB (Real.pi / m) i, segGrowthBound m a i t ≤
      (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have ha_pi_nn : 0 ≤ 4 * Real.pi * (a : ℝ) := by positivity
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi hm_pos
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le hm1
  fin_cases i
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    calc
      ∫ _ in h..Real.pi, (Real.pi ^ 2 / 48) * (m : ℝ) =
          (Real.pi - h) * ((Real.pi ^ 2 / 48) * (m : ℝ)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * ((Real.pi ^ 2 / 48) * (m : ℝ)) := by gcongr; linarith
      _ = (Real.pi ^ 3 / 48) * (m : ℝ) := by ring
      _ ≤ (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
        gcongr; nlinarith [pow_pos hpi 3]
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    calc
      ∫ t in h..Real.pi, (1 / 2 : ℝ) * (1 / t ^ 2) =
          (1 / 2 : ℝ) * ∫ t in h..Real.pi, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / 2 : ℝ) * (1 / h) := by gcongr; exact integral_inv_sq_le hh_pos hh_le_pi
      _ = (1 / (2 * Real.pi)) * (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
        have h1 : 1 / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
        gcongr; nlinarith [pow_pos hpi 3]
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    calc
      ∫ t in h..Real.pi, 6 * (1 / t ^ 2) =
          6 * ∫ t in h..Real.pi, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ 6 * (1 / h) := by gcongr; exact integral_inv_sq_le hh_pos hh_le_pi
      _ = (6 / Real.pi) * (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
        have h1 : 6 / Real.pi ≤ 6 := div_le_self (by norm_num) (by linarith [Real.two_le_pi])
        gcongr; nlinarith [pow_pos hpi 3]
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    calc
      ∫ _ in (0)..h, 4 * (a : ℝ) * (m : ℝ) ^ 2 =
          h * (4 * (a : ℝ) * (m : ℝ) ^ 2) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (4 * Real.pi * (a : ℝ)) * (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
        gcongr; nlinarith [pow_pos hpi 3]
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    calc
      ∫ _ in (Real.pi - h)..Real.pi, (1 / Real.pi ^ 2) * (m : ℝ) =
          h * ((1 / Real.pi ^ 2) * (m : ℝ)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (1 / Real.pi) * 1 := by dsimp only [h]; field_simp
      _ ≤ (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
        have h1 : 1 / Real.pi ≤ 1 := div_le_one_of_le₀ (by linarith [Real.two_le_pi]) hpi.le
        gcongr; nlinarith [pow_pos hpi 3]
  · dsimp only [fullSegA, fullSegB, segGrowthBound]
    calc
      ∫ t in (0)..h, |K1D m a t| ≤ (Real.pi ^ 3 / 2 + Real.pi / 4) * (m : ℝ) :=
        integral_abs_K1D_Ioc_le hm ha
      _ ≤ (4 * Real.pi * (a : ℝ) + Real.pi ^ 3 + 12) * (m : ℝ) := by
        have hpi4 : Real.pi / 4 ≤ 12 := by linarith [Real.pi_le_four]
        gcongr; nlinarith [pow_pos hpi 3]

theorem abs_fullSegW_le_segGrowthBound {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6)
    {t : ℝ} (ht : t ∈ Ioo (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    |fullSegW m a i t| ≤ segGrowthBound m a i t := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi hm_pos
  fin_cases i
  · dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW, segGrowthBound]
    have h1 := abs_K1D_sub_asymp_le ha m (hh_pos.trans ht.1) ht.2.le
    have h2 : Real.pi ^ 2 / (48 * (a : ℝ)) ≤ (Real.pi ^ 2 / 48) * (m : ℝ) := by
      have h3 : Real.pi ^ 2 / (48 * (a : ℝ)) ≤ (Real.pi ^ 2 / 48) * 1 := by
        rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      nlinarith [pow_pos hpi 2]
    exact h1.trans h2
  · dsimp only [fullSegW, segGrowthBound]
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg t)]
    have h1 : |N1D m a t| / t ^ 2 ≤ 1 / t ^ 2 :=
      div_le_div_of_nonneg_right ((abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le))
        (sq_nonneg t)
    linarith
  · dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW, segGrowthBound]
    have ht_pos : 0 < t := hh_pos.trans ht.1
    have hth_pos : 0 < t + h := by linarith
    have hdiff_nn : 0 ≤ 1 / t ^ 2 - 1 / (t + h) ^ 2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by nlinarith))
    have hdiff_le : 1 / t ^ 2 - 1 / (t + h) ^ 2 ≤ 3 * h / t ^ 3 := by
      rw [div_sub_div _ _ (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 hth_pos.ne'),
        div_le_div_iff₀ (mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos hth_pos))
          (pow_pos ht_pos 3)]
      have hnum : 1 * (t + h) ^ 2 - t ^ 2 * 1 = h * (2 * t + h) := by ring
      rw [hnum]
      have h1 : h * (2 * t + h) ≤ 3 * h * t := by nlinarith [ht.1]
      have h2 : t ^ 4 ≤ t ^ 2 * (t + h) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg h]
      nlinarith [pow_pos ht_pos 3]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hdiff_nn]
    have hN1 : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    calc
      (1 / 2 : ℝ) * |N1D m a t| * (1 / t ^ 2 - 1 / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * 1 * (3 * h / t ^ 3) := by gcongr
      _ = (3 * (h / t) / 2) * (1 / t ^ 2) := by ring
      _ ≤ 6 * (1 / t ^ 2) := by
        have hht1 : h / t ≤ 1 := (div_le_one ht_pos).mpr ht.1.le
        have ht2_nn : 0 ≤ 1 / t ^ 2 := by positivity
        nlinarith
  · dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW, segGrowthBound]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_div,
      abs_of_nonneg (sq_nonneg (t + h))]
    have hN : |N1D m a t| ≤ 2 * (a : ℝ) * ((m : ℝ) * h) ^ 2 := by
      have h1 := abs_N1D_le_small ha m t
      have h2 : ((m : ℝ) * t) ^ 2 ≤ ((m : ℝ) * h) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hm_pos.le ht.1.le)
          (mul_le_mul_of_nonneg_left ht.2.le hm_pos.le) 2
      nlinarith [sq_nonneg ((m : ℝ) * h)]
    have hden : h ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
    calc
      (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * ((2 * (a : ℝ) * ((m : ℝ) * h) ^ 2) / h ^ 2) := by gcongr
      _ = (a : ℝ) * (m : ℝ) ^ 2 := by field_simp
      _ ≤ 4 * (a : ℝ) * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
  · dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW, segGrowthBound]
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg (t + h))]
    have hN : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    have hden : Real.pi ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
    have hpi2_nn : 0 ≤ 1 / Real.pi ^ 2 := by positivity
    calc
      (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * (1 / Real.pi ^ 2) := by gcongr
      _ ≤ (1 / Real.pi ^ 2) * (m : ℝ) := by nlinarith
  · dsimp only [fullSegW, segGrowthBound]
    exact le_rfl

theorem abs_fullSegW_le_const {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      t ∈ Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i) → |fullSegW m a i t| ≤ C := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi hm_pos
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le hm1
  fin_cases i
  · refine ⟨Real.pi ^ 2 / 48, by positivity, fun t ht ↦ ?_⟩
    dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW]
    exact (abs_K1D_sub_asymp_le ha m (hh_pos.trans ht.1) ht.2).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  · refine ⟨(1 / 2 : ℝ) * (1 / h ^ 2), by positivity, fun t ht ↦ ?_⟩
    dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW]
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg t)]
    have hN : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    have hden : h ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hh_pos.le ht.1.le 2
    have h1 : |N1D m a t| / t ^ 2 ≤ 1 / h ^ 2 :=
      div_le_div₀ zero_le_one hN (sq_pos_of_pos hh_pos) hden
    linarith
  · refine ⟨(3 * h / 2) * (1 / h ^ 3), by positivity, fun t ht ↦ ?_⟩
    dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW]
    have ht_pos : 0 < t := hh_pos.trans ht.1
    have hth_pos : 0 < t + h := by linarith
    have hdiff_nn : 0 ≤ 1 / t ^ 2 - 1 / (t + h) ^ 2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by nlinarith))
    have hdiff_le : 1 / t ^ 2 - 1 / (t + h) ^ 2 ≤ 3 * h / t ^ 3 := by
      rw [div_sub_div _ _ (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 hth_pos.ne'),
        div_le_div_iff₀ (mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos hth_pos))
          (pow_pos ht_pos 3)]
      have hnum : 1 * (t + h) ^ 2 - t ^ 2 * 1 = h * (2 * t + h) := by ring
      rw [hnum]
      have h1 : h * (2 * t + h) ≤ 3 * h * t := by nlinarith [ht.1]
      have h2 : t ^ 4 ≤ t ^ 2 * (t + h) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg h]
      nlinarith [pow_pos ht_pos 3]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hdiff_nn]
    have hN1 : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    have hcube : h ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hh_pos.le ht.1.le 3
    calc
      (1 / 2 : ℝ) * |N1D m a t| * (1 / t ^ 2 - 1 / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * 1 * (3 * h / t ^ 3) := by gcongr
      _ = (3 * h / 2) * (1 / t ^ 3) := by ring
      _ ≤ (3 * h / 2) * (1 / h ^ 3) := by gcongr
  · refine ⟨2 * (a : ℝ) * (m : ℝ) ^ 2, by positivity, fun t ht ↦ ?_⟩
    dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_div,
      abs_of_nonneg (sq_nonneg (t + h))]
    have hN : |N1D m a t| ≤ 2 * (a : ℝ) * ((m : ℝ) * h) ^ 2 := by
      have h1 := abs_N1D_le_small ha m t
      have h2 : ((m : ℝ) * t) ^ 2 ≤ ((m : ℝ) * h) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hm_pos.le ht.1.le)
          (mul_le_mul_of_nonneg_left (show t ≤ h from ht.2) hm_pos.le) 2
      nlinarith [sq_nonneg ((m : ℝ) * h)]
    have hden : h ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
    calc
      (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * ((2 * (a : ℝ) * ((m : ℝ) * h) ^ 2) / h ^ 2) := by gcongr
      _ = (a : ℝ) * (m : ℝ) ^ 2 := by field_simp
      _ ≤ 2 * (a : ℝ) * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
  · refine ⟨1 / (2 * Real.pi ^ 2), by positivity, fun t ht ↦ ?_⟩
    dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW]
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg (t + h))]
    have hN : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    have hden : Real.pi ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
    calc
      (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * (1 / Real.pi ^ 2) := by gcongr
      _ = 1 / (2 * Real.pi ^ 2) := by ring
  · refine ⟨((a : ℝ) + 1) * Real.pi ^ 2 / 4 * (m : ℝ) ^ 2, by positivity, fun t ht ↦ ?_⟩
    dsimp only [fullSegA, fullSegB] at ht
    dsimp only [fullSegW]
    exact abs_K1D_le_small ha m ht.1 (ht.2.trans hh_le_pi)

theorem aestronglyMeasurable_fullSegW {m a : ℕ} (hm : 0 < m) (i : Fin 6) :
    AEStronglyMeasurable (fullSegW m a i)
      (volume.restrict (Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i))) := by
  have hpi := Real.pi_pos
  set h := Real.pi / m
  have hh_pos : 0 < h := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh_le_pi : h ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  have hN : Continuous (N1D m a) := N1D_continuous m a
  fin_cases i
  · dsimp only [fullSegA, fullSegB, fullSegW]
    have hcont : ContinuousOn (fun t ↦ K1D m a t - N1D m a t / t ^ 2) (Icc h Real.pi) :=
      (K1D_continuousOn_Icc hh_pos m a).sub
        (hN.continuousOn.div (continuous_id.pow 2).continuousOn (s := Icc h Real.pi)
          fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · dsimp only [fullSegA, fullSegB, fullSegW]
    have hcont : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (N1D m a t / t ^ 2)) (Icc h Real.pi) :=
      continuousOn_const.mul (hN.continuousOn.div (continuous_id.pow 2).continuousOn
        (s := Icc h Real.pi) fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne')
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · dsimp only [fullSegA, fullSegB, fullSegW]
    have hcont : ContinuousOn
        (fun t ↦ (1 / 2 : ℝ) * N1D m a t * (1 / t ^ 2 - 1 / (t + h) ^ 2)) (Icc h Real.pi) := by
      refine (continuousOn_const.mul hN.continuousOn).mul ?_
      refine (continuousOn_const.div (continuous_id.pow 2).continuousOn (s := Icc h Real.pi)
        fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne').sub
        (continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · dsimp only [fullSegA, fullSegB, fullSegW]
    have hcont : ContinuousOn (fun t ↦ -(1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)) (Icc 0 h) := by
      refine continuousOn_const.mul (hN.continuousOn.div
        ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · dsimp only [fullSegA, fullSegB, fullSegW]
    have hcont : ContinuousOn
        (fun t ↦ (1 / 2 : ℝ) * (N1D m a t / (t + h) ^ 2)) (Icc (Real.pi - h) Real.pi) := by
      refine continuousOn_const.mul (hN.continuousOn.div
        ((continuous_id.add continuous_const).pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (by linarith [ht.1, hh_pos])
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · dsimp only [fullSegA, fullSegB, fullSegW]
    exact (aestronglyMeasurable_K1D_Ioc m a).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right hh_le_pi) le_rfl)

/-! ### 3. 2D 36-Rectangle Decomposition -/

/-- `(i, j)`-th 2D segment operator applied to a 2-parameter difference kernel `G`. -/
def segComb2D (h₁ h₂ : ℝ) (G : T2 → ℝ → ℝ → ℝ) (i j : Fin 6) (z : T2) (t₁ t₂ : ℝ) : ℝ :=
  fullSegOp h₁ (fun s₁ ↦ fullSegOp h₂ (fun s₂ ↦ G z s₁ s₂) j t₂) i t₁

theorem segComb2D_def (h₁ h₂ : ℝ) (G : T2 → ℝ → ℝ → ℝ) (i j : Fin 6) (z : T2) (t₁ t₂ : ℝ) :
    segComb2D h₁ h₂ G i j z t₁ t₂ =
      fullSegOp h₁ (fun s₁ ↦ fullSegOp h₂ (fun s₂ ↦ G z s₁ s₂) j t₂) i t₁ := by rfl

theorem segComb2D_aemeas {G : T2 → ℝ → ℝ → ℝ}
    (hG : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) (haarT2.prod volume))
    (h₁ h₂ : ℝ) (i j : Fin 6) :
    AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ segComb2D h₁ h₂ G i j q.1 q.2.1 q.2.2)
      (haarT2.prod volume) := by
  have hshift (c₁ c₂ : ℝ) :
      AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ G q.1 (q.2.1 + c₁) (q.2.2 + c₂))
        (haarT2.prod volume) := by
    let ψ : (T2 × ℝ × ℝ) → (T2 × ℝ × ℝ) := fun q ↦ (q.1, (q.2.1 + c₁, q.2.2 + c₂))
    have hmp : MeasurePreserving ψ (haarT2.prod volume) (haarT2.prod volume) :=
      (MeasurePreserving.id haarT2).prod
        ((measurePreserving_add_right volume c₁).prod (measurePreserving_add_right volume c₂))
    exact hG.comp_measurePreserving hmp
  have h00 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) (haarT2.prod volume) :=
    hG
  have h10 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ G q.1 (q.2.1 + h₁) q.2.2)
      (haarT2.prod volume) := by
    simpa only [add_zero] using hshift h₁ 0
  have h01 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ G q.1 q.2.1 (q.2.2 + h₂))
      (haarT2.prod volume) := by
    simpa only [add_zero] using hshift 0 h₂
  have h11 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ G q.1 (q.2.1 + h₁) (q.2.2 + h₂))
      (haarT2.prod volume) := hshift h₁ h₂
  fin_cases i <;> fin_cases j <;>
    dsimp only [segComb2D, fullSegOp] <;>
    (first
      | exact h00
      | exact h10
      | exact h01
      | exact h11
      | exact h00.sub h10
      | exact h00.sub h01
      | exact h10.sub h11
      | exact h01.sub h11
      | exact (h00.sub h01).sub (h10.sub h11))

theorem segComb2D_memLp {G : T2 → ℝ → ℝ → ℝ} {p : ℝ≥0∞}
    (hG : ∀ t₁ t₂ : ℝ, MemLp (fun z ↦ G z t₁ t₂) p haarT2)
    (h₁ h₂ : ℝ) (i j : Fin 6) (t₁ t₂ : ℝ) :
    MemLp (fun z ↦ segComb2D h₁ h₂ G i j z t₁ t₂) p haarT2 := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [segComb2D, fullSegOp] <;>
    (first
      | exact hG _ _
      | exact (hG _ _).sub (hG _ _)
      | exact ((hG _ _).sub (hG _ _)).sub ((hG _ _).sub (hG _ _)))

theorem double_kernel_integral_eq {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hn : 0 < n) (hb : 0 < b) {G : ℝ → ℝ → ℝ}
    (hG : IntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi))) :
    ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
      G t₁ t₂ * (K1D m a t₁ * K1D n b t₂) =
    ∑ i : Fin 6, ∑ j : Fin 6,
      ∫ t₁ in fullSegA (Real.pi / m) i..fullSegB (Real.pi / m) i,
        ∫ t₂ in fullSegA (Real.pi / n) j..fullSegB (Real.pi / n) j,
          fullSegOp (Real.pi / m)
            (fun s₁ ↦ fullSegOp (Real.pi / n) (fun s₂ ↦ G s₁ s₂) j t₂) i t₁ *
            fullSegW m a i t₁ * fullSegW n b j t₂ := by
  have hpi := Real.pi_pos
  set h₁ := Real.pi / m
  set h₂ := Real.pi / n
  have hh₁_pos : 0 < h₁ := div_pos hpi (Nat.cast_pos.mpr hm)
  have hh₂_pos : 0 < h₂ := div_pos hpi (Nat.cast_pos.mpr hn)
  have hh₁_le : h₁ ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hm)
  have hh₂_le : h₂ ≤ Real.pi := div_le_self hpi.le (Nat.one_le_cast.mpr hn)
  let ν₂ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) = ν₂.prod ν₂ := by
    rw [hvol2, ← Measure.prod_restrict]
  have hG_prod : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2) (ν₂.prod ν₂) := by
    rw [IntegrableOn, hprod_eq] at hG; exact hG
  have hae_t₁ : ∀ᵐ t₁ ∂ν₂, IntervalIntegrable (fun t₂ ↦ G t₁ t₂) volume 0 (2 * Real.pi) := by
    filter_upwards [hG_prod.prod_right_ae] with t₁ ht₁
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ht₁
  have h_inner_eq : ∀ᵐ t₁ ∂ν₂,
      (∫ t₂ in (0)..Real.pi, G t₁ t₂ * (K1D m a t₁ * K1D n b t₂)) =
      ∑ j : Fin 6, K1D m a t₁ *
        ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂ := by
    filter_upwards [hae_t₁] with t₁ ht₁
    have hmul : (∫ t₂ in (0)..Real.pi, G t₁ t₂ * (K1D m a t₁ * K1D n b t₂)) =
        K1D m a t₁ * ∫ t₂ in (0)..Real.pi, G t₁ t₂ * K1D n b t₂ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
    rw [hmul, fullSeg_kernel_integral_eq hn hb ht₁, Finset.mul_sum]
  have h_prod_j : ∀ j : Fin 6, Integrable
      (fun p : ℝ × ℝ ↦ fullSegOp h₂ (fun s₂ ↦ G p.1 s₂) j p.2 * fullSegW n b j p.2)
      (ν₂.prod (volume.restrict (Ioc (fullSegA h₂ j) (fullSegB h₂ j)))) := by
    intro j
    set a₂ := fullSegA h₂ j
    set b₂ := fullSegB h₂ j
    obtain ⟨C₂, _, hC₂⟩ := abs_fullSegW_le_const hn hb j
    let μ_sub := volume.restrict (Ioc a₂ b₂)
    have hint_shift2 (c₂ : ℝ) (hc₂0 : 0 ≤ c₂) (hc₂h : c₂ ≤ h₂) :
        Integrable (fun p : ℝ × ℝ ↦ G p.1 (p.2 + c₂)) (ν₂.prod μ_sub) := by
      have hemb : MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1, p.2 + c₂)) :=
        (MeasurableEquiv.refl ℝ).measurableEmbedding.prodMap
          (MeasurableEquiv.addRight c₂).measurableEmbedding
      have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + c₂))
          (ν₂.prod μ_sub) (ν₂.prod (μ_sub.map (· + c₂))) :=
        (MeasurePreserving.id ν₂).prod ⟨measurable_add_const c₂, rfl⟩
      have hmap_le : μ_sub.map (· + c₂) ≤ ν₂ := by
        refine Measure.le_iff.mpr fun s hs ↦ ?_
        rw [Measure.map_apply (measurable_add_const c₂) hs]
        dsimp only [μ_sub, ν₂]
        rw [Measure.restrict_apply (measurable_add_const c₂ hs), Measure.restrict_apply hs]
        have ha₂_nn : 0 ≤ a₂ := by fin_cases j <;> dsimp only [a₂, fullSegA] <;> linarith
        have hb₂_pi : b₂ ≤ Real.pi := by fin_cases j <;> dsimp only [b₂, fullSegB] <;> linarith
        calc
          volume ((· + c₂) ⁻¹' s ∩ Ioc a₂ b₂) ≤
              volume ((· + c₂) ⁻¹' (s ∩ Ioc 0 (2 * Real.pi))) :=
            measure_mono fun t ht ↦ ⟨ht.1, ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩⟩
          _ = volume (s ∩ Ioc 0 (2 * Real.pi)) :=
            (measurePreserving_add_right volume c₂).measure_preimage
              (hs.inter measurableSet_Ioc).nullMeasurableSet
      exact (hmp.integrable_comp_emb hemb).mpr
        (hG_prod.mono_measure (Measure.prod_mono le_rfl hmap_le))
    have hint_0 : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2) (ν₂.prod μ_sub) := by
      simpa only [add_zero] using hint_shift2 0 le_rfl hh₂_pos.le
    have hint_op : Integrable (fun p : ℝ × ℝ ↦ fullSegOp h₂ (fun s₂ ↦ G p.1 s₂) j p.2)
        (ν₂.prod μ_sub) := by
      fin_cases j <;> dsimp only [fullSegOp]
      · exact hint_0
      · exact hint_0.sub (hint_shift2 h₂ hh₂_pos.le le_rfl)
      · exact hint_shift2 h₂ hh₂_pos.le le_rfl
      · exact hint_shift2 h₂ hh₂_pos.le le_rfl
      · exact hint_shift2 h₂ hh₂_pos.le le_rfl
      · exact hint_0
    have hW_aemeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fullSegW n b j p.2)
        (ν₂.prod μ_sub) :=
      (aestronglyMeasurable_fullSegW hn j).comp_snd
    have hbdd : ∀ᵐ p ∂(ν₂.prod μ_sub), ‖fullSegW n b j p.2‖ ≤ C₂ := by
      have h2 : ∀ᵐ t₂ ∂μ_sub, t₂ ∈ Ioc a₂ b₂ := by
        dsimp only [μ_sub]; rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun _ ht ↦ ht
      have hprod_mem : ∀ᵐ p ∂(ν₂.prod μ_sub), p.2 ∈ Ioc a₂ b₂ :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
          (Eventually.of_forall fun _ ↦ h2)
      filter_upwards [hprod_mem] with p hp
      rw [Real.norm_eq_abs]; exact hC₂ p.2 hp
    exact (hint_op.bdd_mul hW_aemeas hbdd).congr (Eventually.of_forall fun p ↦ by dsimp only; ring)
  have h_inner_int : ∀ j : Fin 6, IntervalIntegrable
      (fun t₁ ↦ ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
        fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂)
      volume 0 (2 * Real.pi) := by
    intro j
    have ha₂b₂ : fullSegA h₂ j ≤ fullSegB h₂ j := fullSegA_le_fullSegB hn j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le ha₂b₂] using
      (h_prod_j j).integral_prod_left
  have h_outer_eq : (∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        G t₁ t₂ * (K1D m a t₁ * K1D n b t₂)) =
      ∑ j : Fin 6, ∫ t₁ in (0)..Real.pi,
        (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂) * K1D m a t₁ := by
    have hae_Ioc : ∀ᵐ t₁ ∂(volume.restrict (Ioc 0 Real.pi)),
        (∫ t₂ in (0)..Real.pi, G t₁ t₂ * (K1D m a t₁ * K1D n b t₂)) =
        ∑ j : Fin 6, (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂) * K1D m a t₁ := by
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (by linarith)) le_rfl)
        h_inner_eq] with t₁ ht₁
      rw [ht₁]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_of_le hpi.le, integral_congr_ae hae_Ioc]
    let term (j : Fin 6) : ℝ → ℝ := fun t₁ ↦
      (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
        fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂) * K1D m a t₁
    have hterm_int : ∀ j : Fin 6, IntegrableOn (term j) (Ioc 0 Real.pi) := by
      intro j
      have hsub : IntegrableOn (fun t₁ ↦ ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂) (Ioc 0 Real.pi) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (h_inner_int j)).mono_set (Ioc_subset_Ioc_right (by linarith))
      exact (hsub.bdd_mul (aestronglyMeasurable_K1D_Ioc m a)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t₁ ht₁ ↦ by
          rw [Real.norm_eq_abs]; exact abs_K1D_le_small ha m ht₁.1 ht₁.2)).congr
        (Eventually.of_forall fun t₁ ↦ by dsimp only [term]; ring)
    have hsum6 : (∫ t₁ in Ioc 0 Real.pi, ∑ j : Fin 6, term j t₁) =
        ∑ j : Fin 6, ∫ t₁ in Ioc 0 Real.pi, term j t₁ := by
      simp_rw [Fin.sum_univ_six]
      have h01 := integral_add (hterm_int 0) (hterm_int 1)
      have h012 := integral_add ((hterm_int 0).add (hterm_int 1)) (hterm_int 2)
      have h0123 := integral_add (((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)) (hterm_int 3)
      have h01234 := integral_add
        ((((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).add (hterm_int 3)) (hterm_int 4)
      have h012345 := integral_add
        (((((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).add (hterm_int 3)).add
          (hterm_int 4)) (hterm_int 5)
      simp only [Pi.add_apply] at h01 h012 h0123 h01234 h012345
      linarith
    rw [show (∫ t₁ in Ioc 0 Real.pi, ∑ j : Fin 6,
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
            fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂) * K1D m a t₁) =
        ∫ t₁ in Ioc 0 Real.pi, ∑ j : Fin 6, term j t₁ from rfl, hsum6]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]
    rw [← intervalIntegral.integral_of_le hpi.le]
  rw [h_outer_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fullSeg_kernel_integral_eq hm ha (h_inner_int j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha₁b₁ : fullSegA h₁ i ≤ fullSegB h₁ i := fullSegA_le_fullSegB hm i
  have ha₂b₂ : fullSegA h₂ j ≤ fullSegB h₂ j := fullSegA_le_fullSegB hn j
  rw [intervalIntegral.integral_of_le ha₁b₁, intervalIntegral.integral_of_le ha₁b₁]
  refine integral_congr_ae ?_
  have ha₁_nn : 0 ≤ fullSegA h₁ i := by
    fin_cases i <;> dsimp only [fullSegA] <;> linarith
  have hb₁_pi : fullSegB h₁ i ≤ Real.pi := by
    fin_cases i <;> dsimp only [fullSegB] <;> linarith
  let μ₁ := volume.restrict (Ioc (fullSegA h₁ i) (fullSegB h₁ i))
  have hslice : ∀ᵐ s₁ ∂ν₂, IntervalIntegrable
      (fun t₂ ↦ fullSegOp h₂ (fun s₂ ↦ G s₁ s₂) j t₂ * fullSegW n b j t₂)
      volume (fullSegA h₂ j) (fullSegB h₂ j) := by
    filter_upwards [(h_prod_j j).prod_right_ae] with s₁ hs₁
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂b₂).mpr hs₁
  have hae0 : ∀ᵐ t₁ ∂μ₁, IntervalIntegrable
      (fun t₂ ↦ fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂)
      volume (fullSegA h₂ j) (fullSegB h₂ j) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha₁_nn (hb₁_pi.trans (by linarith))) le_rfl)
      hslice
  have hae_shift : ∀ᵐ t₁ ∂μ₁, IntervalIntegrable
      (fun t₂ ↦ fullSegOp h₂ (fun s₂ ↦ G (t₁ + h₁) s₂) j t₂ * fullSegW n b j t₂)
      volume (fullSegA h₂ j) (fullSegB h₂ j) := by
    have hmap_le : μ₁.map (· + h₁) ≤ ν₂ := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_add_const h₁) hs]
      dsimp only [μ₁, ν₂]
      rw [Measure.restrict_apply (measurable_add_const h₁ hs), Measure.restrict_apply hs]
      calc
        volume ((· + h₁) ⁻¹' s ∩ Ioc (fullSegA h₁ i) (fullSegB h₁ i)) ≤
            volume ((· + h₁) ⁻¹' (s ∩ Ioc 0 (2 * Real.pi))) :=
          measure_mono fun t ht ↦ ⟨ht.1, ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩⟩
        _ = volume (s ∩ Ioc 0 (2 * Real.pi)) :=
          (measurePreserving_add_right volume h₁).measure_preimage
            (hs.inter measurableSet_Ioc).nullMeasurableSet
    obtain ⟨S, hS_sub, hS_meas, hS_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp (ae_mono hmap_le hslice))
    rw [Filter.Eventually, mem_ae_iff]
    have hpre : μ₁ ((· + h₁) ⁻¹' S) = 0 := by
      rw [← Measure.map_apply (measurable_add_const h₁) hS_meas]; exact hS_null
    exact measure_mono_null (fun t₁ ht₁ ↦ show t₁ + h₁ ∈ S from hS_sub ht₁) hpre
  filter_upwards [hae0, hae_shift] with t₁ ht₁0 ht₁h
  fin_cases i <;> dsimp only [fullSegOp]
  · rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
  · change ((∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          fullSegOp h₂ (fun s₂ ↦ G t₁ s₂) j t₂ * fullSegW n b j t₂) -
        ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          fullSegOp h₂ (fun s₂ ↦ G (t₁ + h₁) s₂) j t₂ * fullSegW n b j t₂) *
        fullSegW m a _ t₁ = _
    rw [← intervalIntegral.integral_sub ht₁0 ht₁h, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by
      fin_cases j <;> dsimp only [fullSegOp] <;> ring)
  · rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
  · rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
  · rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
  · rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)

end Papers.arxiv_2203_01989
