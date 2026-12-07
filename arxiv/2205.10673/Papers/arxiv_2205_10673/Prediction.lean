module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v2),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2205_10673.Estimation
public import Papers.arxiv_2205_10673.Model

import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Order-Hold Kinematics, Worst-Case PV-0 Envelope, and Affine CTH-RV Rollout

This module formalizes, under standard Lean axioms, the discrete-time prediction dynamics and
affine receding-horizon rollout structure of `arXiv:2205.10673v2` for ego CAV horizon control
under rear-end safety and state/input box constraints.

## Main declarations

* **ZOH kinematics and continuous-time lift**: `zohNextPos`, `zohNextVel`,
  `zohNextPos_eq_trapezoid`, `zohNextVel_of_vel_diff`, `zohNextPos_of_vel_diff`, `zohControlAt`,
  `zohRolloutVel`, `zohRolloutPos`, `zohContControl`, `zohContVel`, `zohContPos`,
  `isVehicleTrajectoryOn_zohCont`, `zohContVel_mem_Icc`, `zohContControl_mem_Icc`.
* **Worst-case PV-0 braking envelope**: `pvWorstCaseControl`, `zohNextVel_pvWorstCaseControl`,
  `pvPredVel`, `pvPredPos`, `pvPredControl`, `pvPredVel_mem_Icc`, `pvPred_bounds`,
  `pvPred_le_of_admissible_zoh`, `isRearEndSafe_pv_of_predicted`.
* **Coupled CTH-RV rollout and `AffineMap` API**: `rhcPredStep`, `rhcPredPos`, `rhcPredVel`,
  `rhcPredAccel`, `rhcPredVel_succ_eq_zohNextVel`, `rhcPredPos_succ_eq_zohNextPos`,
  `rhcPred_congr_of_informationSet_eq`, `rhcPred_eq_actual_of_cthRv`, `rhcLeaderFollowerGap`,
  `rhcReferenceGap`, `hdvRhoVec`, `hdvSpeedVec`, `rhcReferenceGap_eq_add_dotProduct`,
  `zohControlAtAffine`, `rhcPredPosAffine`, `rhcPredVelAffine`, `rhcPredAccelAffine`,
  `rhcPredHeadwayAffine`, `rhcPredSafeGapAffine`, `rhcLeaderFollowerGapAffine`,
  `rhcReferenceGapAffine`, `rhcTrackingResidualAffine`, `continuous_of_affineMap_pi`.

## Source correspondence

* `main.tex`, `main.tex:483`, and PV-0 worst-case law `main.tex:517`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2205_10673
open scoped Matrix

/-! ### 1. Zero-Order-Hold Kinematics and Continuous-Time Trajectory Lift -/

/-- Exact discrete-time zero-order-hold position update `p + v \tau + \frac{\tau^2}{2} u`. -/
noncomputable def zohNextPos (τ p v u : ℝ) : ℝ := p + v * τ + (τ ^ 2 / 2) * u
theorem zohNextPos_def (τ p v u : ℝ) : zohNextPos τ p v u = p + v * τ + (τ ^ 2 / 2) * u := by rfl
@[simp, grind =] theorem zohNextPos_apply (τ p v u : ℝ) :
    zohNextPos τ p v u = p + v * τ + (τ ^ 2 / 2) * u := by rfl
/-- Exact discrete-time zero-order-hold speed update `v + u \tau`. -/
def zohNextVel (τ v u : ℝ) : ℝ := v + u * τ
theorem zohNextVel_def (τ v u : ℝ) : zohNextVel τ v u = v + u * τ := by rfl
@[simp, grind =] theorem zohNextVel_apply (τ v u : ℝ) : zohNextVel τ v u = v + u * τ := by rfl
/-- Trapezoidal-rule reformulation `p + \frac{\tau}{2}(v + v_{\mathrm{next}})` of `zohNextPos`. -/
theorem zohNextPos_eq_trapezoid (τ p v u : ℝ) :
    zohNextPos τ p v u = p + (τ / 2) * (v + zohNextVel τ v u) := by
  simp only [zohNextPos_apply, zohNextVel_apply]; ring
/-- Forward-difference acceleration `(vNext - v) / \tau` recovers `vNext` under `zohNextVel`. -/
theorem zohNextVel_of_vel_diff {τ : ℝ} (hτ : τ ≠ 0) (v vNext : ℝ) :
    zohNextVel τ v ((vNext - v) / τ) = vNext := by
  rw [zohNextVel_def, div_mul_cancel₀ _ hτ, add_sub_cancel]
/-- Forward-difference acceleration `(vNext - v) / \tau` gives the trapezoidal position step. -/
theorem zohNextPos_of_vel_diff {τ : ℝ} (hτ : τ ≠ 0) (p v vNext : ℝ) :
    zohNextPos τ p v ((vNext - v) / τ) = p + (τ / 2) * (v + vNext) := by
  rw [zohNextPos_eq_trapezoid, zohNextVel_of_vel_diff hτ]

/-- Zero-extended discrete control input extending `U : Fin H → ℝ` by `0` for `n \ge H`. -/
def zohControlAt {H : ℕ} (U : Fin H → ℝ) (n : ℕ) : ℝ := if hn : n < H then U ⟨n, hn⟩ else 0
theorem zohControlAt_def {H : ℕ} (U : Fin H → ℝ) (n : ℕ) :
    zohControlAt U n = if hn : n < H then U ⟨n, hn⟩ else 0 := by rfl
@[simp, grind =] theorem zohControlAt_of_lt {H : ℕ} (U : Fin H → ℝ) {n : ℕ} (hn : n < H) :
    zohControlAt U n = U ⟨n, hn⟩ := by simp [zohControlAt, hn]
@[simp, grind =] theorem zohControlAt_of_ge {H : ℕ} (U : Fin H → ℝ) {n : ℕ} (hn : H ≤ n) :
    zohControlAt U n = 0 := by simp [zohControlAt, Nat.not_lt.mpr hn]
theorem zohControlAt_coe {H : ℕ} (U : Fin H → ℝ) (m : Fin H) :
    zohControlAt U m.1 = U m := zohControlAt_of_lt U m.2
/-- Multi-step discrete zero-order-hold speed rollout driven by `U : Fin H → ℝ`. -/
def zohRolloutVel {H : ℕ} (τ v₀ : ℝ) (U : Fin H → ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => zohNextVel τ (zohRolloutVel τ v₀ U n) (zohControlAt U n)
@[simp, grind =] theorem zohRolloutVel_zero {H : ℕ} (τ v₀ : ℝ) (U : Fin H → ℝ) :
    zohRolloutVel τ v₀ U 0 = v₀ := by rfl
@[simp, grind =] theorem zohRolloutVel_succ {H : ℕ} (τ v₀ : ℝ) (U : Fin H → ℝ) (n : ℕ) :
    zohRolloutVel τ v₀ U (n + 1) = zohNextVel τ (zohRolloutVel τ v₀ U n) (zohControlAt U n) := by
  rfl
/-- Multi-step discrete zero-order-hold position rollout driven by `U : Fin H → ℝ`. -/
noncomputable def zohRolloutPos {H : ℕ} (τ p₀ v₀ : ℝ) (U : Fin H → ℝ) : ℕ → ℝ
  | 0 => p₀
  | n + 1 => zohNextPos τ (zohRolloutPos τ p₀ v₀ U n) (zohRolloutVel τ v₀ U n) (zohControlAt U n)
@[simp, grind =] theorem zohRolloutPos_zero {H : ℕ} (τ p₀ v₀ : ℝ) (U : Fin H → ℝ) :
    zohRolloutPos τ p₀ v₀ U 0 = p₀ := by rfl
@[simp, grind =] theorem zohRolloutPos_succ {H : ℕ} (τ p₀ v₀ : ℝ) (U : Fin H → ℝ) (n : ℕ) :
    zohRolloutPos τ p₀ v₀ U (n + 1) =
      zohNextPos τ (zohRolloutPos τ p₀ v₀ U n) (zohRolloutVel τ v₀ U n) (zohControlAt U n) := by
  rfl

/-- Continuous-time piecewise-constant control signal associated with `U : Fin H → ℝ`. -/
noncomputable def zohContControl {H : ℕ} (τ t₀ : ℝ) (U : Fin H → ℝ) (t : ℝ) : ℝ :=
  zohControlAt U (min ⌊(t - t₀) / τ⌋₊ (H - 1))
theorem zohContControl_def {H : ℕ} (τ t₀ : ℝ) (U : Fin H → ℝ) (t : ℝ) :
    zohContControl τ t₀ U t = zohControlAt U (min ⌊(t - t₀) / τ⌋₊ (H - 1)) := by rfl
/-- Continuous-time piecewise-affine velocity lift of `U : Fin H → ℝ` on `t₀ + n \tau`. -/
noncomputable def zohContVel {H : ℕ} (τ t₀ v₀ : ℝ) (U : Fin H → ℝ) (t : ℝ) : ℝ :=
  if t < t₀ then v₀
  else let n := ⌊(t - t₀) / τ⌋₊; zohRolloutVel τ v₀ U n + zohControlAt U n * (t - (t₀ + n * τ))
theorem zohContVel_def {H : ℕ} (τ t₀ v₀ : ℝ) (U : Fin H → ℝ) (t : ℝ) :
    zohContVel τ t₀ v₀ U t = if t < t₀ then v₀ else let n := ⌊(t - t₀) / τ⌋₊
      zohRolloutVel τ v₀ U n + zohControlAt U n * (t - (t₀ + n * τ)) := by rfl
/-- Continuous-time piecewise-quadratic position lift of `U : Fin H → ℝ` on `t₀ + n \tau`. -/
noncomputable def zohContPos {H : ℕ} (τ t₀ p₀ v₀ : ℝ) (U : Fin H → ℝ) (t : ℝ) : ℝ :=
  if t < t₀ then p₀ + v₀ * (t - t₀) else let n := ⌊(t - t₀) / τ⌋₊
    zohRolloutPos τ p₀ v₀ U n + zohRolloutVel τ v₀ U n * (t - (t₀ + n * τ)) +
      (zohControlAt U n / 2) * (t - (t₀ + n * τ)) ^ 2
theorem zohContPos_def {H : ℕ} (τ t₀ p₀ v₀ : ℝ) (U : Fin H → ℝ) (t : ℝ) :
    zohContPos τ t₀ p₀ v₀ U t = if t < t₀ then p₀ + v₀ * (t - t₀) else let n := ⌊(t - t₀) / τ⌋₊
      zohRolloutPos τ p₀ v₀ U n + zohRolloutVel τ v₀ U n * (t - (t₀ + n * τ)) +
        (zohControlAt U n / 2) * (t - (t₀ + n * τ)) ^ 2 := by rfl

section ContBridge
variable {H : ℕ} {τ : ℝ} (hτ : 0 < τ) (t₀ p₀ v₀ : ℝ) (U : Fin H → ℝ)
include hτ
private lemma floor_step_of_mem_Ico {t : ℝ} {n : ℕ}
    (ht : t ∈ Set.Ico (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ)) : ⌊(t - t₀) / τ⌋₊ = n := by
  refine (Nat.floor_eq_iff (div_nonneg (by nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
    hτ.le)).mpr ⟨(le_div_iff₀ hτ).mpr (by linarith [ht.1]), ?_⟩
  rw [div_lt_iff₀ hτ]; push_cast at ht; linarith [ht.2]
private lemma floor_step_at_knot (n : ℕ) : ⌊(t₀ + (n : ℝ) * τ - t₀) / τ⌋₊ = n :=
  floor_step_of_mem_Ico hτ t₀ ⟨le_rfl, by push_cast; linarith⟩
private lemma floor_mem_Ico {t : ℝ} (ht : t₀ ≤ t) :
    t ∈ Set.Ico (t₀ + (⌊(t - t₀) / τ⌋₊ : ℝ) * τ) (t₀ + ((⌊(t - t₀) / τ⌋₊ + 1 : ℕ) : ℝ) * τ) := by
  refine ⟨by linarith [(le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hτ.le))],
    ?_⟩
  have := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((t - t₀) / τ)); push_cast; linarith
/-- Exact sample-point speed agreement `zohContVel` = `zohRolloutVel` at `t₀ + n \tau`. -/
theorem zohContVel_sample (n : ℕ) :
    zohContVel τ t₀ v₀ U (t₀ + (n : ℝ) * τ) = zohRolloutVel τ v₀ U n := by
  rw [zohContVel_def, ite_eq_right_iff.mpr fun h ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]]
  dsimp only; rw [floor_step_at_knot hτ t₀ n, sub_self, mul_zero, add_zero]
/-- Exact sample-point position agreement `zohContPos` = `zohRolloutPos` at `t₀ + n \tau`. -/
theorem zohContPos_sample (n : ℕ) :
    zohContPos τ t₀ p₀ v₀ U (t₀ + (n : ℝ) * τ) = zohRolloutPos τ p₀ v₀ U n := by
  rw [zohContPos_def, ite_eq_right_iff.mpr fun h ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]]
  dsimp only; rw [floor_step_at_knot hτ t₀ n, sub_self]; ring
/-- Exact sample-point control agreement `zohContControl` = `U m` at `t₀ + m \tau`. -/
theorem zohContControl_sample (m : Fin H) : zohContControl τ t₀ U (t₀ + (m.1 : ℝ) * τ) = U m := by
  rw [zohContControl_def, floor_step_at_knot hτ t₀ m.1,
    Nat.min_eq_left (Nat.le_sub_one_of_lt m.2), zohControlAt_coe]

private lemma zohContVel_eq_on_Icc (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ)) :
    zohContVel τ t₀ v₀ U t = zohRolloutVel τ v₀ U n + zohControlAt U n * (t - (t₀ + n * τ)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [zohContVel_sample hτ t₀ v₀ U (n + 1), zohRolloutVel_succ, zohNextVel_apply]
    push_cast; ring
  · rw [zohContVel_def, ite_eq_right_iff.mpr fun h ↦ by
      nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) n]]
    dsimp only; rw [floor_step_of_mem_Ico hτ t₀ ⟨ht.1, hlt⟩]
private lemma zohContPos_eq_on_Icc (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ)) :
    zohContPos τ t₀ p₀ v₀ U t = zohRolloutPos τ p₀ v₀ U n +
      zohRolloutVel τ v₀ U n * (t - (t₀ + n * τ)) +
      (zohControlAt U n / 2) * (t - (t₀ + n * τ)) ^ 2 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [zohContPos_sample hτ t₀ p₀ v₀ U (n + 1), zohRolloutPos_succ, zohNextPos_apply]
    push_cast; ring
  · rw [zohContPos_def, ite_eq_right_iff.mpr fun h ↦ by
      nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) n]]
    dsimp only; rw [floor_step_of_mem_Ico hτ t₀ ⟨ht.1, hlt⟩]
omit hτ in
private lemma zohContPos_eq_on_Iic {t : ℝ} (ht : t ≤ t₀) :
    zohContPos τ t₀ p₀ v₀ U t = p₀ + v₀ * (t - t₀) := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [zohContPos_def, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
  · simp [zohContPos_def]

private lemma hasDerivWithinAt_zohContPos_Icc (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ)) :
    HasDerivWithinAt (zohContPos τ t₀ p₀ v₀ U) (zohContVel τ t₀ v₀ U t)
      (Set.Icc (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ)) t := by
  rw [zohContVel_eq_on_Icc hτ t₀ v₀ U n ht]
  have hs : HasDerivAt (fun s ↦ s - (t₀ + (n : ℝ) * τ)) 1 t := (hasDerivAt_id t).sub_const _
  exact ((((hasDerivAt_const t _).add (hs.const_mul _)).add
    ((hs.pow 2).const_mul _)).congr_deriv (by ring)).hasDerivWithinAt.congr
    (fun s h ↦ zohContPos_eq_on_Icc hτ t₀ p₀ v₀ U n h) (zohContPos_eq_on_Icc hτ t₀ p₀ v₀ U n ht)

private lemma hasDerivAt_zohContPos (t : ℝ) :
    HasDerivAt (zohContPos τ t₀ p₀ v₀ U) (zohContVel τ t₀ v₀ U t) t := by
  have hlin (x : ℝ) : HasDerivAt (fun s ↦ p₀ + v₀ * (s - t₀)) v₀ x :=
    ((hasDerivAt_const x p₀).add (((hasDerivAt_id x).sub_const t₀).const_mul v₀)).congr_deriv
      (by ring)
  by_cases hlt : t < t₀
  · rw [zohContVel_def, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    exact (hlin t).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
      zohContPos_eq_on_Iic (τ := τ) t₀ p₀ v₀ U hs.le)
  · set n := ⌊(t - t₀) / τ⌋₊
    obtain ⟨hlo, hhi⟩ : t ∈ Set.Ico (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ) :=
      floor_mem_Ico hτ t₀ (not_lt.mp hlt)
    rcases eq_or_lt_of_le hlo with hteq | hgt
    · rw [← hteq] at hhi ⊢; rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      refine HasDerivWithinAt.union ?_ ((hasDerivWithinAt_zohContPos_Icc hτ t₀ p₀ v₀ U n
        ⟨le_rfl, hhi.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hhi))
      cases n with
      | zero =>
        rw [zohContVel_sample hτ t₀ v₀ U 0]
        simp only [Nat.cast_zero, zero_mul, add_zero, zohRolloutVel_zero]
        exact (hlin t₀).hasDerivWithinAt.congr (fun _ ↦ zohContPos_eq_on_Iic t₀ p₀ v₀ U)
          (zohContPos_eq_on_Iic t₀ p₀ v₀ U le_rfl)
      | succ m =>
        have hlt_p : t₀ + (m : ℝ) * τ < t₀ + ((m + 1 : ℕ) : ℝ) * τ := by push_cast; linarith
        exact (hasDerivWithinAt_zohContPos_Icc hτ t₀ p₀ v₀ U m ⟨hlt_p.le, le_rfl⟩)
          |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt_p)
    · exact (hasDerivWithinAt_zohContPos_Icc hτ t₀ p₀ v₀ U n ⟨hgt.le, hhi.le⟩).hasDerivAt
        (Icc_mem_nhds hgt hhi)

private lemma isVehicleTrajectoryOn_zohCont_prefix :
    ∀ k ≤ H, IsVehicleTrajectoryOn (zohContPos τ t₀ p₀ v₀ U) (zohContVel τ t₀ v₀ U)
      (zohContControl τ t₀ U) t₀ (t₀ + (k : ℝ) * τ)
  | 0, _ => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact isVehicleTrajectoryOn_of_const_accel (v₀ := v₀) (a := 0)
      (fun t _ ↦ hasDerivAt_zohContPos hτ t₀ p₀ v₀ U t)
      (fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; simpa using zohContVel_sample hτ t₀ v₀ U 0)
      (fun _ hs ↦ False.elim (lt_irrefl _ (hs.1.trans hs.2)))
  | k + 1, hk =>
    (isVehicleTrajectoryOn_zohCont_prefix k (Nat.le_of_succ_le hk)).trans
      (isVehicleTrajectoryOn_of_const_accel (v₀ := zohRolloutVel τ v₀ U k) (a := zohControlAt U k)
        (fun t _ ↦ hasDerivAt_zohContPos hτ t₀ p₀ v₀ U t)
        (fun t ht ↦ zohContVel_eq_on_Icc hτ t₀ v₀ U k ht) fun s hs ↦ by
          rw [zohContControl_def, floor_step_of_mem_Ico hτ t₀ ⟨hs.1.le, hs.2⟩,
            Nat.min_eq_left (Nat.le_sub_one_of_lt hk)])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast; linarith)

/-- Continuous-time longitudinal trajectory lift and sample-point exactness of ZOH rollout. -/
theorem isVehicleTrajectoryOn_zohCont :
    IsVehicleTrajectoryOn (zohContPos τ t₀ p₀ v₀ U) (zohContVel τ t₀ v₀ U)
      (zohContControl τ t₀ U) t₀ (t₀ + (H : ℝ) * τ) ∧
      ∀ n ≤ H, zohContPos τ t₀ p₀ v₀ U (t₀ + (n : ℝ) * τ) = zohRolloutPos τ p₀ v₀ U n ∧
        zohContVel τ t₀ v₀ U (t₀ + (n : ℝ) * τ) = zohRolloutVel τ v₀ U n :=
  ⟨isVehicleTrajectoryOn_zohCont_prefix hτ t₀ p₀ v₀ U H le_rfl,
    fun n _ ↦ ⟨zohContPos_sample hτ t₀ p₀ v₀ U n, zohContVel_sample hτ t₀ v₀ U n⟩⟩

/-- Inter-sample speed bound preservation on `[t₀, t₀ + H \tau]` from discrete sample bounds. -/
theorem zohContVel_mem_Icc {vMin vMax : ℝ}
    (hv : ∀ n ≤ H, zohRolloutVel τ v₀ U n ∈ Set.Icc vMin vMax)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + (H : ℝ) * τ)) :
    zohContVel τ t₀ v₀ U t ∈ Set.Icc vMin vMax := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [zohContVel_sample hτ t₀ v₀ U H]; exact hv H le_rfl
  · set n := ⌊(t - t₀) / τ⌋₊
    obtain ⟨hlo, hhi⟩ : t ∈ Set.Ico (t₀ + (n : ℝ) * τ) (t₀ + ((n + 1 : ℕ) : ℝ) * τ) :=
      floor_mem_Ico hτ t₀ ht.1
    have hn_lt : n < H := by
      rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr ht.1) hτ.le), div_lt_iff₀ hτ]; linarith
    let θ := (t - (t₀ + (n : ℝ) * τ)) / τ
    have hθ : θ ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hlo) hτ.le,
      (div_le_one hτ).mpr (by push_cast at hhi; linarith)⟩
    have hconv : zohContVel τ t₀ v₀ U t =
        (1 - θ) * zohRolloutVel τ v₀ U n + θ * zohRolloutVel τ v₀ U (n + 1) := by
      rw [zohContVel_eq_on_Icc hτ t₀ v₀ U n ⟨hlo, hhi.le⟩, zohRolloutVel_succ, zohNextVel_apply]
      linear_combination -zohControlAt U n * (div_mul_cancel₀ (t - (t₀ + (n : ℝ) * τ)) hτ.ne')
    rw [hconv]; exact ⟨by nlinarith [hθ.1, hθ.2, (hv n hn_lt.le).1, (hv (n + 1) hn_lt).1],
      by nlinarith [hθ.1, hθ.2, (hv n hn_lt.le).2, (hv (n + 1) hn_lt).2]⟩
end ContBridge

/-- Continuous-time control box preservation when `0 < H` and `U m \in [uMin, uMax]`. -/
theorem zohContControl_mem_Icc {H : ℕ} {uMin uMax : ℝ} (hH : 0 < H) (τ t₀ : ℝ)
    (U : Fin H → ℝ) (hu : ∀ m : Fin H, U m ∈ Set.Icc uMin uMax) (t : ℝ) :
    zohContControl τ t₀ U t ∈ Set.Icc uMin uMax := by
  have hlt := lt_of_le_of_lt (Nat.min_le_right ⌊(t - t₀) / τ⌋₊ _) (Nat.sub_lt hH Nat.one_pos)
  rw [zohContControl_def, zohControlAt_of_lt U hlt]; exact hu ⟨_, hlt⟩

/-! ### 2. Worst-Case PV-0 Braking Prediction and Multi-Step Safety Envelope -/

/-- Worst-case preceding-vehicle control law `\max(u_{\min}, (v_{\min} - v_0) / \tau)`. -/
noncomputable def pvWorstCaseControl (τ vMin uMin v₀ : ℝ) : ℝ := max uMin ((vMin - v₀) / τ)
theorem pvWorstCaseControl_def (τ vMin uMin v₀ : ℝ) :
    pvWorstCaseControl τ vMin uMin v₀ = max uMin ((vMin - v₀) / τ) := by rfl
@[simp, grind =] theorem pvWorstCaseControl_apply (τ vMin uMin v₀ : ℝ) :
    pvWorstCaseControl τ vMin uMin v₀ = max uMin ((vMin - v₀) / τ) := by rfl
/-- Next speed under `pvWorstCaseControl` (`0 < \tau`) is `\max(v_0 + u_{\min}\tau, v_{\min})`. -/
theorem zohNextVel_pvWorstCaseControl {τ : ℝ} (hτ : 0 < τ) (vMin uMin v₀ : ℝ) :
    zohNextVel τ v₀ (pvWorstCaseControl τ vMin uMin v₀) = max (v₀ + uMin * τ) vMin := by
  rw [zohNextVel_def, pvWorstCaseControl_def, max_mul_of_nonneg _ _ hτ.le, add_max,
    div_mul_cancel₀ _ hτ.ne', add_sub_cancel]

/-- Multi-step worst-case predicted speed sequence for PV `0`. -/
noncomputable def pvPredVel (τ vMin uMin v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => zohNextVel τ (pvPredVel τ vMin uMin v₀ n)
      (pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ n))
@[simp, grind =] theorem pvPredVel_zero (τ vMin uMin v₀ : ℝ) :
    pvPredVel τ vMin uMin v₀ 0 = v₀ := by rfl
@[simp, grind =] theorem pvPredVel_succ (τ vMin uMin v₀ : ℝ) (n : ℕ) :
    pvPredVel τ vMin uMin v₀ (n + 1) = zohNextVel τ (pvPredVel τ vMin uMin v₀ n)
      (pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ n)) := by rfl
/-- Multi-step worst-case predicted position sequence for PV `0`. -/
noncomputable def pvPredPos (τ vMin uMin p₀ v₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | n + 1 => zohNextPos τ (pvPredPos τ vMin uMin p₀ v₀ n) (pvPredVel τ vMin uMin v₀ n)
      (pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ n))
@[simp, grind =] theorem pvPredPos_zero (τ vMin uMin p₀ v₀ : ℝ) :
    pvPredPos τ vMin uMin p₀ v₀ 0 = p₀ := by rfl
@[simp, grind =] theorem pvPredPos_succ (τ vMin uMin p₀ v₀ : ℝ) (n : ℕ) :
    pvPredPos τ vMin uMin p₀ v₀ (n + 1) =
      zohNextPos τ (pvPredPos τ vMin uMin p₀ v₀ n) (pvPredVel τ vMin uMin v₀ n)
        (pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ n)) := by rfl
/-- Multi-step worst-case braking control sequence for PV `0`. -/
noncomputable def pvPredControl (τ vMin uMin v₀ : ℝ) (n : ℕ) : ℝ :=
  pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ n)
theorem pvPredControl_def (τ vMin uMin v₀ : ℝ) (n : ℕ) :
    pvPredControl τ vMin uMin v₀ n =
      pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ n) := by rfl
@[simp, grind =] theorem pvPredControl_apply (τ vMin uMin v₀ : ℝ) (n : ℕ) :
    pvPredControl τ vMin uMin v₀ n = max uMin ((vMin - pvPredVel τ vMin uMin v₀ n) / τ) := by rfl
theorem pvPredControl_zero (τ vMin uMin v₀ : ℝ) :
    pvPredControl τ vMin uMin v₀ 0 = pvWorstCaseControl τ vMin uMin v₀ := by rfl
theorem pvPredControl_succ (τ vMin uMin v₀ : ℝ) (n : ℕ) :
    pvPredControl τ vMin uMin v₀ (n + 1) =
      pvWorstCaseControl τ vMin uMin (pvPredVel τ vMin uMin v₀ (n + 1)) := by rfl

/-- Speed interval invariance of `pvPredVel` on `[vMin, vMax]` under braking (`uMin \le 0`). -/
theorem pvPredVel_mem_Icc {τ vMin vMax uMin v₀ : ℝ} (hτ : 0 < τ) (huMin : uMin ≤ 0)
    (hv₀ : v₀ ∈ Set.Icc vMin vMax) : ∀ n : ℕ, pvPredVel τ vMin uMin v₀ n ∈ Set.Icc vMin vMax
  | 0 => hv₀
  | n + 1 => by
    have ih := pvPredVel_mem_Icc hτ huMin hv₀ n
    rw [pvPredVel_succ, zohNextVel_pvWorstCaseControl hτ]
    exact ⟨le_max_right _ _, max_le (by nlinarith [ih.2]) (ih.1.trans ih.2)⟩
/-- State and braking-input box bounds for the worst-case PV `0` rollout. -/
theorem pvPred_bounds {τ vMin vMax uMin uMax v₀ : ℝ} (hτ : 0 < τ) (huMin : uMin ≤ 0)
    (huMax : 0 ≤ uMax) (hv₀ : v₀ ∈ Set.Icc vMin vMax) (n : ℕ) :
    pvPredVel τ vMin uMin v₀ n ∈ Set.Icc vMin vMax ∧
      pvPredControl τ vMin uMin v₀ n ∈ Set.Icc uMin 0 ∧
      pvPredControl τ vMin uMin v₀ n ∈ Set.Icc uMin uMax := by
  have hv := pvPredVel_mem_Icc hτ huMin hv₀ n
  have hc : pvPredControl τ vMin uMin v₀ n ∈ Set.Icc uMin 0 :=
    ⟨pvPredControl_apply .. ▸ le_max_left _ _, pvPredControl_apply .. ▸
      max_le huMin (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.1) hτ.le)⟩
  exact ⟨hv, hc, ⟨hc.1, hc.2.trans huMax⟩⟩
/-- Multi-step lower-envelope theorem for any admissible discrete ZOH PV `0` trajectory. -/
theorem pvPred_le_of_admissible_zoh {τ vMin uMin pInit₀ vInit₀ : ℝ} {p₀ v₀ u₀ : ℕ → ℝ} {n : ℕ}
    (hτ : 0 < τ) (hp₀ : pvPredPos τ vMin uMin pInit₀ vInit₀ 0 ≤ p₀ 0)
    (hv₀ : pvPredVel τ vMin uMin vInit₀ 0 ≤ v₀ 0)
    (hadm : ∀ m < n, p₀ (m + 1) = zohNextPos τ (p₀ m) (v₀ m) (u₀ m) ∧
      v₀ (m + 1) = zohNextVel τ (v₀ m) (u₀ m) ∧ uMin ≤ u₀ m ∧ vMin ≤ v₀ (m + 1)) :
    pvPredVel τ vMin uMin vInit₀ n ≤ v₀ n ∧ pvPredPos τ vMin uMin pInit₀ vInit₀ n ≤ p₀ n := by
  induction n with
  | zero => exact ⟨hv₀, hp₀⟩
  | succ m ih =>
    obtain ⟨hvm, hpm⟩ := ih fun j hj ↦ hadm j (Nat.lt_succ_of_lt hj)
    obtain ⟨hp_step, hv_step, hu_min, hv_min⟩ := hadm m (Nat.lt_succ_self m)
    have hv_succ : pvPredVel τ vMin uMin vInit₀ (m + 1) ≤ v₀ (m + 1) := by
      rw [pvPredVel_succ, zohNextVel_pvWorstCaseControl hτ]
      exact max_le (by rw [hv_step, zohNextVel_apply]; nlinarith) hv_min
    exact ⟨hv_succ, by rw [pvPredPos_succ, zohNextPos_eq_trapezoid, ← pvPredVel_succ, hp_step,
      zohNextPos_eq_trapezoid, ← hv_step]; nlinarith⟩
/-- Robust rear-end safety transfer from worst-case predicted PV `0` to any admissible PV `0`. -/
theorem isRearEndSafe_pv_of_predicted {τ lc ρ₁ s₀ vMin uMin pInit₀ vInit₀ p₁ v₁ : ℝ}
    {p₀ v₀ u₀ : ℕ → ℝ} {n : ℕ} (hτ : 0 < τ) (hp₀ : pvPredPos τ vMin uMin pInit₀ vInit₀ 0 ≤ p₀ 0)
    (hv₀ : pvPredVel τ vMin uMin vInit₀ 0 ≤ v₀ 0)
    (hadm : ∀ m < n, p₀ (m + 1) = zohNextPos τ (p₀ m) (v₀ m) (u₀ m) ∧
      v₀ (m + 1) = zohNextVel τ (v₀ m) (u₀ m) ∧ uMin ≤ u₀ m ∧ vMin ≤ v₀ (m + 1))
    (hsafe : safeGap ρ₁ s₀ v₁ ≤ pvPredPos τ vMin uMin pInit₀ vInit₀ n - p₁ - lc) :
    safeGap ρ₁ s₀ v₁ ≤ p₀ n - p₁ - lc := by
  linarith [(pvPred_le_of_admissible_zoh hτ hp₀ hv₀ hadm).2]

/-! ### 3. Coupled Multi-Vehicle CTH-RV Horizon Rollout -/

/-- Stacked safe time headway vector `[\rho_2, \dots, \rho_N]^T \in \mathbb{R}^{N-1}`. -/
def hdvRhoVec (N : ℕ) (ρ : ℕ → ℝ) : Fin (N - 1) → ℝ := fun j ↦ ρ (j.1 + 2)
theorem hdvRhoVec_def (N : ℕ) (ρ : ℕ → ℝ) : hdvRhoVec N ρ = fun j ↦ ρ (j.1 + 2) := by rfl
@[simp, grind =] theorem hdvRhoVec_apply (N : ℕ) (ρ : ℕ → ℝ) (j : Fin (N - 1)) :
    hdvRhoVec N ρ j = ρ (j.1 + 2) := by rfl
/-- Stacked HDV speed vector `[v_2, \dots, v_N]^T \in \mathbb{R}^{N-1}`. -/
def hdvSpeedVec (N : ℕ) (v : ℕ → ℝ) : Fin (N - 1) → ℝ := fun j ↦ v (j.1 + 2)
theorem hdvSpeedVec_def (N : ℕ) (v : ℕ → ℝ) : hdvSpeedVec N v = fun j ↦ v (j.1 + 2) := by rfl
@[simp, grind =] theorem hdvSpeedVec_apply (N : ℕ) (v : ℕ → ℝ) (j : Fin (N - 1)) :
    hdvSpeedVec N v j = v (j.1 + 2) := by rfl

section Rollout
variable {H : ℕ} (N : ℕ) (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ)
  (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ)

/-- One-step coupled multi-vehicle RHC prediction operator mapping `(p, v)` at `n` to `n + 1`. -/
noncomputable def rhcPredStep (n : ℕ) (pv : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun | 0 => zohNextPos τ (pv.1 0) (pv.2 0) (pvWorstCaseControl τ vMin uMin (pv.2 0))
       | 1 => zohNextPos τ (pv.1 1) (pv.2 1) (zohControlAt U₁ n)
       | m + 2 => pv.1 (m + 2) + (τ / 2) * (pv.2 (m + 2) + linearPredict (γHat (m + 2))
           ![pv.2 (m + 2), pv.1 (m + 1) - pv.1 (m + 2) - lc, pv.2 (m + 1)]),
   fun | 0 => zohNextVel τ (pv.2 0) (pvWorstCaseControl τ vMin uMin (pv.2 0))
       | 1 => zohNextVel τ (pv.2 1) (zohControlAt U₁ n)
       | m + 2 => linearPredict (γHat (m + 2))
           ![pv.2 (m + 2), pv.1 (m + 1) - pv.1 (m + 2) - lc, pv.2 (m + 1)])
theorem rhcPredStep_def (n : ℕ) (pv : (ℕ → ℝ) × (ℕ → ℝ)) :
    rhcPredStep τ lc vMin uMin γHat U₁ n pv =
      (fun | 0 => zohNextPos τ (pv.1 0) (pv.2 0) (pvWorstCaseControl τ vMin uMin (pv.2 0))
           | 1 => zohNextPos τ (pv.1 1) (pv.2 1) (zohControlAt U₁ n)
           | m + 2 => pv.1 (m + 2) + (τ / 2) * (pv.2 (m + 2) + linearPredict (γHat (m + 2))
               ![pv.2 (m + 2), pv.1 (m + 1) - pv.1 (m + 2) - lc, pv.2 (m + 1)]),
       fun | 0 => zohNextVel τ (pv.2 0) (pvWorstCaseControl τ vMin uMin (pv.2 0))
           | 1 => zohNextVel τ (pv.2 1) (zohControlAt U₁ n)
           | m + 2 => linearPredict (γHat (m + 2))
               ![pv.2 (m + 2), pv.1 (m + 1) - pv.1 (m + 2) - lc, pv.2 (m + 1)]) := by rfl

private noncomputable def rhcPredState : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (pInit, vInit)
  | n + 1 => rhcPredStep τ lc vMin uMin γHat U₁ n (rhcPredState n)

/-- Multi-vehicle predicted position `\hat{p}_i(k + n)` at horizon step `n` for vehicle `i`. -/
noncomputable def rhcPredPos (i n : ℕ) : ℝ :=
  (rhcPredState τ lc vMin uMin pInit vInit γHat U₁ n).1 i
/-- Multi-vehicle predicted speed `\hat{v}_i(k + n)` at horizon step `n` for vehicle `i`. -/
noncomputable def rhcPredVel (i n : ℕ) : ℝ :=
  (rhcPredState τ lc vMin uMin pInit vInit γHat U₁ n).2 i

local notation "rPos" => rhcPredPos τ lc vMin uMin pInit vInit γHat U₁
local notation "rVel" => rhcPredVel τ lc vMin uMin pInit vInit γHat U₁

/-- Multi-vehicle predicted discrete acceleration `\hat{u}_i(k + n)` over step `[n, n + 1]`. -/
noncomputable def rhcPredAccel (i n : ℕ) : ℝ :=
  match i with
  | 0 => pvPredControl τ vMin uMin (vInit 0) n
  | 1 => zohControlAt U₁ n
  | m + 2 => (rVel (m + 2) (n + 1) - rVel (m + 2) n) / τ

local notation "rAcc" => rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁

theorem rhcPredAccel_def (i n : ℕ) : rAcc i n = match i with
    | 0 => pvPredControl τ vMin uMin (vInit 0) n
    | 1 => zohControlAt U₁ n
    | m + 2 => (rVel (m + 2) (n + 1) - rVel (m + 2) n) / τ := by rfl

@[simp, grind =] theorem rhcPredPos_zero (i : ℕ) : rPos i 0 = pInit i := by rfl
@[simp, grind =] theorem rhcPredVel_zero (i : ℕ) : rVel i 0 = vInit i := by rfl
@[simp, grind =] theorem rhcPredVel_pv : ∀ n : ℕ, rVel 0 n = pvPredVel τ vMin uMin (vInit 0) n
  | 0 => by rfl
  | n + 1 => by
    change zohNextVel τ (rVel 0 n) (pvWorstCaseControl τ vMin uMin (rVel 0 n)) = _
    rw [rhcPredVel_pv n, pvPredVel_succ]
@[simp, grind =] theorem rhcPredPos_pv :
    ∀ n : ℕ, rPos 0 n = pvPredPos τ vMin uMin (pInit 0) (vInit 0) n
  | 0 => by rfl
  | n + 1 => by
    change zohNextPos τ (rPos 0 n) (rVel 0 n) (pvWorstCaseControl τ vMin uMin (rVel 0 n)) = _
    rw [rhcPredPos_pv n, rhcPredVel_pv τ lc vMin uMin pInit vInit γHat U₁ n, pvPredPos_succ]
@[simp, grind =] theorem rhcPredVel_cav : ∀ n : ℕ, rVel 1 n = zohRolloutVel τ (vInit 1) U₁ n
  | 0 => by rfl
  | n + 1 => by change zohNextVel τ (rVel 1 n) (zohControlAt U₁ n) = _; rw [rhcPredVel_cav n]; rfl
@[simp, grind =] theorem rhcPredPos_cav :
    ∀ n : ℕ, rPos 1 n = zohRolloutPos τ (pInit 1) (vInit 1) U₁ n
  | 0 => by rfl
  | n + 1 => by
    change zohNextPos τ (rPos 1 n) (rVel 1 n) (zohControlAt U₁ n) = _
    rw [rhcPredPos_cav n, rhcPredVel_cav τ lc vMin uMin pInit vInit γHat U₁ n, zohRolloutPos_succ]
@[simp, grind =] theorem rhcPredVel_hdv_succ (m n : ℕ) : rVel (m + 2) (n + 1) =
    linearPredict (γHat (m + 2))
      ![rVel (m + 2) n, rPos (m + 1) n - rPos (m + 2) n - lc, rVel (m + 1) n] := by rfl
@[simp, grind =] theorem rhcPredPos_hdv_succ (m n : ℕ) : rPos (m + 2) (n + 1) =
    rPos (m + 2) n + (τ / 2) * (rVel (m + 2) n + rVel (m + 2) (n + 1)) := by rfl
theorem rhcPredVel_succ_of_two_le {i : ℕ} (hi : 2 ≤ i) (n : ℕ) : rVel i (n + 1) =
    linearPredict (γHat i) ![rVel i n, rPos (i - 1) n - rPos i n - lc, rVel (i - 1) n] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega]; rfl
theorem rhcPredPos_succ_of_two_le {i : ℕ} (hi : 2 ≤ i) (n : ℕ) :
    rPos i (n + 1) = rPos i n + (τ / 2) * (rVel i n + rVel i (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 2 m]; rfl
@[simp, grind =] theorem rhcPredAccel_pv (n : ℕ) :
    rAcc 0 n = pvPredControl τ vMin uMin (vInit 0) n := by rfl
@[simp, grind =] theorem rhcPredAccel_cav (n : ℕ) : rAcc 1 n = zohControlAt U₁ n := by rfl
@[simp, grind =] theorem rhcPredAccel_hdv (m n : ℕ) :
    rAcc (m + 2) n = (rVel (m + 2) (n + 1) - rVel (m + 2) n) / τ := by rfl
theorem rhcPredAccel_of_two_le {i : ℕ} (hi : 2 ≤ i) (n : ℕ) :
    rAcc i n = (rVel i (n + 1) - rVel i n) / τ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 2 m]; rfl

/-- Exact ZOH speed consistency across all vehicles `i` when `\tau \ne 0`. -/
theorem rhcPredVel_succ_eq_zohNextVel (hτ : τ ≠ 0) (i n : ℕ) :
    rVel i (n + 1) = zohNextVel τ (rVel i n) (rAcc i n) := by
  match i with
  | 0 => rw [rhcPredVel_pv, rhcPredVel_pv, rhcPredAccel_pv, pvPredVel_succ, pvPredControl_def]
  | 1 => rw [rhcPredVel_cav, rhcPredVel_cav, rhcPredAccel_cav, zohRolloutVel_succ]
  | m + 2 => rw [rhcPredAccel_hdv, zohNextVel_of_vel_diff hτ]

/-- Exact ZOH position consistency across all vehicles `i` when `\tau \ne 0`. -/
theorem rhcPredPos_succ_eq_zohNextPos (hτ : τ ≠ 0) (i n : ℕ) :
    rPos i (n + 1) = zohNextPos τ (rPos i n) (rVel i n) (rAcc i n) := by
  match i with
  | 0 => rw [rhcPredPos_pv, rhcPredPos_pv, rhcPredVel_pv, rhcPredAccel_pv, pvPredPos_succ,
      pvPredControl_def]
  | 1 => rw [rhcPredPos_cav, rhcPredPos_cav, rhcPredVel_cav, rhcPredAccel_cav, zohRolloutPos_succ]
  | m + 2 => rw [rhcPredAccel_hdv, zohNextPos_of_vel_diff hτ, rhcPredPos_hdv_succ]

/-- Exact CTH-RV prediction match across `platoonSet N` when `γHat i = cthRvParamVec`. -/
theorem rhcPred_eq_actual_of_cthRv (η ν ρCth : ℕ → ℝ) (p v : ℕ → ℕ → ℝ) (k n : ℕ)
    (hinit : ∀ i ∈ platoonSet N, pInit i = p i k ∧ vInit i = v i k)
    (hγ : ∀ i ∈ hdvSet N, γHat i = cthRvParamVec τ (η i) (ν i) (ρCth i))
    (hcav : ∀ m < n,
      p 1 (k + m + 1) = zohNextPos τ (p 1 (k + m)) (v 1 (k + m)) (zohControlAt U₁ m) ∧
        v 1 (k + m + 1) = zohNextVel τ (v 1 (k + m)) (zohControlAt U₁ m))
    (hhdv : ∀ m < n, ∀ i ∈ hdvSet N,
      v i (k + m + 1) = cthRvVehicleNextSpeed τ lc η ν ρCth p v i (k + m) ∧
        p i (k + m + 1) = p i (k + m) + (τ / 2) * (v i (k + m) + v i (k + m + 1))) :
    ∀ i ∈ platoonSet N, rPos i n = p i (k + n) ∧ rVel i n = v i (k + n) := by
  induction n with
  | zero =>
    intro i hi; simpa only [Nat.add_zero, rhcPredPos_zero, rhcPredVel_zero] using hinit i hi
  | succ m ih =>
    have ihm := ih (fun j hj ↦ hcav j (Nat.lt_succ_of_lt hj))
      (fun j hj i hi ↦ hhdv j (Nat.lt_succ_of_lt hj) i hi)
    intro i hi; rcases mem_platoonSet.mp hi with rfl | ⟨hi2, hiN⟩
    · obtain ⟨hp1, hv1⟩ := ihm 1 (by simp)
      obtain ⟨hp_s, hv_s⟩ := hcav m (Nat.lt_succ_self m)
      rw [rhcPredPos_cav, rhcPredVel_cav, zohRolloutPos_succ, zohRolloutVel_succ,
        ← rhcPredPos_cav τ lc vMin uMin pInit vInit γHat U₁ m,
        ← rhcPredVel_cav τ lc vMin uMin pInit vInit γHat U₁ m,
        hp1, hv1, ← Nat.add_assoc, hp_s, hv_s]; exact ⟨rfl, rfl⟩
    · have hi_hdv : i ∈ hdvSet N := mem_hdvSet.mpr ⟨hi2, hiN⟩
      obtain ⟨hp_c, hv_c⟩ := ihm i hi
      obtain ⟨hp_p, hv_p⟩ := ihm (i - 1) (by rw [mem_platoonSet]; omega)
      obtain ⟨hv_s, hp_s⟩ := hhdv m (Nat.lt_succ_self m) i hi_hdv
      have hv_eq : rVel i (m + 1) = v i (k + (m + 1)) := by
        rw [rhcPredVel_succ_of_two_le _ _ _ _ _ _ _ _ hi2, hγ i hi_hdv, hv_c, hp_p, hp_c, hv_p,
          linearPredict_apply, ← Nat.add_assoc, hv_s, cthRvVehicleNextSpeed_eq_dotProduct,
          cthRvRegressor_def, headway_def]
      exact ⟨by rw [rhcPredPos_succ_of_two_le _ _ _ _ _ _ _ _ hi2, hp_c, hv_c, hv_eq,
        ← Nat.add_assoc, hp_s], hv_eq⟩

/-- Predicted leader-follower total headway `e_{1,N}(k + n) = \sum_{i=2}^N \Delta \hat{p}_i`. -/
noncomputable def rhcLeaderFollowerGap (n : ℕ) : ℝ := ∑ i ∈ hdvSet N, headway lc rPos i n
theorem rhcLeaderFollowerGap_def (n : ℕ) :
    rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n =
      ∑ i ∈ hdvSet N, headway lc rPos i n := by rfl
@[simp, grind =] theorem rhcLeaderFollowerGap_apply (n : ℕ) :
    rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n =
      ∑ i ∈ hdvSet N, headway lc rPos i n := by rfl
/-- Telescoping identity for `rhcLeaderFollowerGap` when `1 \le N`. -/
theorem rhcLeaderFollowerGap_eq_sub (hN : 1 ≤ N) (n : ℕ) :
    rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n =
      rPos 1 n - rPos N n - ((N : ℝ) - 1) * lc := by
  rw [rhcLeaderFollowerGap_def, sum_hdvSet_headway hN]

/-- Predicted reference safe-gap sum `e_r(k + n) = \sum_{i=2}^N \hat{s}_i(k + n)`. -/
noncomputable def rhcReferenceGap (n : ℕ) : ℝ := ∑ i ∈ hdvSet N, vehicleSafeGap ρ s₀ rVel i n
theorem rhcReferenceGap_def (n : ℕ) :
    rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n =
      ∑ i ∈ hdvSet N, vehicleSafeGap ρ s₀ rVel i n := by rfl
@[simp, grind =] theorem rhcReferenceGap_apply (n : ℕ) :
    rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n =
      ∑ i ∈ hdvSet N, vehicleSafeGap ρ s₀ rVel i n := by rfl
/-- Vector inner-product decomposition `e_r = (N - 1) s_0 + \hat{\boldsymbol{\rho}}^T
\hat{\boldsymbol{w}}` (`1 \le N`). -/
theorem rhcReferenceGap_eq_add_dotProduct (hN : 1 ≤ N) (n : ℕ) :
    rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n =
      ((N : ℝ) - 1) * s₀ + hdvRhoVec N ρ ⬝ᵥ hdvSpeedVec N (fun i ↦ rVel i n) := by
  rw [rhcReferenceGap_def, sum_hdvSet_vehicleSafeGap hN]; congr 1
  simp only [dotProduct, hdvRhoVec_apply, hdvSpeedVec_apply]
  refine (Finset.sum_bij (fun (j : Fin (N - 1)) _ ↦ j.1 + 2)
    (fun j _ ↦ mem_hdvSet.mpr ⟨by omega, by have := j.2; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨hi2, hiN⟩ := mem_hdvSet.mp hi
  exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
end Rollout

private lemma rhcPred_congr_init {H N : ℕ} (τ lc vMin uMin : ℝ)
    {pInit₁ vInit₁ pInit₂ vInit₂ : ℕ → ℝ} (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ)
    (hinit : ∀ j ∈ vehicleSet N, pInit₁ j = pInit₂ j ∧ vInit₁ j = vInit₂ j) :
    ∀ n : ℕ, ∀ i ∈ vehicleSet N,
      rhcPredPos τ lc vMin uMin pInit₁ vInit₁ γHat U₁ i n =
        rhcPredPos τ lc vMin uMin pInit₂ vInit₂ γHat U₁ i n ∧
      rhcPredVel τ lc vMin uMin pInit₁ vInit₁ γHat U₁ i n =
        rhcPredVel τ lc vMin uMin pInit₂ vInit₂ γHat U₁ i n
  | 0, i, hi => hinit i hi
  | n + 1, 0, hi => by
    obtain ⟨hp, hv⟩ := hinit 0 hi; simp only [rhcPredPos_pv, rhcPredVel_pv, hp, hv, and_self]
  | n + 1, 1, hi => by
    obtain ⟨hp, hv⟩ := hinit 1 hi; simp only [rhcPredPos_cav, rhcPredVel_cav, hp, hv, and_self]
  | n + 1, m + 2, hi => by
    have hm2 : m + 2 ≤ N := mem_vehicleSet.mp hi
    obtain ⟨hp_c, hv_c⟩ := rhcPred_congr_init τ lc vMin uMin γHat U₁ hinit n (m + 2) hi
    obtain ⟨hp_p, hv_p⟩ :=
      rhcPred_congr_init τ lc vMin uMin γHat U₁ hinit n (m + 1) (mem_vehicleSet.mpr (by omega))
    have hv_n : rhcPredVel τ lc vMin uMin pInit₁ vInit₁ γHat U₁ (m + 2) (n + 1) =
        rhcPredVel τ lc vMin uMin pInit₂ vInit₂ γHat U₁ (m + 2) (n + 1) := by
      simp only [rhcPredVel_hdv_succ, hp_c, hv_c, hp_p, hv_p]
    exact ⟨by rw [rhcPredPos_hdv_succ, rhcPredPos_hdv_succ, hp_c, hv_c, hv_n], hv_n⟩

/-- Zero-delay observability of the multi-vehicle RHC prediction from `informationSet N p v t`. -/
theorem rhcPred_congr_of_informationSet_eq {T : Type*} {H N : ℕ} {p₁ v₁ p₂ v₂ : ℕ → T → ℝ}
    {t : T} (τ lc vMin uMin : ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) (n : ℕ) {i : ℕ}
    (hi : i ∈ vehicleSet N) :
    rhcPredPos τ lc vMin uMin (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat U₁ i n =
        rhcPredPos τ lc vMin uMin (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat U₁ i n ∧
      rhcPredVel τ lc vMin uMin (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat U₁ i n =
        rhcPredVel τ lc vMin uMin (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat U₁ i n ∧
      rhcPredAccel τ lc vMin uMin (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat U₁ i n =
        rhcPredAccel τ lc vMin uMin (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat U₁ i n := by
  have hobs := (observables_congr_of_informationSet_eq hI).1
  obtain ⟨hp, hv⟩ := rhcPred_congr_init τ lc vMin uMin γHat U₁ hobs n i hi
  refine ⟨hp, hv, ?_⟩; match i with
  | 0 => simp only [rhcPredAccel_pv, (hobs 0 hi).2]
  | 1 => simp only [rhcPredAccel_cav]
  | m + 2 => rw [rhcPredAccel_hdv, rhcPredAccel_hdv,
      (rhcPred_congr_init τ lc vMin uMin γHat U₁ hobs (n + 1) (m + 2) hi).2, hv]

/-! ### 4. Bundled `AffineMap` Representation of Horizon Trajectories and Residuals -/

private lemma affineSum_apply {ι : Type*} {H : ℕ} (s : Finset ι)
    (f : ι → (Fin H → ℝ) →ᵃ[ℝ] ℝ) (u : Fin H → ℝ) : (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
private lemma linearPredict_vec3 (γ : Fin 3 → ℝ) (a b c : ℝ) :
    linearPredict γ ![a, b, c] = γ 0 * a + γ 1 * b + γ 2 * c := by
  rw [linearPredict_apply, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- Bundled `AffineMap` evaluating `zohControlAt U₁ n` on `U₁ : Fin H → ℝ`. -/
def zohControlAtAffine {H : ℕ} (n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  if hn : n < H then (LinearMap.proj (R := ℝ) (⟨n, hn⟩ : Fin H)).toAffineMap
  else AffineMap.const ℝ (Fin H → ℝ) 0
@[simp, grind =] theorem zohControlAtAffine_apply {H : ℕ} (n : ℕ) (U₁ : Fin H → ℝ) :
    zohControlAtAffine n U₁ = zohControlAt U₁ n := by
  dsimp only [zohControlAtAffine, zohControlAt]; split_ifs <;> rfl

section AffineRollout
variable {H : ℕ} (N : ℕ) (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ)

private noncomputable def rhcPredStateAffine :
    ℕ → (ℕ → ((Fin H → ℝ) →ᵃ[ℝ] ℝ)) × (ℕ → ((Fin H → ℝ) →ᵃ[ℝ] ℝ))
  | 0 => (fun i ↦ AffineMap.const ℝ (Fin H → ℝ) (pInit i),
      fun i ↦ AffineMap.const ℝ (Fin H → ℝ) (vInit i))
  | n + 1 =>
      let prev := rhcPredStateAffine n
      let cth (m : ℕ) := γHat (m + 2) 0 • prev.2 (m + 2) +
        γHat (m + 2) 1 • (prev.1 (m + 1) - prev.1 (m + 2) - AffineMap.const ℝ (Fin H → ℝ) lc) +
        γHat (m + 2) 2 • prev.2 (m + 1)
      (fun | 0 => AffineMap.const ℝ (Fin H → ℝ)
               (pvPredPos τ vMin uMin (pInit 0) (vInit 0) (n + 1))
           | 1 => prev.1 1 + τ • prev.2 1 + (τ ^ 2 / 2) • zohControlAtAffine n
           | m + 2 => prev.1 (m + 2) + (τ / 2) • (prev.2 (m + 2) + cth m),
       fun | 0 => AffineMap.const ℝ (Fin H → ℝ) (pvPredVel τ vMin uMin (vInit 0) (n + 1))
           | 1 => prev.2 1 + τ • zohControlAtAffine n
           | m + 2 => cth m)

/-- Bundled `AffineMap` evaluating `rhcPredPos` at `U₁ : Fin H → ℝ`. -/
noncomputable def rhcPredPosAffine (i n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  (rhcPredStateAffine τ lc vMin uMin pInit vInit γHat n).1 i
/-- Bundled `AffineMap` evaluating `rhcPredVel` at `U₁ : Fin H → ℝ`. -/
noncomputable def rhcPredVelAffine (i n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  (rhcPredStateAffine τ lc vMin uMin pInit vInit γHat n).2 i

local notation "rPosA" => rhcPredPosAffine (H := H) τ lc vMin uMin pInit vInit γHat
local notation "rVelA" => rhcPredVelAffine (H := H) τ lc vMin uMin pInit vInit γHat

private lemma rhcPredStateAffine_eval (U₁ : Fin H → ℝ) : ∀ n i : ℕ,
    (rhcPredStateAffine (H := H) τ lc vMin uMin pInit vInit γHat n).1 i U₁ =
        rhcPredPos τ lc vMin uMin pInit vInit γHat U₁ i n ∧
      (rhcPredStateAffine (H := H) τ lc vMin uMin pInit vInit γHat n).2 i U₁ =
        rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, 0 => by simp [rhcPredStateAffine]
  | n + 1, 1 => by
    obtain ⟨hp, hv⟩ := rhcPredStateAffine_eval U₁ n 1
    simp only [rhcPredStateAffine, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, zohControlAtAffine_apply, hp, hv, rhcPredPos_cav,
      rhcPredVel_cav, zohRolloutPos_succ, zohRolloutVel_succ, zohNextPos_apply, zohNextVel_apply]
    exact ⟨by ring, by ring⟩
  | n + 1, m + 2 => by
    obtain ⟨hp_c, hv_c⟩ := rhcPredStateAffine_eval U₁ n (m + 2)
    obtain ⟨hp_p, hv_p⟩ := rhcPredStateAffine_eval U₁ n (m + 1)
    simp only [rhcPredStateAffine, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, AffineMap.const_apply, hp_c, hp_p,
      hv_c, hv_p, rhcPredPos_hdv_succ, rhcPredVel_hdv_succ, linearPredict_vec3, and_self]

@[simp, grind =] theorem rhcPredPosAffine_apply (i n : ℕ) (U₁ : Fin H → ℝ) :
    rPosA i n U₁ = rhcPredPos τ lc vMin uMin pInit vInit γHat U₁ i n :=
  (rhcPredStateAffine_eval τ lc vMin uMin pInit vInit γHat U₁ n i).1
@[simp, grind =] theorem rhcPredVelAffine_apply (i n : ℕ) (U₁ : Fin H → ℝ) :
    rVelA i n U₁ = rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n :=
  (rhcPredStateAffine_eval τ lc vMin uMin pInit vInit γHat U₁ n i).2

/-- Bundled `AffineMap` evaluating `rhcPredAccel` at `U₁ : Fin H → ℝ`. -/
noncomputable def rhcPredAccelAffine (i n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ := match i with
  | 0 => AffineMap.const ℝ (Fin H → ℝ) (pvPredControl τ vMin uMin (vInit 0) n)
  | 1 => zohControlAtAffine n
  | m + 2 => τ⁻¹ • (rVelA (m + 2) (n + 1) - rVelA (m + 2) n)
@[simp, grind =] theorem rhcPredAccelAffine_apply (i n : ℕ) (U₁ : Fin H → ℝ) :
    rhcPredAccelAffine τ lc vMin uMin pInit vInit γHat i n U₁ =
      rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁ i n := by
  match i with
  | 0 => rfl
  | 1 => exact zohControlAtAffine_apply n U₁
  | m + 2 => simp only [rhcPredAccelAffine, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, rhcPredVelAffine_apply, rhcPredAccel_hdv, div_eq_inv_mul]
/-- Bundled `AffineMap` evaluating predicted headway `\Delta \hat{p}_i(k + n)` at `U₁`. -/
noncomputable def rhcPredHeadwayAffine (i n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  rPosA (i - 1) n - rPosA i n - AffineMap.const ℝ (Fin H → ℝ) lc
@[simp, grind =] theorem rhcPredHeadwayAffine_apply (i n : ℕ) (U₁ : Fin H → ℝ) :
    rhcPredHeadwayAffine τ lc vMin uMin pInit vInit γHat i n U₁ =
      headway lc (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁) i n := by
  simp only [rhcPredHeadwayAffine, FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply,
    rhcPredPosAffine_apply, headway_apply]
/-- Bundled `AffineMap` evaluating predicted safe following gap `\hat{s}_i(k + n)` at `U₁`. -/
noncomputable def rhcPredSafeGapAffine (i n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  (ρ i) • rVelA i n + AffineMap.const ℝ (Fin H → ℝ) s₀
@[simp, grind =] theorem rhcPredSafeGapAffine_apply (i n : ℕ) (U₁ : Fin H → ℝ) :
    rhcPredSafeGapAffine τ lc s₀ vMin uMin ρ pInit vInit γHat i n U₁ =
      vehicleSafeGap ρ s₀ (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) i n := by
  simp only [rhcPredSafeGapAffine, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, AffineMap.const_apply, rhcPredVelAffine_apply,
    vehicleSafeGap_apply]
/-- Bundled `AffineMap` evaluating `rhcLeaderFollowerGap` at `U₁ : Fin H → ℝ`. -/
noncomputable def rhcLeaderFollowerGapAffine (n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  ∑ i ∈ hdvSet N, rhcPredHeadwayAffine τ lc vMin uMin pInit vInit γHat i n
@[simp, grind =] theorem rhcLeaderFollowerGapAffine_apply (n : ℕ) (U₁ : Fin H → ℝ) :
    rhcLeaderFollowerGapAffine N τ lc vMin uMin pInit vInit γHat n U₁ =
      rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n := by
  dsimp only [rhcLeaderFollowerGapAffine]; rw [affineSum_apply, rhcLeaderFollowerGap_def]
  exact Finset.sum_congr rfl fun i _ ↦ rhcPredHeadwayAffine_apply ..
/-- Bundled `AffineMap` evaluating `rhcReferenceGap` at `U₁ : Fin H → ℝ`. -/
noncomputable def rhcReferenceGapAffine (n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  ∑ i ∈ hdvSet N, rhcPredSafeGapAffine τ lc s₀ vMin uMin ρ pInit vInit γHat i n
@[simp, grind =] theorem rhcReferenceGapAffine_apply (n : ℕ) (U₁ : Fin H → ℝ) :
    rhcReferenceGapAffine N τ lc s₀ vMin uMin ρ pInit vInit γHat n U₁ =
      rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n := by
  dsimp only [rhcReferenceGapAffine]; rw [affineSum_apply, rhcReferenceGap_def]
  exact Finset.sum_congr rfl fun i _ ↦ rhcPredSafeGapAffine_apply ..
/-- Bundled `AffineMap` evaluating the tracking residual `e_{1,N}(k + n) - e_r(k + n)` at `U₁`. -/
noncomputable def rhcTrackingResidualAffine (n : ℕ) : (Fin H → ℝ) →ᵃ[ℝ] ℝ :=
  rhcLeaderFollowerGapAffine N τ lc vMin uMin pInit vInit γHat n -
    rhcReferenceGapAffine N τ lc s₀ vMin uMin ρ pInit vInit γHat n
theorem rhcTrackingResidualAffine_def (n : ℕ) :
    rhcTrackingResidualAffine (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat n =
      rhcLeaderFollowerGapAffine N τ lc vMin uMin pInit vInit γHat n -
        rhcReferenceGapAffine N τ lc s₀ vMin uMin ρ pInit vInit γHat n := by rfl
@[simp, grind =] theorem rhcTrackingResidualAffine_apply (n : ℕ) (U₁ : Fin H → ℝ) :
    rhcTrackingResidualAffine N τ lc s₀ vMin uMin ρ pInit vInit γHat n U₁ =
      rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n -
        rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n := by
  simp only [rhcTrackingResidualAffine_def, FunLike.coe_sub, Pi.sub_apply,
    rhcLeaderFollowerGapAffine_apply, rhcReferenceGapAffine_apply]
end AffineRollout

/-- Every real-valued affine map on `Fin H → ℝ` is continuous. -/
theorem continuous_of_affineMap_pi {H : ℕ} (f : (Fin H → ℝ) →ᵃ[ℝ] ℝ) : Continuous f :=
  f.continuous_of_finiteDimensional

end Papers.arxiv_2205_10673
