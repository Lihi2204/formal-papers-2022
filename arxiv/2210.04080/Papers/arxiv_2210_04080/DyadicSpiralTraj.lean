module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04080.Relay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dyadic Infinite-Spiral Search Trajectory (`DyadicSpiralTraj`)

Lemma 4.4 of Coleman, Kranakis, Krizanc, and Morales-Ponce (`arXiv:2210.04080`,
`main.tex:720-739`) claims that under the `NoAxis / InvisibleBoundary` model, no online algorithm
can achieve a constant competitive ratio on instances where one robot starts at `S` without a
known lower bound on the critical distance `D`. Its proof relies at `main.tex:735` on Lemma 4.1
(`lm:meet_at_source`), which is itself refuted in `Lemma41Refute`.

This module constructs an explicit, valid `NoAxis / InvisibleBoundary` algorithm
`discretizedSpiralInvisibleAlg : NoAxisInvisibleAlg (fun I ↦ I.pos₁ = I.source ∨ I.pos₂ = I.source)`
whose trajectories depend strictly on `(C : InvisibleConfig)` and `(O₁, O₂ : O(2))` — with zero
dependence on `D` and no lower bound on `D` — and achieves constant competitive ratio `32` across
all `D > 0` and all disoriented local frames `O₁, O₂ : O(2)`.

## Main definitions

- `dyadicSpeed`: largest power of `2` not exceeding `v`.
- `dsSpeed`, `dsStart`, `dsEnd`: recursive dyadic `2π` spiral schedule converging before
  `4 * t_arr`.
- `dsSearchTraj`: globally `v`-Lipschitz `D`-independent search trajectory.

## Main results

- `dsStart_lt_four_mul`: uniform upper bound `dsStart v t_arr m < 4 * t_arr`.
- `dsSearchTraj_lip`: global `v`-Lipschitz continuity on `[0, ∞)`.
- `dsSearchTraj_transform`, `dsSearchTraj_local`: `O(2)`-equivariance and local representation.

## References

- Jared Coleman, Evangelos Kranakis, Danny Krizanc, and Oscar Morales-Ponce,
  *Delivery to Safety with Two Cooperating Robots*, `arXiv:2210.04080`, Section 4.3, Lemma 4.4.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Dyadic speed quantization and infinite converging spiral schedule -/

private lemma exp_int_mul_log_two (k : ℤ) :
    Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos two_pos k)]

/-- Largest power of `2` not exceeding `v`: `2 ^ ⌊log₂ v⌋ ∈ (v / 2, v]`. -/
public noncomputable def dyadicSpeed (v : ℝ) : ℝ :=
  (2 : ℝ) ^ ⌊Real.log v / Real.log 2⌋

/-- `dyadicSpeed v` is strictly positive. -/
public lemma dyadicSpeed_pos (v : ℝ) : 0 < dyadicSpeed v :=
  zpow_pos two_pos _

/-- `dyadicSpeed v ≤ v` for `0 < v`. -/
public lemma dyadicSpeed_le {v : ℝ} (hv : 0 < v) : dyadicSpeed v ≤ v := by
  unfold dyadicSpeed
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (⌊Real.log v / Real.log 2⌋ : ℝ) * Real.log 2 ≤ Real.log v :=
    (le_div_iff₀ hlog).mp (Int.floor_le _)
  have h2 := Real.exp_le_exp.mpr h1
  rwa [exp_int_mul_log_two, Real.exp_log hv] at h2

/-- `v < 2 * dyadicSpeed v` for `0 < v`. -/
public lemma lt_two_mul_dyadicSpeed {v : ℝ} (hv : 0 < v) : v < 2 * dyadicSpeed v := by
  unfold dyadicSpeed
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℤ := ⌊Real.log v / Real.log 2⌋
  have h1 : Real.log v < ((k : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one _)
  have h2 := Real.exp_lt_exp.mpr h1
  rw [Real.exp_log hv, ← Int.cast_one, ← Int.cast_add, exp_int_mul_log_two,
    zpow_add_one₀ (two_pos.ne')] at h2
  linarith

/-- `m`-th dyadic search speed `2 ^ (⌊log₂ (v / 16)⌋ - m)` for the fast searching robot. -/
public noncomputable def dsSpeed (v : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (⌊Real.log (v / 16) / Real.log 2⌋ - (m : ℤ))

/-- Every dyadic search speed `dsSpeed v m` is strictly positive. -/
public lemma dsSpeed_pos (v : ℝ) (m : ℕ) : 0 < dsSpeed v m :=
  zpow_pos two_pos _

private lemma dsSpeed_eq_div_pow (v : ℝ) (m : ℕ) :
    dsSpeed v m = dsSpeed v 0 / (2 : ℝ) ^ m := by
  unfold dsSpeed
  simp only [Nat.cast_zero, sub_zero, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]

private lemma dsSpeed_succ (v : ℝ) (m : ℕ) :
    dsSpeed v (m + 1) = dsSpeed v m / 2 := by
  rw [dsSpeed_eq_div_pow v (m + 1), dsSpeed_eq_div_pow v m, pow_succ, div_div]

private lemma dsSpeed_zero_le {v : ℝ} (hv : 0 < v) : dsSpeed v 0 ≤ v / 16 := by
  unfold dsSpeed
  simp only [Nat.cast_zero, sub_zero]
  exact dyadicSpeed_le (by positivity)

private lemma dsSpeed_le_div {v : ℝ} (hv : 0 < v) (m : ℕ) :
    dsSpeed v m ≤ v / (16 * (2 : ℝ) ^ m) := by
  rw [dsSpeed_eq_div_pow]
  have h0 := dsSpeed_zero_le hv
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  rw [div_le_div_iff₀ hpow (by positivity)]
  have : v / 16 * (16 * (2 : ℝ) ^ m) = v * (2 : ℝ) ^ m := by ring
  nlinarith [mul_le_mul_of_nonneg_right h0 (show (0 : ℝ) ≤ 16 * (2 : ℝ) ^ m by positivity)]

/-- Every dyadic search speed `dsSpeed v m` is strictly less than `v`. -/
public lemma dsSpeed_lt {v : ℝ} (hv : 0 < v) (m : ℕ) : dsSpeed v m < v := by
  have h1 := dsSpeed_le_div hv m
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have h2 : v / (16 * (2 : ℝ) ^ m) ≤ v / 16 :=
    div_le_div_of_nonneg_left hv.le (by positivity) (by linarith)
  linarith

/-- Whenever `16 * dyadicSpeed v₁ ≤ v₂`, some dyadic epoch hits `dyadicSpeed v₁` exactly. -/
public lemma exists_dsSpeed_eq {v₁ v₂ : ℝ}
    (h16 : 16 * dyadicSpeed v₁ ≤ v₂) :
    ∃ m : ℕ, dsSpeed v₂ m = dyadicSpeed v₁ := by
  let k₁ : ℤ := ⌊Real.log v₁ / Real.log 2⌋
  let k₂ : ℤ := ⌊Real.log (v₂ / 16) / Real.log 2⌋
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle_val : (2 : ℝ) ^ k₁ ≤ v₂ / 16 := by
    have : dyadicSpeed v₁ = (2 : ℝ) ^ k₁ := rfl
    linarith
  have hk_le : k₁ ≤ k₂ := by
    have hlog_le : Real.log ((2 : ℝ) ^ k₁) ≤ Real.log (v₂ / 16) :=
      Real.log_le_log (zpow_pos two_pos k₁) hle_val
    rw [Real.log_zpow] at hlog_le
    exact Int.le_floor.mpr ((le_div_iff₀ hlog).mpr hlog_le)
  refine ⟨(k₂ - k₁).toNat, ?_⟩
  unfold dsSpeed
  have hcast : ((k₂ - k₁).toNat : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hk_le)
  change (2 : ℝ) ^ (k₂ - ((k₂ - k₁).toNat : ℤ)) = (2 : ℝ) ^ k₁
  rw [hcast, sub_sub_cancel]

/-- Recursive start times `T_m` of the `m`-th `2π` dyadic logarithmic spiral epoch. -/
public noncomputable def dsStart (v t_arr : ℝ) : ℕ → ℝ
  | 0 => v * t_arr / (v - dsSpeed v 0)
  | m + 1 =>
      spiralEndTime (dsSpeed v m) v 0 (dsStart v t_arr m) *
        (v + dsSpeed v m) / (v + dsSpeed v (m + 1))

/-- End time `T'_m` of the `m`-th `2π` logarithmic spiral epoch. -/
public noncomputable def dsEnd (v t_arr : ℝ) (m : ℕ) : ℝ :=
  spiralEndTime (dsSpeed v m) v 0 (dsStart v t_arr m)

/-- Unfolding lemma for `dsEnd`. -/
public lemma dsEnd_eq (v t_arr : ℝ) (m : ℕ) :
    dsEnd v t_arr m = spiralEndTime (dsSpeed v m) v 0 (dsStart v t_arr m) := by rfl

private lemma dsStart_zero_gt {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    t_arr < dsStart v t_arr 0 := by
  unfold dsStart
  have hu0 : 0 < dsSpeed v 0 := dsSpeed_pos v 0
  have hsub : 0 < v - dsSpeed v 0 := sub_pos.mpr (dsSpeed_lt hv 0)
  rw [lt_div_iff₀ hsub]
  nlinarith

/-- Every epoch start time `dsStart v t_arr m` is strictly positive. -/
public lemma dsStart_pos {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    ∀ m : ℕ, 0 < dsStart v t_arr m
  | 0 => lt_trans ht (dsStart_zero_gt hv ht)
  | m + 1 => by
      have hm := dsStart_pos hv ht m
      have hend : 0 < spiralEndTime (dsSpeed v m) v 0 (dsStart v t_arr m) :=
        lt_trans hm (spiralEndTime_gt (dsSpeed_pos v m) (dsSpeed_lt hv m) hm)
      have hnum : 0 < v + dsSpeed v m := by linarith [dsSpeed_pos v m]
      have hden : 0 < v + dsSpeed v (m + 1) := by linarith [dsSpeed_pos v (m + 1)]
      exact div_pos (mul_pos hend hnum) hden

private lemma dsStart_lt_dsEnd {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) (m : ℕ) :
    dsStart v t_arr m < dsEnd v t_arr m :=
  spiralEndTime_gt (dsSpeed_pos v m) (dsSpeed_lt hv m) (dsStart_pos hv ht m)

/-- Every spiral end time `dsEnd v t_arr m` precedes the next epoch start
`dsStart v t_arr (m + 1)`. -/
public lemma dsEnd_lt_dsStart_succ {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) (m : ℕ) :
    dsEnd v t_arr m < dsStart v t_arr (m + 1) := by
  have hend_pos : 0 < dsEnd v t_arr m :=
    lt_trans (dsStart_pos hv ht m) (dsStart_lt_dsEnd hv ht m)
  have hu_pos : 0 < dsSpeed v m := dsSpeed_pos v m
  have hden : 0 < v + dsSpeed v (m + 1) := by linarith [dsSpeed_pos v (m + 1)]
  change dsEnd v t_arr m < dsEnd v t_arr m * (v + dsSpeed v m) / (v + dsSpeed v (m + 1))
  rw [lt_div_iff₀ hden, dsSpeed_succ]
  nlinarith

private lemma dsStart_strictMono {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    StrictMono (dsStart v t_arr) :=
  strictMono_nat_of_lt_succ fun m ↦
    lt_trans (dsStart_lt_dsEnd hv ht m) (dsEnd_lt_dsStart_succ hv ht m)

private lemma dsStart_zero_le {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    dsStart v t_arr 0 ≤ (16 / 15) * t_arr := by
  unfold dsStart
  have hsub : (15 / 16 : ℝ) * v ≤ v - dsSpeed v 0 := by linarith [dsSpeed_zero_le hv]
  have hsub_pos : 0 < v - dsSpeed v 0 := by linarith
  rw [div_le_iff₀ hsub_pos]
  nlinarith

private lemma dsStart_zero_rad {v t_arr : ℝ} (hv : 0 < v) :
    v * (dsStart v t_arr 0 - t_arr) = dsSpeed v 0 * dsStart v t_arr 0 := by
  unfold dsStart
  have hne : v - dsSpeed v 0 ≠ 0 := (sub_pos.mpr (dsSpeed_lt hv 0)).ne'
  field_simp
  ring

private lemma dsInward_rad {v t_arr : ℝ} (hv : 0 < v) (m : ℕ) :
    dsSpeed v m * dsEnd v t_arr m - v * (dsStart v t_arr (m + 1) - dsEnd v t_arr m) =
      dsSpeed v (m + 1) * dsStart v t_arr (m + 1) := by
  have hden : v + dsSpeed v (m + 1) ≠ 0 :=
    (by linarith [dsSpeed_pos v (m + 1)] : 0 < v + dsSpeed v (m + 1)).ne'
  change dsSpeed v m * dsEnd v t_arr m -
      v * (dsEnd v t_arr m * (v + dsSpeed v m) / (v + dsSpeed v (m + 1)) - dsEnd v t_arr m) =
      dsSpeed v (m + 1) * (dsEnd v t_arr m * (v + dsSpeed v m) / (v + dsSpeed v (m + 1)))
  field_simp
  ring

private lemma dsStart_step_le {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) (m : ℕ) :
    dsStart v t_arr (m + 1) ≤ dsStart v t_arr m * Real.exp ((1 / 2) * (1 / 2 : ℝ) ^ m) := by
  set u := dsSpeed v m
  have hu : 0 < u := dsSpeed_pos v m
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  have hu_le : u ≤ v / (16 * (2 : ℝ) ^ m) := dsSpeed_le_div hv m
  have hu_le16 : u ≤ v / 16 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have h2 : v / (16 * (2 : ℝ) ^ m) ≤ v / 16 :=
      div_le_div_of_nonneg_left hv.le (by positivity) (by linarith)
    exact hu_le.trans h2
  have hrad_ge : (15 / 16 : ℝ) * v ≤ Real.sqrt (v ^ 2 - u ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]
    nlinarith
  have hrad_pos : 0 < Real.sqrt (v ^ 2 - u ^ 2) := by linarith
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hexp1 : 2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2) ≤
      (21 / 50 : ℝ) * (1 / 2 : ℝ) ^ m := by
    have h1 : 2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2) ≤
        2 * (315 / 100) * u / ((15 / 16) * v) := by
      rw [div_le_div_iff₀ hrad_pos (by positivity)]
      have hleft : 2 * Real.pi * u ≤ 2 * (315 / 100) * u := by nlinarith
      nlinarith
    have h2 : u / v ≤ 1 / (16 * (2 : ℝ) ^ m) := by
      rw [div_le_div_iff₀ hv (by positivity)]
      have := (le_div_iff₀ (show (0 : ℝ) < 16 * (2 : ℝ) ^ m by positivity)).mp hu_le
      linarith
    have h3 : 2 * (315 / 100 : ℝ) * u / ((15 / 16) * v) = (168 / 25) * (u / v) := by ring
    have h4 : (168 / 25 : ℝ) * (1 / (16 * (2 : ℝ) ^ m)) = (21 / 50) * (1 / 2 : ℝ) ^ m := by
      rw [one_div_pow]; ring
    nlinarith
  have hratio : (v + u) / (v + dsSpeed v (m + 1)) ≤ Real.exp ((1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    have hden : 0 < v + u / 2 := by linarith
    have h1 : (v + u) / (v + dsSpeed v (m + 1)) = 1 + (u / 2) / (v + u / 2) := by
      have hsucc : dsSpeed v (m + 1) = u / 2 := dsSpeed_succ v m
      rw [hsucc]; field_simp; ring
    have h2 : (u / 2) / (v + u / 2) ≤ u / (2 * v) := by
      rw [div_le_div_iff₀ hden (by positivity)]; nlinarith
    have h3 : u / (2 * v) ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      have h4 := (le_div_iff₀ (show (0 : ℝ) < 16 * (2 : ℝ) ^ m by positivity)).mp hu_le
      have h5 : (1 / 32 : ℝ) * (1 / (2 : ℝ) ^ m) * (2 * v) = v / (16 * (2 : ℝ) ^ m) := by
        field_simp; ring
      linarith
    rw [h1]
    exact le_trans (by linarith : 1 + (u / 2) / (v + u / 2) ≤ (1 / 32) * (1 / 2 : ℝ) ^ m + 1)
      (Real.add_one_le_exp _)
  have hTm_pos : 0 < dsStart v t_arr m := dsStart_pos hv ht m
  have hend_eq : dsEnd v t_arr m =
      dsStart v t_arr m * Real.exp (2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2)) := by
    unfold dsEnd; rw [spiralEndTime_eq]; ring
  have hend_le : dsEnd v t_arr m ≤ dsStart v t_arr m * Real.exp ((21 / 50) * (1 / 2 : ℝ) ^ m) := by
    rw [hend_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) hTm_pos.le
  have hstart_eq : dsStart v t_arr (m + 1) =
      dsEnd v t_arr m * ((v + u) / (v + dsSpeed v (m + 1))) := by
    unfold dsStart dsEnd; ring
  have hstep1 : dsStart v t_arr (m + 1) ≤
      (dsStart v t_arr m * Real.exp ((21 / 50) * (1 / 2 : ℝ) ^ m)) *
        Real.exp ((1 / 32) * (1 / 2 : ℝ) ^ m) := by
    rw [hstart_eq]
    exact mul_le_mul hend_le hratio (div_nonneg (by linarith) (by linarith [dsSpeed_pos v (m + 1)]))
      (mul_nonneg hTm_pos.le (Real.exp_pos _).le)
  have hcomb : Real.exp ((21 / 50 : ℝ) * (1 / 2 : ℝ) ^ m) *
      Real.exp ((1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m) ≤ Real.exp ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m])
  have hstep2 : dsStart v t_arr m * (Real.exp ((21 / 50 : ℝ) * (1 / 2 : ℝ) ^ m) *
      Real.exp ((1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m)) ≤
      dsStart v t_arr m * Real.exp ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) :=
    mul_le_mul_of_nonneg_left hcomb hTm_pos.le
  linarith

private lemma dsStart_le_exp {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    ∀ m : ℕ, dsStart v t_arr m ≤ dsStart v t_arr 0 * Real.exp (1 - (1 / 2 : ℝ) ^ m)
  | 0 => by simp
  | m + 1 => by
      have ih := dsStart_le_exp hv ht m
      have hstep := dsStart_step_le hv ht m
      have h1 : dsStart v t_arr (m + 1) ≤
          (dsStart v t_arr 0 * Real.exp (1 - (1 / 2 : ℝ) ^ m)) *
            Real.exp ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) :=
        hstep.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
      have h2 : Real.exp (1 - (1 / 2 : ℝ) ^ m) * Real.exp ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) =
          Real.exp (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        rw [← Real.exp_add, pow_succ']; ring_nf
      rw [mul_assoc, h2] at h1
      exact h1

/-- Every epoch start time `dsStart v t_arr m` is strictly less than `4 * t_arr`. -/
public lemma dsStart_lt_four_mul {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) (m : ℕ) :
    dsStart v t_arr m < 4 * t_arr := by
  have h1 := dsStart_le_exp hv ht m
  have h2 : Real.exp (1 - (1 / 2 : ℝ) ^ m) < Real.exp 1 :=
    Real.exp_lt_exp.mpr (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m])
  have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h4 := dsStart_zero_le hv ht
  have hT0 : 0 < dsStart v t_arr 0 := dsStart_pos hv ht 0
  nlinarith

private lemma dsStart_bddAbove {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    BddAbove (Set.range (dsStart v t_arr)) :=
  ⟨4 * t_arr, by rintro _ ⟨m, rfl⟩; exact (dsStart_lt_four_mul hv ht m).le⟩

/-- Accumulation time `T_∞ = ⨆ m, dsStart v t_arr m ≤ 4 * t_arr` of the infinite dyadic spiral
sequence. -/
private noncomputable def dsInf (v t_arr : ℝ) : ℝ :=
  ⨆ m : ℕ, dsStart v t_arr m

private lemma dsStart_lt_dsInf {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) (m : ℕ) :
    dsStart v t_arr m < dsInf v t_arr :=
  lt_of_lt_of_le (dsStart_strictMono hv ht (Nat.lt_succ_self m))
    (le_ciSup (dsStart_bddAbove hv ht) (m + 1))

private lemma dsInf_le_four_mul {v t_arr : ℝ} (hv : 0 < v) (ht : 0 < t_arr) :
    dsInf v t_arr ≤ 4 * t_arr :=
  ciSup_le fun m ↦ (dsStart_lt_four_mul hv ht m).le

/-! ### Infinite dyadic spiral search trajectory `dsSearchTraj` -/

/-- Radius-independent search trajectory for a robot starting at `p ≠ S` with speed `v`: walks to
`S`, moves radially out to cone `dsSpeed v 0 * t`, executes the infinite dyadic sequence of `2π`
logarithmic spirals converging to `S` at `T_∞ ≤ 4 * dist p S / v`, and stays at `S` thereafter. -/
public noncomputable def dsSearchTraj (p S : Plane) (O : PlaneIsometry) (v t : ℝ) : Plane := by
  classical
  exact
    let t_arr := dist p S / v
    if t ≤ t_arr then segTraj p S 0 t_arr t
    else if 0 < t_arr then
      if t ≤ dsStart v t_arr 0 then S + (v * (t - t_arr)) • O eastVec
      else if h : ∃ N : ℕ, t < dsStart v t_arr N then
        let m := Nat.find h - 1
        if t ≤ dsEnd v t_arr m then
          S + O (spiralTraj (dsSpeed v m) v 0 (dsStart v t_arr m) 0 t)
        else
          S + (dsSpeed v m * dsEnd v t_arr m - v * (t - dsEnd v t_arr m)) • O eastVec
      else S
    else S

private lemma dsSearchTraj_of_le_arr {p S : Plane} {O : PlaneIsometry} {v t : ℝ}
    (ht : t ≤ dist p S / v) :
    dsSearchTraj p S O v t = segTraj p S 0 (dist p S / v) t := by
  unfold dsSearchTraj; simp only [ht, ↓reduceIte]

/-- `dsSearchTraj` starts at `p` at `t = 0`. -/
public lemma dsSearchTraj_zero {p S : Plane} {O : PlaneIsometry} {v : ℝ} (hv : 0 < v) :
    dsSearchTraj p S O v 0 = p := by
  rw [dsSearchTraj_of_le_arr (div_nonneg dist_nonneg hv.le)]
  exact segTraj_of_le le_rfl

private lemma dsSearchTraj_of_ge_inf {p S : Plane} {O : PlaneIsometry} {v t : ℝ}
    (hv : 0 < v) (hp : p ≠ S) (ht : dsInf v (dist p S / v) ≤ t) :
    dsSearchTraj p S O v t = S := by
  have ht_pos : 0 < dist p S / v := div_pos (dist_pos.mpr hp) hv
  have h0_lt : dsStart v (dist p S / v) 0 < t :=
    lt_of_lt_of_le (dsStart_lt_dsInf hv ht_pos 0) ht
  have ha_lt : dist p S / v < t := lt_trans (dsStart_zero_gt hv ht_pos) h0_lt
  have hno : ¬ ∃ N : ℕ, t < dsStart v (dist p S / v) N := by
    rintro ⟨N, hN⟩
    have hle : dsStart v (dist p S / v) N ≤ dsInf v (dist p S / v) :=
      le_ciSup (dsStart_bddAbove hv ht_pos) N
    linarith
  unfold dsSearchTraj
  simp only [not_le.mpr ha_lt, ht_pos, not_le.mpr h0_lt, hno, ↓reduceIte, ↓reduceDIte]

/-- Exact formula for `dsSearchTraj` on the `m`-th epoch `[dsStart m, dsStart (m + 1)]`. -/
public lemma dsSearchTraj_on_epoch {p S : Plane} {O : PlaneIsometry} {v t : ℝ} {m : ℕ}
    (hv : 0 < v) (hp : p ≠ S)
    (ht : t ∈ Set.Icc (dsStart v (dist p S / v) m) (dsStart v (dist p S / v) (m + 1))) :
    dsSearchTraj p S O v t =
      if t ≤ dsEnd v (dist p S / v) m then
        S + O (spiralTraj (dsSpeed v m) v 0 (dsStart v (dist p S / v) m) 0 t)
      else
        S + (dsSpeed v m * dsEnd v (dist p S / v) m -
          v * (t - dsEnd v (dist p S / v) m)) • O eastVec := by
  classical
  set t_arr := dist p S / v with ht_arr
  have ht_pos : 0 < t_arr := div_pos (dist_pos.mpr hp) hv
  have h0_le : dsStart v t_arr 0 ≤ t :=
    ((dsStart_strictMono hv ht_pos).monotone (Nat.zero_le m)).trans ht.1
  have ha_lt : t_arr < t := lt_of_lt_of_le (dsStart_zero_gt hv ht_pos) h0_le
  unfold dsSearchTraj
  dsimp only
  simp only [← ht_arr, not_le.mpr ha_lt, ht_pos, ↓reduceIte]
  rcases eq_or_lt_of_le h0_le with h0_eq | h0_lt
  · have hm0 : m = 0 := by
      by_contra hne
      have hlt := dsStart_strictMono hv ht_pos (Nat.pos_of_ne_zero hne)
      linarith [ht.1]
    subst hm0
    have hle0 : t ≤ dsStart v t_arr 0 := h0_eq.symm.le
    have hle_end : t ≤ dsEnd v t_arr 0 :=
      hle0.trans (dsStart_lt_dsEnd hv ht_pos 0).le
    simp only [hle0, hle_end, ↓reduceIte]
    rw [← h0_eq, dsStart_zero_rad hv, spiralTraj_start (dsStart_pos hv ht_pos 0), sub_zero,
      map_smul]
  · simp only [show ¬ t ≤ dsStart v t_arr 0 from not_le.mpr h0_lt, ↓reduceIte]
    rcases eq_or_lt_of_le ht.2 with htop_eq | htop_lt
    · have hex : ∃ N : ℕ, t < dsStart v t_arr N :=
        ⟨m + 2, by rw [htop_eq]; exact dsStart_strictMono hv ht_pos (Nat.lt_succ_self _)⟩
      have hfind : Nat.find hex = m + 2 := by
        have hle : Nat.find hex ≤ m + 2 := Nat.find_min' hex
          (by rw [htop_eq]; exact dsStart_strictMono hv ht_pos (Nat.lt_succ_self _))
        have hge : m + 2 ≤ Nat.find hex := by
          by_contra hlt
          have h1 : Nat.find hex ≤ m + 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
          have h2 := (dsStart_strictMono hv ht_pos).monotone h1
          linarith [Nat.find_spec hex]
        exact le_antisymm hle hge
      have hle_end1 : t ≤ dsEnd v t_arr (m + 1) := by
        rw [htop_eq]; exact (dsStart_lt_dsEnd hv ht_pos (m + 1)).le
      have hnot_end : ¬ t ≤ dsEnd v t_arr m := by
        rw [htop_eq]; exact not_le.mpr (dsEnd_lt_dsStart_succ hv ht_pos m)
      have hsub : m + 2 - 1 = m + 1 := by omega
      simp only [hex, ↓reduceDIte, hfind, hsub, hle_end1, hnot_end, ↓reduceIte]
      rw [htop_eq, dsInward_rad hv m, spiralTraj_start (dsStart_pos hv ht_pos (m + 1)), sub_zero,
        map_smul]
    · have hex : ∃ N : ℕ, t < dsStart v t_arr N := ⟨m + 1, htop_lt⟩
      have hfind : Nat.find hex = m + 1 := by
        have hle : Nat.find hex ≤ m + 1 := Nat.find_min' hex htop_lt
        have hge : m + 1 ≤ Nat.find hex := by
          by_contra hlt
          have h1 : Nat.find hex ≤ m := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
          have h2 := (dsStart_strictMono hv ht_pos).monotone h1
          linarith [Nat.find_spec hex, ht.1]
        exact le_antisymm hle hge
      simp only [hex, ↓reduceDIte, hfind, Nat.add_sub_cancel]

private lemma dsSearchTraj_at_start {p S : Plane} {O : PlaneIsometry} {v : ℝ} {m : ℕ}
    (hv : 0 < v) (hp : p ≠ S) :
    dsSearchTraj p S O v (dsStart v (dist p S / v) m) =
      S + (dsSpeed v m * dsStart v (dist p S / v) m) • O eastVec := by
  have ht_pos : 0 < dist p S / v := div_pos (dist_pos.mpr hp) hv
  have hmem : dsStart v (dist p S / v) m ∈
      Set.Icc (dsStart v (dist p S / v) m) (dsStart v (dist p S / v) (m + 1)) :=
    ⟨le_rfl, (dsStart_strictMono hv ht_pos (Nat.lt_succ_self m)).le⟩
  rw [dsSearchTraj_on_epoch hv hp hmem,
    ite_eq_left_iff.mpr fun h ↦ absurd (dsStart_lt_dsEnd hv ht_pos m).le h,
    spiralTraj_start (dsStart_pos hv ht_pos m), sub_zero, map_smul]

private lemma dsSearchTraj_lip_upto {p S : Plane} {O : PlaneIsometry} {v : ℝ}
    (hv : 0 < v) (hp : p ≠ S) :
    ∀ N : ℕ, ∀ t ∈ Set.Icc 0 (dsStart v (dist p S / v) N),
      ∀ t' ∈ Set.Icc 0 (dsStart v (dist p S / v) N),
        dist (dsSearchTraj p S O v t) (dsSearchTraj p S O v t') ≤ v * |t - t'|
  | 0 => by
      set t_arr := dist p S / v with ht_arr
      have ht_pos : 0 < t_arr := div_pos (dist_pos.mpr hp) hv
      have hu_norm : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
      have hval_arr : segTraj p S 0 t_arr t_arr = S :=
        segTraj_right ht_pos.le fun h0 ↦ absurd h0.symm ht_pos.ne'
      refine dist_le_of_split (c := t_arr) ?_ ?_
      · intro t ht t' ht'
        rw [dsSearchTraj_of_le_arr ht.2, dsSearchTraj_of_le_arr ht'.2]
        exact segTraj_lip hv.le ht_pos.le (by
          have hv' : v ≠ 0 := hv.ne'; simp only [sub_zero]; rw [mul_div_cancel₀ _ hv']) t t'
      · intro t ht t' ht'
        have heq : ∀ s ∈ Set.Icc t_arr (dsStart v t_arr 0),
            dsSearchTraj p S O v s = S + (v * (s - t_arr)) • O eastVec := by
          intro s hs; unfold dsSearchTraj; dsimp only; simp only [← ht_arr]
          by_cases ha : s ≤ t_arr
          · simp only [ha, ↓reduceIte]
            rw [le_antisymm ha hs.1, hval_arr]; simp
          · simp only [ha, ht_pos, hs.2, ↓reduceIte]
        rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu_norm]
        have : v * (t - t_arr) - v * (t' - t_arr) = v * (t - t') := by ring
        rw [this, abs_mul, abs_of_pos hv]
  | N + 1 => by
      set t_arr := dist p S / v with ht_arr
      have ht_pos : 0 < t_arr := div_pos (dist_pos.mpr hp) hv
      have hu_norm : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
      refine dist_le_of_split (c := dsStart v t_arr N) (dsSearchTraj_lip_upto hv hp N) ?_
      refine dist_le_of_split (c := dsEnd v t_arr N) ?_ ?_
      · intro t ht t' ht'
        have ht_ep : t ∈ Set.Icc (dsStart v t_arr N) (dsStart v t_arr (N + 1)) :=
          ⟨ht.1, ht.2.trans (dsEnd_lt_dsStart_succ hv ht_pos N).le⟩
        have ht'_ep : t' ∈ Set.Icc (dsStart v t_arr N) (dsStart v t_arr (N + 1)) :=
          ⟨ht'.1, ht'.2.trans (dsEnd_lt_dsStart_succ hv ht_pos N).le⟩
        rw [dsSearchTraj_on_epoch hv hp ht_ep, dsSearchTraj_on_epoch hv hp ht'_ep]
        simp only [← ht_arr, ht.2, ht'.2, ↓reduceIte]
        have hd : dist (S + O (spiralTraj (dsSpeed v N) v 0 (dsStart v t_arr N) 0 t))
            (S + O (spiralTraj (dsSpeed v N) v 0 (dsStart v t_arr N) 0 t')) =
            dist (spiralTraj (dsSpeed v N) v 0 (dsStart v t_arr N) 0 t)
              (spiralTraj (dsSpeed v N) v 0 (dsStart v t_arr N) 0 t') := by
          simp [dist_eq_norm, ← map_sub]
        rw [hd]
        exact spiralTraj_lip (dsSpeed_pos v N) (dsSpeed_lt hv N)
          (dsStart_pos hv ht_pos N) (dsStart_pos hv ht_pos N) t ht t' ht'
      · intro t ht t' ht'
        have heq : ∀ s ∈ Set.Icc (dsEnd v t_arr N) (dsStart v t_arr (N + 1)),
            dsSearchTraj p S O v s =
              S + (dsSpeed v N * dsEnd v t_arr N - v * (s - dsEnd v t_arr N)) • O eastVec := by
          intro s hs
          have hs_ep : s ∈ Set.Icc (dsStart v t_arr N) (dsStart v t_arr (N + 1)) :=
            ⟨(dsStart_lt_dsEnd hv ht_pos N).le.trans hs.1, hs.2⟩
          rw [dsSearchTraj_on_epoch hv hp hs_ep]
          simp only [← ht_arr]
          by_cases hle : s ≤ dsEnd v t_arr N
          · simp only [hle, ↓reduceIte]; rw [le_antisymm hle hs.1]
            unfold dsEnd
            rw [spiralTraj_end (dsSpeed_pos v N) (dsSpeed_lt hv N) (dsStart_pos hv ht_pos N),
              sub_zero, sub_self, mul_zero, sub_zero, map_smul]
          · simp only [hle, ↓reduceIte]
        rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu_norm]
        have hdiff : (dsSpeed v N * dsEnd v t_arr N - v * (t - dsEnd v t_arr N)) -
            (dsSpeed v N * dsEnd v t_arr N - v * (t' - dsEnd v t_arr N)) =
            -(v * (t - t')) := by ring
        rw [hdiff, abs_neg, abs_mul, abs_of_pos hv]

/-- Global `v`-Lipschitz continuity of `dsSearchTraj p S O v` on `[0, ∞)`! -/
public lemma dsSearchTraj_lip {p S : Plane} {O : PlaneIsometry} {v : ℝ}
    (hv : 0 < v) (hp : p ≠ S) :
    ∀ t ≥ 0, ∀ t' ≥ 0,
      dist (dsSearchTraj p S O v t) (dsSearchTraj p S O v t') ≤ v * |t - t'| := by
  set t_arr := dist p S / v
  have ht_pos : 0 < t_arr := div_pos (dist_pos.mpr hp) hv
  have hhalf : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      dist (dsSearchTraj p S O v a) (dsSearchTraj p S O v b) ≤ v * (b - a) := by
    intro a b ha hab
    rcases lt_or_ge b (dsInf v t_arr) with hb_lt | hb_ge
    · obtain ⟨N, hN⟩ := (lt_ciSup_iff (dsStart_bddAbove hv ht_pos)).mp hb_lt
      have hlip := dsSearchTraj_lip_upto (O := O) hv hp N a ⟨ha, hab.trans hN.le⟩ b
        ⟨ha.trans hab, hN.le⟩
      rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hlip
    · rcases le_or_gt (dsInf v t_arr) a with ha_ge | ha_lt
      · rw [dsSearchTraj_of_ge_inf hv hp ha_ge, dsSearchTraj_of_ge_inf hv hp hb_ge, dist_self]
        exact mul_nonneg hv.le (sub_nonneg.mpr hab)
      · rw [dsSearchTraj_of_ge_inf hv hp hb_ge]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨N₀, hN₀⟩ := (lt_ciSup_iff (dsStart_bddAbove hv ht_pos)).mp ha_lt
        have hpos_coef : 0 < v * t_arr / 4 := by positivity
        obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos_coef)
          (by norm_num : (1 / 2 : ℝ) < 1)
        let N := max N₀ N₁
        have ha_le_TN : a ≤ dsStart v t_arr N :=
          hN₀.le.trans ((dsStart_strictMono hv ht_pos).monotone (le_max_left _ _))
        have hTN_lt_inf : dsStart v t_arr N < dsInf v t_arr := dsStart_lt_dsInf hv ht_pos N
        have hstep1 := dsSearchTraj_lip_upto (O := O) hv hp N a ⟨ha, ha_le_TN⟩ (dsStart v t_arr N)
          ⟨(dsStart_pos hv ht_pos N).le, le_rfl⟩
        rw [abs_of_nonpos (sub_nonpos.mpr ha_le_TN), neg_sub] at hstep1
        have hstep2 : dist (dsSearchTraj p S O v (dsStart v t_arr N)) S ≤ ε := by
          rw [dsSearchTraj_at_start hv hp, dist_eq_norm, add_sub_cancel_left, norm_smul,
            O.norm_map, norm_eastVec, mul_one, Real.norm_eq_abs,
            abs_of_pos (mul_pos (dsSpeed_pos v N) (dsStart_pos hv ht_pos N))]
          have h1 : dsSpeed v N * dsStart v t_arr N ≤
              (v / (16 * (2 : ℝ) ^ N)) * (4 * t_arr) :=
            mul_le_mul (dsSpeed_le_div hv N) (dsStart_lt_four_mul hv ht_pos N).le
              (dsStart_pos hv ht_pos N).le (by positivity)
          have h2 : (v / (16 * (2 : ℝ) ^ N)) * (4 * t_arr) =
              (v * t_arr / 4) * (1 / 2 : ℝ) ^ N := by rw [one_div_pow]; ring
          have h3 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N₁ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
          have h4 : (v * t_arr / 4) * (1 / 2 : ℝ) ^ N₁ < ε := by
            have := (lt_div_iff₀ hpos_coef).mp hN₁; linarith
          nlinarith
        have htri := dist_triangle (dsSearchTraj p S O v a)
          (dsSearchTraj p S O v (dsStart v t_arr N)) S
        nlinarith [mul_le_mul_of_nonneg_left (hTN_lt_inf.le.trans hb_ge) hv.le]
  intro t ht t' ht'
  rcases le_total t t' with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact hhalf t t' ht hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hhalf t' t ht' hle

/-- Rigid-motion equivariance of `dsSearchTraj`. -/
public lemma dsSearchTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (v t : ℝ) :
    dsSearchTraj (S' + Q (p - S)) S' (O.trans Q) v t =
      S' + Q (dsSearchTraj p S O v t - S) := by
  classical
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  unfold dsSearchTraj
  dsimp only
  generalize hd' : dist (S' + Q (p - S)) S' = d'
  have hdeq : d' = dist p S := hd'.symm.trans hd
  subst hdeq
  split_ifs with h1 h2 h3 h4 h5
  · have := segTraj_transform Q p S S S' 0 (dist p S / v) t
    simpa only [sub_self, map_zero, add_zero] using this
  · simp [map_smul]
  · simp
  · simp [map_smul]
  · simp
  · simp

/-- Local-frame trajectory matching `O.symm (dsSearchTraj p S O v t - S)`. -/
public noncomputable def dsSearchLocal (q : Plane) (v t : ℝ) : Plane := by
  classical
  exact
    let t_arr := ‖q‖ / v
    if t ≤ t_arr then segTraj q 0 0 t_arr t
    else if 0 < t_arr then
      if t ≤ dsStart v t_arr 0 then (v * (t - t_arr)) • eastVec
      else if h : ∃ N : ℕ, t < dsStart v t_arr N then
        let m := Nat.find h - 1
        if t ≤ dsEnd v t_arr m then
          spiralTraj (dsSpeed v m) v 0 (dsStart v t_arr m) 0 t
        else
          (dsSpeed v m * dsEnd v t_arr m - v * (t - dsEnd v t_arr m)) • eastVec
      else 0
    else 0

/-- Before or at arrival time `‖q‖ / v`, `dsSearchLocal` equals `segTraj q 0 0 (‖q‖ / v) t`. -/
public lemma dsSearchLocal_of_le {q : Plane} {v t : ℝ} (ht : t ≤ ‖q‖ / v) :
    dsSearchLocal q v t = segTraj q 0 0 (‖q‖ / v) t := by
  classical
  unfold dsSearchLocal
  simp only [ht, ↓reduceIte]

/-- Local-frame representation of `dsSearchTraj`. -/
public lemma dsSearchTraj_local (O : PlaneIsometry) (p S : Plane) (v t : ℝ) :
    O.symm (dsSearchTraj p S O v t - S) = dsSearchLocal (O.symm (p - S)) v t := by
  classical
  have hnorm : ‖O.symm (p - S)‖ = dist p S := by simp [dist_eq_norm, -map_sub]
  unfold dsSearchTraj dsSearchLocal
  dsimp only
  generalize hd : ‖O.symm (p - S)‖ = d
  have hdeq : d = dist p S := hd.symm.trans hnorm
  subst hdeq
  split_ifs with h1 h2 h3 h4 h5
  · exact symm_segTraj_to_source O p S (dist p S / v) t
  · simp
  · simp
  · simp
  · simp
  · simp

end Papers.arxiv_2210_04080
end
