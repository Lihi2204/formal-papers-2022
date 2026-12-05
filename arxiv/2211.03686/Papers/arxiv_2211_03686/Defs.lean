module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Line Search for an Oblivious Moving Target", arXiv:2211.03686,
   https://arxiv.org/abs/2211.03686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Monotone

/-!
# Core Definitions for Line Search for an Oblivious Moving Target

Formalizes the mathematical setting of Section 1.1 (`sec:notation`) of
Jared Coleman, Evangelos Kranakis, Danny Krizanc, and Oscar Morales-Ponce,
*Line Search for an Oblivious Moving Target* (`arXiv:2211.03686`):

- `Side`, `Movement`, and `Target`: an oblivious moving target starting at distance `d` on either
  side of the origin and moving away from or toward the origin at constant speed `v`.
- `RobotTrajectory`: a 1-Lipschitz trajectory `pos : ℝ → ℝ` on `[0, ∞)` starting at `pos 0 = 0`.
- `meetingTime`, `optimalTime`, `instanceRatio`, and the competitive ratios for the knowledge
  models (`FullKnowledge`, `NoDistance`, `NoSpeed`, `NoKnowledge`) in `ℝ≥0∞`.
- Reusable trajectory constructors `waitingTrajectory`, `oneTurnTrajectory`, and
  `alternatingTrajectory`, together with optimal offline time and meeting-time APIs.
-/

public section

namespace Papers.arxiv_2211_03686

open scoped ENNReal

/-! ### Sides, movements, and target trajectories -/

/-- Side of the real line on which the target starts relative to the origin. -/
inductive Side : Type where
  /-- Positive half-line (`+d`). -/
  | right
  /-- Negative half-line (`-d`). -/
  | left
  deriving DecidableEq, Repr

/-- Numerical sign associated with a `Side`: `+1` for `right`, `-1` for `left`. -/
@[expose] def Side.sign : Side → ℝ
  | .right => 1
  | .left => -1

/-- Reflection of a `Side` across the origin. -/
@[expose] def Side.flip : Side → Side
  | .right => .left
  | .left => .right

@[simp] theorem Side.sign_right : Side.right.sign = 1 := rfl
@[simp] theorem Side.sign_left : Side.left.sign = -1 := rfl
@[simp] theorem Side.flip_right : Side.right.flip = .left := rfl
@[simp] theorem Side.flip_left : Side.left.flip = .right := rfl

@[simp] theorem Side.sign_flip (s : Side) : s.flip.sign = -s.sign := by
  cases s <;> norm_num

@[simp] theorem Side.flip_flip (s : Side) : s.flip.flip = s := by
  cases s <;> rfl

@[simp] theorem Side.abs_sign (s : Side) : |s.sign| = 1 := by
  cases s <;> norm_num

@[simp] theorem Side.sign_mul_sign (s : Side) : s.sign * s.sign = 1 := by
  cases s <;> norm_num

/-- Direction of travel of the oblivious target relative to the origin. -/
inductive Movement : Type where
  /-- Target moves away from the origin at constant speed. -/
  | away
  /-- Target moves toward the origin (and continues past it) at constant speed. -/
  | toward
  deriving DecidableEq, Repr

/-- Parameters of an oblivious moving target on the infinite real line. -/
@[ext] structure Target : Type where
  /-- Initial side of the origin on which the target is placed. -/
  side : Side
  /-- Initial distance `d` from the origin. -/
  dist : ℝ
  /-- Constant speed `v` of the target. -/
  speed : ℝ
  /-- Whether the target moves away from or toward the origin. -/
  movement : Movement

/-- Position of an oblivious target `T` at time `t`. -/
def Target.pos (T : Target) (t : ℝ) : ℝ :=
  match T.movement with
  | .away => T.side.sign * (T.dist + T.speed * t)
  | .toward => T.side.sign * (T.dist - T.speed * t)

/-- Target starting at `s.sign * d` and moving away from the origin at speed `v`. -/
@[expose, simps] def awayTarget (s : Side) (d v : ℝ) : Target where
  side := s
  dist := d
  speed := v
  movement := .away

/-- Target starting at `s.sign * d` and moving toward the origin at speed `v`. -/
@[expose, simps] def towardTarget (s : Side) (d v : ℝ) : Target where
  side := s
  dist := d
  speed := v
  movement := .toward

@[simp] theorem awayTarget_pos (s : Side) (d v t : ℝ) :
    (awayTarget s d v).pos t = s.sign * (d + v * t) := by
  rfl

@[simp] theorem towardTarget_pos (s : Side) (d v t : ℝ) :
    (towardTarget s d v).pos t = s.sign * (d - v * t) := by
  rfl

/-- Reflect a target across the origin. -/
@[expose, simps] def Target.flip (T : Target) : Target where
  side := T.side.flip
  dist := T.dist
  speed := T.speed
  movement := T.movement

@[simp] theorem Target.flip_pos (T : Target) (t : ℝ) :
    T.flip.pos t = -T.pos t := by
  cases T with | mk s d v m =>
    cases m <;> simp [Target.pos, Target.flip]

@[simp] theorem awayTarget_flip (s : Side) (d v : ℝ) :
    (awayTarget s d v).flip = awayTarget s.flip d v := by
  ext <;> simp [awayTarget, Target.flip]

@[simp] theorem towardTarget_flip (s : Side) (d v : ℝ) :
    (towardTarget s d v).flip = towardTarget s.flip d v := by
  ext <;> simp [towardTarget, Target.flip]

/-- Target position is continuous in time. -/
@[fun_prop] theorem Target.continuous_pos (T : Target) : Continuous T.pos := by
  cases T with | mk s d v m =>
    cases m
    · change Continuous (fun t ↦ s.sign * (d + v * t))
      fun_prop
    · change Continuous (fun t ↦ s.sign * (d - v * t))
      fun_prop

/-! ### Robot trajectories -/

/-- A valid robot trajectory on the real line starting at the origin with maximum speed `1`. -/
@[ext] structure RobotTrajectory : Type where
  /-- Robot location `pos t` at time `t ≥ 0`. -/
  pos : ℝ → ℝ
  /-- The robot starts at the origin at time `t = 0`. -/
  pos_zero : pos 0 = 0
  /-- The robot has maximum speed `1`, i.e., `|pos t - pos t'| ≤ |t - t'|` for `t, t' ≥ 0`. -/
  lipschitz : LipschitzOnWith 1 pos (Set.Ici 0)

namespace RobotTrajectory

/-- Continuity of a robot trajectory on `[0, ∞)`. -/
@[fun_prop] theorem continuousOn (X : RobotTrajectory) : ContinuousOn X.pos (Set.Ici 0) :=
  X.lipschitz.continuousOn

/-- Speed-1 Lipschitz inequality `|X.pos t₁ - X.pos t₂| ≤ |t₁ - t₂|` for `t₁, t₂ ≥ 0`. -/
theorem abs_sub_le (X : RobotTrajectory) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |X.pos t₁ - X.pos t₂| ≤ |t₁ - t₂| := by
  have h := lipschitzOnWith_iff_dist_le_mul.mp X.lipschitz t₁ ht₁ t₂ ht₂
  simpa [Real.dist_eq] using h

/-- Signed upper bound `X.pos t₁ - X.pos t₂ ≤ t₂ - t₁` for `0 ≤ t₁ ≤ t₂`. -/
theorem sub_le_of_le (X : RobotTrajectory) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    X.pos t₁ - X.pos t₂ ≤ t₂ - t₁ := by
  have h := X.abs_sub_le ht₁ (le_trans ht₁ hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
  linarith [le_abs_self (X.pos t₁ - X.pos t₂)]

/-- Signed lower bound `X.pos t₂ - X.pos t₁ ≤ t₂ - t₁` for `0 ≤ t₁ ≤ t₂`. -/
theorem sub_le_of_le' (X : RobotTrajectory) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    X.pos t₂ - X.pos t₁ ≤ t₂ - t₁ := by
  have h := X.abs_sub_le (le_trans ht₁ hle) ht₁
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
  linarith [le_abs_self (X.pos t₂ - X.pos t₁)]

/-- Position bound `|X.pos t| ≤ t` for all `t ≥ 0`. -/
theorem abs_pos_le (X : RobotTrajectory) {t : ℝ} (ht : 0 ≤ t) : |X.pos t| ≤ t := by
  have h := X.abs_sub_le ht le_rfl
  rw [X.pos_zero, sub_zero, sub_zero, abs_of_nonneg ht] at h
  exact h

/-- Reflect a robot trajectory across the origin (`t ↦ -X.pos t`). -/
def neg (X : RobotTrajectory) : RobotTrajectory where
  pos := fun t ↦ -X.pos t
  pos_zero := by simp [X.pos_zero]
  lipschitz := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    have h := X.abs_sub_le ht₁ ht₂
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hneg : |-X.pos t₁ - -X.pos t₂| = |X.pos t₁ - X.pos t₂| := by
      rw [neg_sub_neg, abs_sub_comm]
    rwa [hneg]

@[simp] theorem neg_pos (X : RobotTrajectory) (t : ℝ) : X.neg.pos t = -X.pos t := by
  rfl

/-- Construct a `RobotTrajectory` from a globally 1-Lipschitz function vanishing at `0`. -/
def ofAbsSubLe (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hlip : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → |f t₁ - f t₂| ≤ |t₁ - t₂|) : RobotTrajectory where
  pos := f
  pos_zero := h0
  lipschitz := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    simpa [Real.dist_eq] using hlip t₁ t₂ ht₁ ht₂

@[simp] theorem ofAbsSubLe_pos (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hlip : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → |f t₁ - f t₂| ≤ |t₁ - t₂|) (t : ℝ) :
    (ofAbsSubLe f h0 hlip).pos t = f t := by
  rfl

end RobotTrajectory

/-- The waiting algorithm: the robot stays at the origin for all time (`X(t) = 0`). -/
def waitingTrajectory : RobotTrajectory :=
  RobotTrajectory.ofAbsSubLe (fun _ ↦ 0) rfl (fun _ _ _ _ ↦ by simp)

@[simp] theorem waitingTrajectory_pos (t : ℝ) : waitingTrajectory.pos t = 0 := by
  rfl

/-- A trajectory is contracting (Section 3.2) if it never travels further than some finite
distance from the origin in at least one direction. -/
def IsContracting (X : RobotTrajectory) : Prop :=
  (∃ B : ℝ, ∀ t ≥ 0, X.pos t ≤ B) ∨ (∃ B : ℝ, ∀ t ≥ 0, -B ≤ X.pos t)

/-- Characterization of `IsContracting`. -/
theorem isContracting_iff (X : RobotTrajectory) :
    IsContracting X ↔ (∃ B : ℝ, ∀ t ≥ 0, X.pos t ≤ B) ∨ (∃ B : ℝ, ∀ t ≥ 0, -B ≤ X.pos t) := by
  rfl

theorem waitingTrajectory_isContracting : IsContracting waitingTrajectory :=
  Or.inl ⟨0, fun _ _ ↦ le_rfl⟩

/-! ### Meeting time, optimal offline time, and competitive ratios -/

/-- First meeting time of robot trajectory `X` and target `T` in `ℝ≥0∞` (`⊤` if they never meet). -/
noncomputable def meetingTime (X : RobotTrajectory) (T : Target) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ X.pos t = T.pos t}

/-- Optimal offline search time for a target `T` (infimum over all valid robot trajectories). -/
noncomputable def optimalTime (T : Target) : ℝ≥0∞ :=
  ⨅ X : RobotTrajectory, meetingTime X T

/-- Competitive ratio achieved by trajectory `X` on a single target instance `T`. -/
noncomputable def instanceRatio (X : RobotTrajectory) (T : Target) : ℝ≥0∞ :=
  meetingTime X T / optimalTime T

/-- Competitive ratio in the `FullKnowledge/Away` model (known `d`, `v`; unknown side `s`). -/
noncomputable def crFullKnowledgeAway (X : RobotTrajectory) (d v : ℝ) : ℝ≥0∞ :=
  ⨆ s : Side, instanceRatio X (awayTarget s d v)

/-- Competitive ratio in the `FullKnowledge/Toward` model (known `d`, `v`; unknown side `s`). -/
noncomputable def crFullKnowledgeToward (X : RobotTrajectory) (d v : ℝ) : ℝ≥0∞ :=
  ⨆ s : Side, instanceRatio X (towardTarget s d v)

/-- Competitive ratio in the `NoDistance/Away` model (known `v`; unknown side `s` and `d ≥ 1`). -/
noncomputable def crNoDistanceAway (X : RobotTrajectory) (v : ℝ) : ℝ≥0∞ :=
  ⨆ (s : Side) (d : ℝ) (_ : 1 ≤ d), instanceRatio X (awayTarget s d v)

/-- Competitive ratio in the `NoDistance/Toward` model (known `v`; unknown side `s` and `d ≥ 1`). -/
noncomputable def crNoDistanceToward (X : RobotTrajectory) (v : ℝ) : ℝ≥0∞ :=
  ⨆ (s : Side) (d : ℝ) (_ : 1 ≤ d), instanceRatio X (towardTarget s d v)

/-- Competitive ratio in the `NoSpeed/Toward` model (known `d`; unknown side `s` and `v > 0`). -/
noncomputable def crNoSpeedToward (X : RobotTrajectory) (d : ℝ) : ℝ≥0∞ :=
  ⨆ (s : Side) (v : ℝ) (_ : 0 < v), instanceRatio X (towardTarget s d v)

/-! ### Core meeting-time and ratio API -/

/-- If `X.pos t = T.pos t` at some `t ≥ 0`, then `meetingTime X T ≤ ENNReal.ofReal t`. -/
theorem meetingTime_le_of_eq {X : RobotTrajectory} {T : Target} {t : ℝ}
    (ht : 0 ≤ t) (heq : X.pos t = T.pos t) :
    meetingTime X T ≤ ENNReal.ofReal t :=
  sInf_le ⟨t, ht, rfl, heq⟩

/-- If every meeting time satisfies `b ≤ t`, then `ENNReal.ofReal b ≤ meetingTime X T`. -/
theorem le_meetingTime_of_forall_eq {X : RobotTrajectory} {T : Target} {b : ℝ}
    (hb : ∀ t ≥ 0, X.pos t = T.pos t → b ≤ t) :
    ENNReal.ofReal b ≤ meetingTime X T := by
  refine le_sInf ?_
  rintro r ⟨t, ht, rfl, heq⟩
  exact ENNReal.ofReal_le_ofReal (hb t ht heq)

/-- If `meetingTime X T < ⊤`, the infimum meeting time is attained by continuity. -/
theorem exists_meeting_eq_of_lt_top {X : RobotTrajectory} {T : Target}
    (hfin : meetingTime X T < ⊤) :
    ∃ t : ℝ, 0 ≤ t ∧ meetingTime X T = ENNReal.ofReal t ∧ X.pos t = T.pos t := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ X.pos t = T.pos t}
  have hS_ne : S.Nonempty := by
    by_contra hne
    have hempty : {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ X.pos t = T.pos t} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht _ heq
      exact hne ⟨t, ht, heq⟩
    rw [meetingTime, hempty, sInf_empty] at hfin
    exact lt_irrefl _ hfin
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (fun t ↦ X.pos t - T.pos t) (Set.Ici 0) :=
      X.continuousOn.sub T.continuous_pos.continuousOn
    have heq : S = Set.Ici 0 ∩ (fun t ↦ X.pos t - T.pos t) ⁻¹' {0} := by
      ext t
      simp [S, sub_eq_zero]
    rw [heq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  have hmem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  refine ⟨sInf S, hmem.1, ?_, hmem.2⟩
  apply le_antisymm
  · exact meetingTime_le_of_eq hmem.1 hmem.2
  · exact le_meetingTime_of_forall_eq (fun t ht heq ↦ csInf_le hS_bdd ⟨ht, heq⟩)

/-- Reflecting both the robot trajectory and the target preserves `meetingTime`. -/
@[simp] theorem meetingTime_neg_flip (X : RobotTrajectory) (T : Target) :
    meetingTime X.neg T.flip = meetingTime X T := by
  unfold meetingTime
  congr 1
  ext r
  simp [neg_inj]

/-- Two trajectories that agree on `[0, ∞)` have the same `meetingTime` for every target. -/
theorem meetingTime_congr_on_nonneg {X Y : RobotTrajectory} (T : Target)
    (h : ∀ t ≥ 0, X.pos t = Y.pos t) :
    meetingTime X T = meetingTime Y T := by
  unfold meetingTime
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨t, ht, rfl, heq⟩
  · exact ⟨t, ht, rfl, by rwa [← h t ht]⟩
  · exact ⟨t, ht, rfl, by rwa [h t ht]⟩

/-- Two trajectories that agree on `[0, ∞)` have the same `instanceRatio` for every target. -/
theorem instanceRatio_congr_on_nonneg {X Y : RobotTrajectory} (T : Target)
    (h : ∀ t ≥ 0, X.pos t = Y.pos t) :
    instanceRatio X T = instanceRatio Y T := by
  unfold instanceRatio
  rw [meetingTime_congr_on_nonneg T h]

/-- Optimal offline search time for an `Away` target with `0 < d` and `0 ≤ v < 1`. -/
theorem optimalTime_awayTarget (s : Side) {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    optimalTime (awayTarget s d v) = ENNReal.ofReal (d / (1 - v)) := by
  have h1v : 0 < 1 - v := by linarith
  apply le_antisymm
  · let X : RobotTrajectory :=
      RobotTrajectory.ofAbsSubLe (fun t ↦ s.sign * t) (by simp) (fun t₁ t₂ _ _ ↦ by
        rw [← mul_sub, abs_mul, s.abs_sign, one_mul])
    refine iInf_le_of_le X ?_
    refine meetingTime_le_of_eq (div_nonneg hd.le h1v.le) ?_
    simp only [X, RobotTrajectory.ofAbsSubLe_pos, awayTarget_pos]
    congr 1
    field_simp
    ring
  · refine le_iInf fun X ↦ le_meetingTime_of_forall_eq fun t ht heq ↦ ?_
    have habs : |X.pos t| ≤ t := X.abs_pos_le ht
    rw [heq, awayTarget_pos, abs_mul, s.abs_sign, one_mul] at habs
    have hpos : 0 ≤ d + v * t := by positivity
    rw [abs_of_nonneg hpos] at habs
    rw [div_le_iff₀ h1v]
    linarith

/-- Optimal offline search time for a `Toward` target with `0 < d` and `0 ≤ v`. -/
theorem optimalTime_towardTarget (s : Side) {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) :
    optimalTime (towardTarget s d v) = ENNReal.ofReal (d / (1 + v)) := by
  have h1v : 0 < 1 + v := by linarith
  apply le_antisymm
  · let X : RobotTrajectory :=
      RobotTrajectory.ofAbsSubLe (fun t ↦ s.sign * t) (by simp) (fun t₁ t₂ _ _ ↦ by
        rw [← mul_sub, abs_mul, s.abs_sign, one_mul])
    refine iInf_le_of_le X ?_
    refine meetingTime_le_of_eq (div_nonneg hd.le h1v.le) ?_
    simp only [X, RobotTrajectory.ofAbsSubLe_pos, towardTarget_pos]
    congr 1
    field_simp
    ring
  · refine le_iInf fun X ↦ le_meetingTime_of_forall_eq fun t ht heq ↦ ?_
    have habs : |X.pos t| ≤ t := X.abs_pos_le ht
    rw [heq, towardTarget_pos, abs_mul, s.abs_sign, one_mul] at habs
    have hle : d - v * t ≤ t := le_trans (le_abs_self _) habs
    rw [div_le_iff₀ h1v]
    linarith

/-- Upper bound on `instanceRatio` from an explicit meeting time `t ≥ 0`. -/
theorem instanceRatio_le_of_eq {X : RobotTrajectory} {T : Target} {t opt c : ℝ}
    (ht : 0 ≤ t) (heq : X.pos t = T.pos t)
    (hopt : optimalTime T = ENNReal.ofReal opt) (hopt_pos : 0 < opt) (hr : t / opt ≤ c) :
    instanceRatio X T ≤ ENNReal.ofReal c := by
  rw [instanceRatio, hopt]
  calc
    meetingTime X T / ENNReal.ofReal opt ≤ ENNReal.ofReal t / ENNReal.ofReal opt :=
      ENNReal.div_le_div_right (meetingTime_le_of_eq ht heq) _
    _ = ENNReal.ofReal (t / opt) := (ENNReal.ofReal_div_of_pos hopt_pos).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hr

/-- Lower bound on `instanceRatio` when every meeting time satisfies `c * opt ≤ t`. -/
theorem le_instanceRatio_of_forall_eq {X : RobotTrajectory} {T : Target} {opt c : ℝ}
    (hopt : optimalTime T = ENNReal.ofReal opt) (hopt_pos : 0 < opt)
    (hlb : ∀ t ≥ 0, X.pos t = T.pos t → c * opt ≤ t) :
    ENNReal.ofReal c ≤ instanceRatio X T := by
  rw [instanceRatio, hopt]
  calc
    ENNReal.ofReal c = ENNReal.ofReal (c * opt / opt) := by
      rw [mul_div_cancel_right₀ c hopt_pos.ne']
    _ = ENNReal.ofReal (c * opt) / ENNReal.ofReal opt := ENNReal.ofReal_div_of_pos hopt_pos
    _ ≤ meetingTime X T / ENNReal.ofReal opt :=
      ENNReal.div_le_div_right (le_meetingTime_of_forall_eq hlb) _

/-- Strict lower bound on `instanceRatio` when every meeting time satisfies `c * opt < t`
(for `0 ≤ c`), or `X` never meets `T`. -/
theorem lt_instanceRatio_of_forall_eq {X : RobotTrajectory} {T : Target} {opt c : ℝ}
    (hc : 0 ≤ c) (hopt : optimalTime T = ENNReal.ofReal opt) (hopt_pos : 0 < opt)
    (hlb : ∀ t ≥ 0, X.pos t = T.pos t → c * opt < t) :
    ENNReal.ofReal c < instanceRatio X T := by
  rw [instanceRatio, hopt]
  by_cases hfin : meetingTime X T < ⊤
  · obtain ⟨t, ht, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
    rw [hmt, ← ENNReal.ofReal_div_of_pos hopt_pos]
    have hlt : c < t / opt := (lt_div_iff₀ hopt_pos).mpr (hlb t ht heq)
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc hlt)).mpr hlt
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_lt_top

/-- Any valid robot trajectory has competitive ratio at least `1` on every target with positive
finite optimal offline time. -/
theorem one_le_instanceRatio (X : RobotTrajectory) {T : Target} {opt : ℝ}
    (hopt : optimalTime T = ENNReal.ofReal opt) (hopt_pos : 0 < opt) :
    1 ≤ instanceRatio X T := by
  have hle : optimalTime T ≤ meetingTime X T := iInf_le _ X
  rw [instanceRatio, hopt]
  rw [hopt] at hle
  have hpos : ENNReal.ofReal opt ≠ 0 := (ENNReal.ofReal_pos.mpr hopt_pos).ne'
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal opt / ENNReal.ofReal opt :=
      (ENNReal.div_self hpos ENNReal.ofReal_ne_top).symm
    _ ≤ meetingTime X T / ENNReal.ofReal opt := ENNReal.div_le_div_right hle _

/-- Convenient `Away` upper-bound specialization of `instanceRatio_le_of_eq`. -/
theorem instanceRatio_away_le_of_eq {X : RobotTrajectory} {s : Side} {d v t c : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (ht : 0 ≤ t) (heq : X.pos t = s.sign * (d + v * t))
    (hr : t * (1 - v) / d ≤ c) :
    instanceRatio X (awayTarget s d v) ≤ ENNReal.ofReal c := by
  have h1v : 0 < 1 - v := by linarith
  refine instanceRatio_le_of_eq ht heq (optimalTime_awayTarget s hd hv0 hv1)
    (div_pos hd h1v) ?_
  rwa [div_div_eq_mul_div]

/-- Convenient `Toward` upper-bound specialization of `instanceRatio_le_of_eq`. -/
theorem instanceRatio_toward_le_of_eq {X : RobotTrajectory} {s : Side} {d v t c : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v)
    (ht : 0 ≤ t) (heq : X.pos t = s.sign * (d - v * t))
    (hr : t * (1 + v) / d ≤ c) :
    instanceRatio X (towardTarget s d v) ≤ ENNReal.ofReal c := by
  have h1v : 0 < 1 + v := by linarith
  refine instanceRatio_le_of_eq ht heq (optimalTime_towardTarget s hd hv0)
    (div_pos hd h1v) ?_
  rwa [div_div_eq_mul_div]

/-- Compute `instanceRatio` from a finite `meetingTime` and positive finite `optimalTime`. -/
theorem instanceRatio_eq_of_meetingTime_eq {X : RobotTrajectory} {T : Target} {t opt : ℝ}
    (hmt : meetingTime X T = ENNReal.ofReal t) (hopt : optimalTime T = ENNReal.ofReal opt)
    (hopt_pos : 0 < opt) :
    instanceRatio X T = ENNReal.ofReal (t / opt) := by
  rw [instanceRatio, hmt, hopt, ENNReal.ofReal_div_of_pos hopt_pos]

/-- If `meetingTime X T = ⊤` and `optimalTime T` is finite, then `instanceRatio X T = ⊤`. -/
theorem instanceRatio_eq_top_of_meetingTime_eq_top {X : RobotTrajectory} {T : Target} {opt : ℝ}
    (hmt : meetingTime X T = ⊤) (hopt : optimalTime T = ENNReal.ofReal opt) :
    instanceRatio X T = ⊤ := by
  rw [instanceRatio, hmt, hopt, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

/-- If `instanceRatio X T ≤ ENNReal.ofReal C` and `optimalTime T` is finite, then `X` meets `T`
in finite time (`meetingTime X T < ⊤`). -/
theorem meetingTime_lt_top_of_instanceRatio_le {X : RobotTrajectory} {T : Target} {opt C : ℝ}
    (hrat : instanceRatio X T ≤ ENNReal.ofReal C)
    (hopt : optimalTime T = ENNReal.ofReal opt) :
    meetingTime X T < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [instanceRatio_eq_top_of_meetingTime_eq_top htop hopt] at hrat
  exact not_lt_of_ge hrat ENNReal.ofReal_lt_top

/-- Reflecting both the robot trajectory and target preserves `optimalTime`. -/
@[simp] theorem optimalTime_flip (T : Target) : optimalTime T.flip = optimalTime T := by
  unfold optimalTime
  apply le_antisymm
  · refine le_iInf fun X ↦ iInf_le_of_le X.neg ?_
    rw [meetingTime_neg_flip]
  · refine le_iInf fun X ↦ iInf_le_of_le X.neg ?_
    have hff : T.flip.flip = T := by
      cases T with | mk s d v m => simp [Target.flip]
    conv_lhs => rw [← hff]
    rw [meetingTime_neg_flip]

/-- Reflecting both the robot trajectory and target preserves `instanceRatio`. -/
@[simp] theorem instanceRatio_neg_flip (X : RobotTrajectory) (T : Target) :
    instanceRatio X.neg T.flip = instanceRatio X T := by
  simp [instanceRatio]

/-- Characterization of upper bounds on `crFullKnowledgeAway`. -/
theorem crFullKnowledgeAway_le_iff {X : RobotTrajectory} {d v : ℝ} {c : ℝ≥0∞} :
    crFullKnowledgeAway X d v ≤ c ↔ ∀ s : Side, instanceRatio X (awayTarget s d v) ≤ c :=
  iSup_le_iff

/-- Each side's instance ratio is bounded above by `crFullKnowledgeAway`. -/
theorem le_crFullKnowledgeAway (X : RobotTrajectory) (s : Side) (d v : ℝ) :
    instanceRatio X (awayTarget s d v) ≤ crFullKnowledgeAway X d v :=
  le_iSup (fun s' ↦ instanceRatio X (awayTarget s' d v)) s

/-- Characterization of upper bounds on `crFullKnowledgeToward`. -/
theorem crFullKnowledgeToward_le_iff {X : RobotTrajectory} {d v : ℝ} {c : ℝ≥0∞} :
    crFullKnowledgeToward X d v ≤ c ↔ ∀ s : Side, instanceRatio X (towardTarget s d v) ≤ c :=
  iSup_le_iff

/-- Each side's instance ratio is bounded above by `crFullKnowledgeToward`. -/
theorem le_crFullKnowledgeToward (X : RobotTrajectory) (s : Side) (d v : ℝ) :
    instanceRatio X (towardTarget s d v) ≤ crFullKnowledgeToward X d v :=
  le_iSup (fun s' ↦ instanceRatio X (towardTarget s' d v)) s

/-- Characterization of upper bounds on `crNoDistanceAway`. -/
theorem crNoDistanceAway_le_iff {X : RobotTrajectory} {v : ℝ} {c : ℝ≥0∞} :
    crNoDistanceAway X v ≤ c ↔
      ∀ (s : Side) (d : ℝ), 1 ≤ d → instanceRatio X (awayTarget s d v) ≤ c := by
  simp only [crNoDistanceAway, iSup_le_iff]

/-- Each instance with `d ≥ 1` is bounded above by `crNoDistanceAway`. -/
theorem le_crNoDistanceAway (X : RobotTrajectory) (s : Side) {d : ℝ} (hd : 1 ≤ d) (v : ℝ) :
    instanceRatio X (awayTarget s d v) ≤ crNoDistanceAway X v :=
  le_iSup_of_le s (le_iSup_of_le d (le_iSup_of_le hd le_rfl))

/-- Characterization of upper bounds on `crNoDistanceToward`. -/
theorem crNoDistanceToward_le_iff {X : RobotTrajectory} {v : ℝ} {c : ℝ≥0∞} :
    crNoDistanceToward X v ≤ c ↔
      ∀ (s : Side) (d : ℝ), 1 ≤ d → instanceRatio X (towardTarget s d v) ≤ c := by
  simp only [crNoDistanceToward, iSup_le_iff]

/-- Each instance with `d ≥ 1` is bounded above by `crNoDistanceToward`. -/
theorem le_crNoDistanceToward (X : RobotTrajectory) (s : Side) {d : ℝ} (hd : 1 ≤ d) (v : ℝ) :
    instanceRatio X (towardTarget s d v) ≤ crNoDistanceToward X v :=
  le_iSup_of_le s (le_iSup_of_le d (le_iSup_of_le hd le_rfl))

/-- Characterization of upper bounds on `crNoSpeedToward`. -/
theorem crNoSpeedToward_le_iff {X : RobotTrajectory} {d : ℝ} {c : ℝ≥0∞} :
    crNoSpeedToward X d ≤ c ↔
      ∀ (s : Side) (v : ℝ), 0 < v → instanceRatio X (towardTarget s d v) ≤ c := by
  simp only [crNoSpeedToward, iSup_le_iff]

/-- Each instance with `v > 0` is bounded above by `crNoSpeedToward`. -/
theorem le_crNoSpeedToward (X : RobotTrajectory) (s : Side) (d : ℝ) {v : ℝ} (hv : 0 < v) :
    instanceRatio X (towardTarget s d v) ≤ crNoSpeedToward X d :=
  le_iSup_of_le s (le_iSup_of_le v (le_iSup_of_le hv le_rfl))

/-- Reflecting a trajectory preserves `crNoDistanceAway`. -/
@[simp] theorem crNoDistanceAway_neg (X : RobotTrajectory) (v : ℝ) :
    crNoDistanceAway X.neg v = crNoDistanceAway X v := by
  apply le_antisymm
  · rw [crNoDistanceAway_le_iff]
    intro s d hd
    have hflip : awayTarget s d v = (awayTarget s.flip d v).flip := by
      ext <;> simp [awayTarget, Target.flip]
    rw [hflip, instanceRatio_neg_flip]
    exact le_crNoDistanceAway X s.flip hd v
  · rw [crNoDistanceAway_le_iff]
    intro s d hd
    have hflip : (awayTarget s d v).flip = awayTarget s.flip d v := by
      ext <;> simp [awayTarget, Target.flip]
    rw [← instanceRatio_neg_flip X (awayTarget s d v), hflip]
    exact le_crNoDistanceAway X.neg s.flip hd v

/-- Reflecting a trajectory preserves `crNoDistanceToward`. -/
@[simp] theorem crNoDistanceToward_neg (X : RobotTrajectory) (v : ℝ) :
    crNoDistanceToward X.neg v = crNoDistanceToward X v := by
  apply le_antisymm
  · rw [crNoDistanceToward_le_iff]
    intro s d hd
    have hflip : towardTarget s d v = (towardTarget s.flip d v).flip := by
      ext <;> simp [towardTarget, Target.flip]
    rw [hflip, instanceRatio_neg_flip]
    exact le_crNoDistanceToward X s.flip hd v
  · rw [crNoDistanceToward_le_iff]
    intro s d hd
    have hflip : (towardTarget s d v).flip = towardTarget s.flip d v := by
      ext <;> simp [towardTarget, Target.flip]
    rw [← instanceRatio_neg_flip X (towardTarget s d v), hflip]
    exact le_crNoDistanceToward X.neg s.flip hd v

/-- `FullKnowledge/Away` competitive ratio at `d ≥ 1` is bounded by `NoDistance/Away`. -/
theorem crFullKnowledgeAway_le_crNoDistanceAway (X : RobotTrajectory) {d : ℝ}
    (hd : 1 ≤ d) (v : ℝ) :
    crFullKnowledgeAway X d v ≤ crNoDistanceAway X v :=
  crFullKnowledgeAway_le_iff.mpr fun s ↦ le_crNoDistanceAway X s hd v

/-- `FullKnowledge/Toward` competitive ratio at `d ≥ 1` is bounded by `NoDistance/Toward`. -/
theorem crFullKnowledgeToward_le_crNoDistanceToward (X : RobotTrajectory) {d : ℝ}
    (hd : 1 ≤ d) (v : ℝ) :
    crFullKnowledgeToward X d v ≤ crNoDistanceToward X v :=
  crFullKnowledgeToward_le_iff.mpr fun s ↦ le_crNoDistanceToward X s hd v

/-- `FullKnowledge/Toward` competitive ratio at `v > 0` is bounded by `NoSpeed/Toward`. -/
theorem crFullKnowledgeToward_le_crNoSpeedToward (X : RobotTrajectory) (d : ℝ) {v : ℝ}
    (hv : 0 < v) :
    crFullKnowledgeToward X d v ≤ crNoSpeedToward X d :=
  crFullKnowledgeToward_le_iff.mpr fun s ↦ le_crNoSpeedToward X s d hv

/-! ### Reusable trajectory builders: one-turn and alternating excursions -/

/-- Trajectory moving right for time `L ≥ 0` and then left forever: `t ↦ L - |t - L|`. -/
def oneTurnTrajectory (L : ℝ) (hL : 0 ≤ L) : RobotTrajectory :=
  RobotTrajectory.ofAbsSubLe (fun t ↦ L - |t - L|)
    (by rw [zero_sub, abs_neg, abs_of_nonneg hL, sub_self])
    (fun t₁ t₂ _ _ ↦ by
      have hsub : (L - |t₁ - L|) - (L - |t₂ - L|) = |t₂ - L| - |t₁ - L| := by ring
      rw [hsub]
      calc
        abs (|t₂ - L| - |t₁ - L|) ≤ |(t₂ - L) - (t₁ - L)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |t₁ - t₂| := by rw [sub_sub_sub_cancel_right, abs_sub_comm])

theorem oneTurnTrajectory_pos_of_le {L t : ℝ} (hL : 0 ≤ L) (ht : t ≤ L) :
    (oneTurnTrajectory L hL).pos t = t := by
  simp only [oneTurnTrajectory, RobotTrajectory.ofAbsSubLe_pos]
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  ring

theorem oneTurnTrajectory_pos_of_ge {L t : ℝ} (hL : 0 ≤ L) (ht : L ≤ t) :
    (oneTurnTrajectory L hL).pos t = 2 * L - t := by
  simp only [oneTurnTrajectory, RobotTrajectory.ofAbsSubLe_pos]
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  ring

/-- Elapsed time before round `k` of an alternating-excursion trajectory with round lengths `r`. -/
def alternatingStartTime (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.range k, r j

/-- Explicit sum formula for `alternatingStartTime`. -/
theorem alternatingStartTime_eq_two_mul_sum (r : ℕ → ℝ) (k : ℕ) :
    alternatingStartTime r k = 2 * ∑ j ∈ Finset.range k, r j := by
  rfl

@[simp] theorem alternatingStartTime_zero (r : ℕ → ℝ) :
    alternatingStartTime r 0 = 0 := by
  simp [alternatingStartTime]

@[simp] theorem alternatingStartTime_one (r : ℕ → ℝ) :
    alternatingStartTime r 1 = 2 * r 0 := by
  simp [alternatingStartTime]

theorem alternatingStartTime_succ (r : ℕ → ℝ) (k : ℕ) :
    alternatingStartTime r (k + 1) = alternatingStartTime r k + 2 * r k := by
  simp [alternatingStartTime, Finset.sum_range_succ, mul_add]

theorem alternatingStartTime_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (k : ℕ) :
    0 ≤ alternatingStartTime r k :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ hr j)

theorem alternatingStartTime_mono {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) :
    Monotone (alternatingStartTime r) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [alternatingStartTime_succ]
  linarith [hr k]

/-- Position function of an alternating-excursion algorithm with nonnegative round distances `r`:
in round `k`, the robot leaves the origin at time `T_k = 2 ∑_{j < k} r j`, moves at speed `1` to
`(-1)^k * r k`, and returns to `0` at time `T_{k+1}`. If `∑ r j < ∞`, the robot remains at `0`
after all rounds complete. -/
noncomputable def alternatingPos (r : ℕ → ℝ) (t : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ k : ℕ, t < alternatingStartTime r (k + 1) then
      let k := Nat.find h
      (-1 : ℝ) ^ k * (r k - |(t - alternatingStartTime r k) - r k|)
    else 0

theorem alternatingPos_eq_of_mem {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {k : ℕ} {t : ℝ}
    (ht₁ : alternatingStartTime r k ≤ t) (ht₂ : t ≤ alternatingStartTime r (k + 1)) :
    alternatingPos r t = (-1 : ℝ) ^ k * (r k - |(t - alternatingStartTime r k) - r k|) := by
  classical
  by_cases hlt : t < alternatingStartTime r (k + 1)
  · have hex : ∃ m, t < alternatingStartTime r (m + 1) := ⟨k, hlt⟩
    rw [alternatingPos, dite_eq_left_of_eq_true (eq_true hex)]
    have hfind : Nat.find hex = k := by
      apply le_antisymm
      · exact Nat.find_min' hex hlt
      · by_contra hlt'
        have hm := Nat.find_spec hex
        have hle : Nat.find hex + 1 ≤ k := Nat.lt_of_not_ge hlt'
        have hT := alternatingStartTime_mono hr hle
        linarith
    simp [hfind]
  · have heq : t = alternatingStartTime r (k + 1) := le_antisymm ht₂ (le_of_not_gt hlt)
    have hrhs : (-1 : ℝ) ^ k * (r k - |(t - alternatingStartTime r k) - r k|) = 0 := by
      rw [heq, alternatingStartTime_succ]
      have hsub : alternatingStartTime r k + 2 * r k - alternatingStartTime r k - r k = r k := by
        ring
      rw [hsub, abs_of_nonneg (hr k), sub_self, mul_zero]
    rw [hrhs, alternatingPos]
    split_ifs with hex
    · set m := Nat.find hex
      have hm_spec : t < alternatingStartTime r (m + 1) := Nat.find_spec hex
      have hm_ge : k + 1 ≤ m := by
        by_contra hlt'
        have hle : m + 1 ≤ k + 1 := Nat.lt_of_not_ge hlt'
        have hT := alternatingStartTime_mono hr hle
        linarith
      have hTm : alternatingStartTime r m = t := by
        apply le_antisymm
        · cases hm_eq : m with
          | zero => omega
          | succ p =>
            have hp : p < m := by omega
            have hnot := Nat.find_min hex hp
            exact le_of_not_gt hnot
        · rw [heq]
          exact alternatingStartTime_mono hr hm_ge
      dsimp only
      rw [hTm, sub_self, zero_sub, abs_neg, abs_of_nonneg (hr m), sub_self, mul_zero]
    · rfl

theorem alternatingPos_outbound {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {k : ℕ} {t : ℝ}
    (ht₁ : alternatingStartTime r k ≤ t) (ht₂ : t ≤ alternatingStartTime r k + r k) :
    alternatingPos r t = (-1 : ℝ) ^ k * (t - alternatingStartTime r k) := by
  have ht₃ : t ≤ alternatingStartTime r (k + 1) := by
    rw [alternatingStartTime_succ]
    linarith [hr k]
  rw [alternatingPos_eq_of_mem hr ht₁ ht₃]
  rw [abs_of_nonpos (by linarith)]
  ring

theorem alternatingPos_return {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {k : ℕ} {t : ℝ}
    (ht₁ : alternatingStartTime r k + r k ≤ t) (ht₂ : t ≤ alternatingStartTime r (k + 1)) :
    alternatingPos r t = (-1 : ℝ) ^ k * (alternatingStartTime r (k + 1) - t) := by
  have ht₀ : alternatingStartTime r k ≤ t := by linarith [hr k]
  rw [alternatingPos_eq_of_mem hr ht₀ ht₂]
  rw [abs_of_nonneg (by linarith), alternatingStartTime_succ]
  ring

private lemma alternatingPos_abs_le_dist_endpoints {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {k : ℕ} {t : ℝ}
    (ht₁ : alternatingStartTime r k ≤ t) (ht₂ : t ≤ alternatingStartTime r (k + 1)) :
    |alternatingPos r t| ≤ t - alternatingStartTime r k ∧
      |alternatingPos r t| ≤ alternatingStartTime r (k + 1) - t := by
  rw [alternatingPos_eq_of_mem hr ht₁ ht₂, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hnonneg : 0 ≤ r k - |(t - alternatingStartTime r k) - r k| := by
    rw [sub_nonneg, abs_le]
    rw [alternatingStartTime_succ] at ht₂
    constructor <;> linarith
  rw [abs_of_nonneg hnonneg]
  rw [alternatingStartTime_succ] at ht₂ ⊢
  constructor
  · linarith [neg_le_abs ((t - alternatingStartTime r k) - r k)]
  · linarith [le_abs_self ((t - alternatingStartTime r k) - r k)]

private lemma alternatingPos_lip_le {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    |alternatingPos r t₁ - alternatingPos r t₂| ≤ t₂ - t₁ := by
  classical
  by_cases h1 : ∃ k, t₁ < alternatingStartTime r (k + 1)
  · set k₁ := Nat.find h1
    have hk₁_upper : t₁ < alternatingStartTime r (k₁ + 1) := Nat.find_spec h1
    have hk₁_lower : alternatingStartTime r k₁ ≤ t₁ := by
      cases hk : k₁ with
      | zero => simpa using ht₁
      | succ p => exact le_of_not_gt (Nat.find_min h1 (by omega))
    by_cases h2 : ∃ k, t₂ < alternatingStartTime r (k + 1)
    · set k₂ := Nat.find h2
      have hk₂_upper : t₂ < alternatingStartTime r (k₂ + 1) := Nat.find_spec h2
      have hk₂_lower : alternatingStartTime r k₂ ≤ t₂ := by
        cases hk : k₂ with
        | zero => simpa using le_trans ht₁ hle
        | succ p => exact le_of_not_gt (Nat.find_min h2 (by omega))
      by_cases hkeq : k₁ = k₂
      · rw [alternatingPos_eq_of_mem hr hk₁_lower hk₁_upper.le,
            alternatingPos_eq_of_mem hr (hkeq ▸ hk₂_lower) (hkeq ▸ hk₂_upper.le)]
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hsub :
            (r k₁ - |(t₁ - alternatingStartTime r k₁) - r k₁|) -
              (r k₁ - |(t₂ - alternatingStartTime r k₁) - r k₁|) =
              |(t₂ - alternatingStartTime r k₁) - r k₁| -
                |(t₁ - alternatingStartTime r k₁) - r k₁| := by ring
        rw [hsub]
        calc
          abs (|(t₂ - alternatingStartTime r k₁) - r k₁| -
              |(t₁ - alternatingStartTime r k₁) - r k₁|) ≤
              |((t₂ - alternatingStartTime r k₁) - r k₁) -
                ((t₁ - alternatingStartTime r k₁) - r k₁)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |t₂ - t₁| := by congr 1; ring
          _ = t₂ - t₁ := abs_of_nonneg (sub_nonneg.mpr hle)
      · have hklt : k₁ + 1 ≤ k₂ := by
          have hk1le2 : k₁ ≤ k₂ := Nat.find_min' h1 (lt_of_le_of_lt hle hk₂_upper)
          omega
        have hTmid : alternatingStartTime r (k₁ + 1) ≤ alternatingStartTime r k₂ :=
          alternatingStartTime_mono hr hklt
        have hb1 := (alternatingPos_abs_le_dist_endpoints hr hk₁_lower hk₁_upper.le).2
        have hb2 := (alternatingPos_abs_le_dist_endpoints hr hk₂_lower hk₂_upper.le).1
        calc
          |alternatingPos r t₁ - alternatingPos r t₂| ≤
              |alternatingPos r t₁| + |alternatingPos r t₂| := abs_sub _ _
          _ ≤ (alternatingStartTime r (k₁ + 1) - t₁) + (t₂ - alternatingStartTime r k₂) :=
            add_le_add hb1 hb2
          _ ≤ t₂ - t₁ := by linarith
    · have hpos2 : alternatingPos r t₂ = 0 := by
        rw [alternatingPos, dite_eq_right_of_eq_false (eq_false h2)]
      have hT2 : alternatingStartTime r (k₁ + 1) ≤ t₂ := le_of_not_gt fun hlt ↦ h2 ⟨k₁, hlt⟩
      have hb1 := (alternatingPos_abs_le_dist_endpoints hr hk₁_lower hk₁_upper.le).2
      rw [hpos2, sub_zero]
      linarith
  · have hpos1 : alternatingPos r t₁ = 0 := by
      rw [alternatingPos, dite_eq_right_of_eq_false (eq_false h1)]
    have h2 : ¬ ∃ k, t₂ < alternatingStartTime r (k + 1) := by
      rintro ⟨k, hk⟩
      exact h1 ⟨k, lt_of_le_of_lt hle hk⟩
    have hpos2 : alternatingPos r t₂ = 0 := by
      rw [alternatingPos, dite_eq_right_of_eq_false (eq_false h2)]
    rw [hpos1, hpos2, sub_zero, abs_zero]
    linarith

/-- Alternating-excursion `RobotTrajectory` with round excursion distances `r : ℕ → ℝ`. -/
noncomputable def alternatingTrajectory (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) : RobotTrajectory :=
  RobotTrajectory.ofAbsSubLe (alternatingPos r)
    (by
      have h := alternatingPos_outbound hr (k := 0) (t := 0)
        (by simp) (by simpa using hr 0)
      simpa using h)
    (fun t₁ t₂ ht₁ ht₂ ↦ by
      rcases le_total t₁ t₂ with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact alternatingPos_lip_le hr ht₁ hle
      · rw [abs_sub_comm (alternatingPos r t₁), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact alternatingPos_lip_le hr ht₂ hle)

@[simp] theorem alternatingTrajectory_pos (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (t : ℝ) :
    (alternatingTrajectory r hr).pos t = alternatingPos r t := by
  rfl

/-- Bounded round distances yield a contracting alternating trajectory. -/
theorem alternatingTrajectory_isContracting {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ k, r k ≤ B) :
    IsContracting (alternatingTrajectory r hr) := by
  classical
  refine Or.inl ⟨B, fun t _ ↦ ?_⟩
  simp only [alternatingTrajectory_pos, alternatingPos]
  split_ifs with h
  · set k := Nat.find h
    have habs : |(-1 : ℝ) ^ k * (r k - |(t - alternatingStartTime r k) - r k|)| ≤ r k := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hle : r k - |(t - alternatingStartTime r k) - r k| ≤ r k := by
        linarith [abs_nonneg ((t - alternatingStartTime r k) - r k)]
      have hge : -(r k) ≤ r k - |(t - alternatingStartTime r k) - r k| := by
        have hk_upper := (Nat.find_spec h).le
        rw [alternatingStartTime_succ] at hk_upper
        have hk_lower : alternatingStartTime r k ≤ t := by
          cases hk : k with
          | zero =>
            by_cases ht0 : 0 ≤ t
            · simpa using ht0
            · linarith
          | succ p => exact le_of_not_gt (Nat.find_min h (by omega))
        have habs2 : |(t - alternatingStartTime r k) - r k| ≤ r k := by
          rw [abs_le]; constructor <;> linarith
        linarith
      exact abs_le.mpr ⟨hge, hle⟩
    exact le_trans (le_abs_self _) (le_trans habs (hB k))
  · exact hB0

/-- Catch-time lemma for `alternatingTrajectory` against an `Away` target: if round `k` has the
same side as `s` and reaches at least `d + v * (T_k + r k)`, the robot meets the target at time
`(d + T_k) / (1 - v)`, yielding competitive ratio at most `1 + T_k / d`. -/
theorem alternatingTrajectory_away_catch {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {s : Side}
    {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) {k : ℕ}
    (hsign : (-1 : ℝ) ^ k = s.sign)
    (hreach : d + v * (alternatingStartTime r k + r k) ≤ r k) :
    instanceRatio (alternatingTrajectory r hr) (awayTarget s d v) ≤
      ENNReal.ofReal (1 + alternatingStartTime r k / d) := by
  set T := alternatingStartTime r k
  have hT : 0 ≤ T := alternatingStartTime_nonneg hr k
  have h1v : 0 < 1 - v := by linarith
  set t := (d + T) / (1 - v)
  have ht_ge : T ≤ t := by
    rw [le_div_iff₀ h1v]
    nlinarith
  have ht_le : t ≤ T + r k := by
    rw [div_le_iff₀ h1v]
    linarith
  have ht0 : 0 ≤ t := le_trans hT ht_ge
  have heq : (alternatingTrajectory r hr).pos t = s.sign * (d + v * t) := by
    rw [alternatingTrajectory_pos, alternatingPos_outbound hr ht_ge ht_le, hsign]
    congr 1
    simp only [t]
    field_simp
    ring
  refine instanceRatio_away_le_of_eq hd hv0 hv1 ht0 heq ?_
  have hratio : t * (1 - v) / d = 1 + T / d := by
    simp only [t]
    field_simp
  exact hratio.le

/-- Catch-time lemma for `alternatingTrajectory` against a `Toward` target (`0 ≤ v < 1`):
if round `k` has the same side `s`, `d ≤ r k + v * (T_k + r k)`, and (when `k ≥ 1`)
`v * T_{k-1} ≤ d`, then the robot catches the target at time `(d + T_k) / (1 + v)` (either on
the outbound leg of round `k` if `v * T_k ≤ d`, or on the return leg of round `k - 1` if
`d ≤ v * T_k`), yielding ratio at most `1 + T_k / d`. -/
theorem alternatingTrajectory_toward_catch {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {s : Side}
    {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) {k : ℕ}
    (hsign : (-1 : ℝ) ^ k = s.sign)
    (hreach : d ≤ r k + v * (alternatingStartTime r k + r k))
    (hprev : ∀ m, k = m + 1 → v * alternatingStartTime r m ≤ d) :
    instanceRatio (alternatingTrajectory r hr) (towardTarget s d v) ≤
      ENNReal.ofReal (1 + alternatingStartTime r k / d) := by
  set T := alternatingStartTime r k
  have hT : 0 ≤ T := alternatingStartTime_nonneg hr k
  have h1v : 0 < 1 + v := by linarith
  set t := (d + T) / (1 + v)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1v.le
  have hratio : t * (1 + v) / d = 1 + T / d := by
    simp only [t]
    field_simp
  by_cases hcross : v * T ≤ d
  · have ht_ge : T ≤ t := by
      rw [le_div_iff₀ h1v]
      linarith
    have ht_le : t ≤ T + r k := by
      rw [div_le_iff₀ h1v]
      linarith
    have heq : (alternatingTrajectory r hr).pos t = s.sign * (d - v * t) := by
      rw [alternatingTrajectory_pos, alternatingPos_outbound hr ht_ge ht_le, hsign]
      congr 1
      simp only [t]
      field_simp
      ring
    exact instanceRatio_toward_le_of_eq hd hv0 ht0 heq hratio.le
  · push Not at hcross
    cases hk : k with
    | zero =>
      simp only [T, hk, alternatingStartTime_zero, mul_zero] at hcross
      linarith
    | succ m =>
      have hm_prev : v * alternatingStartTime r m ≤ d := hprev m hk
      have hTm_succ : alternatingStartTime r (m + 1) = alternatingStartTime r m + 2 * r m :=
        alternatingStartTime_succ r m
      have ht_le : t ≤ alternatingStartTime r (m + 1) := by
        rw [div_le_iff₀ h1v]
        simp only [T, hk] at hcross ⊢
        linarith
      have ht_ge : alternatingStartTime r m + r m ≤ t := by
        rw [le_div_iff₀ h1v]
        have hT_eq : T = alternatingStartTime r m + 2 * r m := by
          simp only [T, hk, hTm_succ]
        nlinarith [hr m]
      have hsign_m : (-1 : ℝ) ^ m = -s.sign := by
        rw [hk, pow_succ] at hsign
        linarith
      have heq : (alternatingTrajectory r hr).pos t = s.sign * (d - v * t) := by
        rw [alternatingTrajectory_pos, alternatingPos_return hr ht_ge ht_le, hsign_m]
        have hT_eq : T = alternatingStartTime r (m + 1) := by simp [T, hk]
        rw [← hT_eq]
        have hval : -(T - t) = d - v * t := by
          simp only [t]
          field_simp
          ring
        linarith [congrArg (s.sign * ·) hval]
      exact instanceRatio_toward_le_of_eq hd hv0 ht0 heq hratio.le

end Papers.arxiv_2211_03686
