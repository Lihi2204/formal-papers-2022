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

public import Papers.arxiv_2210_04080.Geometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bomb Squad Problem: Instances, Delivery Schedules, Online Models, and Lemma 1.1

This module formalizes the Bomb Squad problem instances, optimal offline time formula (Eq. 1),
continuous-time delivery schedules, online algorithm models (`OneAxis`, `NoAxis` with `Visible`,
`Discoverable`, and `Invisible` boundary), and Lemma 1.1 (`lm:start`, `main.tex:121-135`) from
Coleman, Kranakis, Krizanc, and Morales-Ponce (`arXiv:2210.04080`).

## Main definitions

- `Instance`: source `S`, critical distance `D > 0`, initial robot positions `p₁, p₂`, and
  positive maximum speeds `v₁, v₂`.
- `optTimeOrdered`, `offlineOptTime`: the optimal offline delivery time formula of Equation (1).
- `DeliverySchedule`: valid continuous `v`-Lipschitz robot and F2F bomb trajectories delivering
  the bomb from `S` to distance at least `D`.
- `OneAxisAlg`, `NoAxisVisibleAlg`, `NoAxisDiscoverableAlg`, `NoAxisInvisibleAlg`: online
  algorithm models enforcing genuine F2F causality, `O(2)` frame equivariance, and boundary
  visibility constraints.

## Main results

- `optTimeOrdered_shift`, `offlineOptTime_shift`: exact time-shift decomposition of the optimal
  offline time when the slow robot reaches `S` first.
- `lemma_start`: Lemma 1.1 (`lm:start`, `main.tex:121-135`), reducing competitive-ratio upper
  bounds to `d₁ = 0` instances for shift-decomposable algorithms.
- `lemma_start_counterexample_without_shift`: witnesses that without the shift decomposition
  assumed in the proof (`main.tex:129-133`), the literal universal wording of Lemma 1.1 fails.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Bomb Squad instances and optimal offline time (Equation 1) -/

/-- A Bomb Squad problem instance (`main.tex` §1.1): source `S`, critical distance `D > 0`,
initial robot locations `p₁, p₂ ∈ ℝ²`, and positive maximum speeds `v₁, v₂ > 0`. -/
@[ext]
public structure Instance where
  /-- Initial location of the bomb (the source `S`). -/
  source : Plane
  /-- Critical safety distance `D > 0`. -/
  radius : ℝ
  /-- Positivity of the critical distance. -/
  radius_pos : 0 < radius
  /-- Initial position of robot 1. -/
  pos₁ : Plane
  /-- Initial position of robot 2. -/
  pos₂ : Plane
  /-- Maximum speed of robot 1. -/
  speed₁ : ℝ
  /-- Maximum speed of robot 2. -/
  speed₂ : ℝ
  /-- Positivity of robot 1's maximum speed. -/
  speed₁_pos : 0 < speed₁
  /-- Positivity of robot 2's maximum speed. -/
  speed₂_pos : 0 < speed₂

namespace Instance

/-- Initial Euclidean distance `d₁` of robot 1 from the source `S`. -/
@[expose]
public noncomputable def dist₁ (I : Instance) : ℝ := dist I.pos₁ I.source

/-- Initial Euclidean distance `d₂` of robot 2 from the source `S`. -/
@[expose]
public noncomputable def dist₂ (I : Instance) : ℝ := dist I.pos₂ I.source

/-- `dist₁` equals the Euclidean distance from `pos₁` to `source`. -/
public lemma dist₁_eq_dist (I : Instance) : I.dist₁ = dist I.pos₁ I.source := rfl

/-- `dist₂` equals the Euclidean distance from `pos₂` to `source`. -/
public lemma dist₂_eq_dist (I : Instance) : I.dist₂ = dist I.pos₂ I.source := rfl

/-- Nonnegativity of `dist₁`. -/
public lemma dist₁_nonneg (I : Instance) : 0 ≤ I.dist₁ := dist_nonneg

/-- Nonnegativity of `dist₂`. -/
public lemma dist₂_nonneg (I : Instance) : 0 ≤ I.dist₂ := dist_nonneg

/-- Swap the roles of robot 1 and robot 2. -/
@[expose, simps]
public def swap (I : Instance) : Instance where
  source := I.source
  radius := I.radius
  radius_pos := I.radius_pos
  pos₁ := I.pos₂
  pos₂ := I.pos₁
  speed₁ := I.speed₂
  speed₂ := I.speed₁
  speed₁_pos := I.speed₂_pos
  speed₂_pos := I.speed₁_pos

/-- Swapping twice is the identity. -/
@[simp]
public lemma swap_swap (I : Instance) : I.swap.swap = I := rfl

/-- `dist₁` of `I.swap` equals `I.dist₂`. -/
@[simp]
public lemma dist₁_swap (I : Instance) : I.swap.dist₁ = I.dist₂ := rfl

/-- `dist₂` of `I.swap` equals `I.dist₁`. -/
@[simp]
public lemma dist₂_swap (I : Instance) : I.swap.dist₂ = I.dist₁ := rfl

/-- Rigidly transform an instance by a new source `S'` and global orthogonal map `Q : O(2)`. -/
@[expose, simps]
public def transform (I : Instance) (S' : Plane) (Q : PlaneIsometry) : Instance where
  source := S'
  radius := I.radius
  radius_pos := I.radius_pos
  pos₁ := S' + Q (I.pos₁ - I.source)
  pos₂ := S' + Q (I.pos₂ - I.source)
  speed₁ := I.speed₁
  speed₂ := I.speed₂
  speed₁_pos := I.speed₁_pos
  speed₂_pos := I.speed₂_pos

/-- Rigid transformation preserves `dist₁`. -/
@[simp]
public lemma dist₁_transform (I : Instance) (S' : Plane) (Q : PlaneIsometry) :
    (I.transform S' Q).dist₁ = I.dist₁ := by
  simp [transform, dist₁, dist_eq_norm, -map_sub]

/-- Rigid transformation preserves `dist₂`. -/
@[simp]
public lemma dist₂_transform (I : Instance) (S' : Plane) (Q : PlaneIsometry) :
    (I.transform S' Q).dist₂ = I.dist₂ := by
  simp [transform, dist₂, dist_eq_norm, -map_sub]

end Instance

/-- The optimal offline delivery time formula of Equation (1) (`main.tex:201-207`) for two robots
with speeds `v₁ ≤ v₂`, initial distances `d₁, d₂`, and critical distance `D`. -/
public noncomputable def optTimeOrdered (d₁ d₂ v₁ v₂ D : ℝ) : ℝ :=
  min ((d₁ + D) / v₁) (min ((d₂ + D) / v₂) ((D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂)))

/-- Optimal offline delivery time `T_opt(I)` for any Bomb Squad instance `I`. -/
public noncomputable def offlineOptTime (I : Instance) : ℝ :=
  if I.speed₁ ≤ I.speed₂ then
    optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius
  else
    optTimeOrdered I.dist₂ I.dist₁ I.speed₂ I.speed₁ I.radius

/-- First branch upper bound on `optTimeOrdered`. -/
public lemma optTimeOrdered_le_first (d₁ d₂ v₁ v₂ D : ℝ) :
    optTimeOrdered d₁ d₂ v₁ v₂ D ≤ (d₁ + D) / v₁ :=
  min_le_left _ _

/-- Second branch upper bound on `optTimeOrdered`. -/
public lemma optTimeOrdered_le_second (d₁ d₂ v₁ v₂ D : ℝ) :
    optTimeOrdered d₁ d₂ v₁ v₂ D ≤ (d₂ + D) / v₂ :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Third (cooperative) branch upper bound on `optTimeOrdered`. -/
public lemma optTimeOrdered_le_third (d₁ d₂ v₁ v₂ D : ℝ) :
    optTimeOrdered d₁ d₂ v₁ v₂ D ≤ (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Alternative form of the cooperative branch when `d₁ = 0`. -/
public lemma coopTime_zero (d₂ v₁ v₂ D : ℝ) (hv₂ : v₂ ≠ 0) (hv12 : v₁ + v₂ ≠ 0) :
    (D - d₂) / v₂ + 2 * (0 + d₂) / (v₁ + v₂) =
      D / v₂ + d₂ * (v₂ - v₁) / (v₂ * (v₁ + v₂)) := by
  field_simp
  ring

/-- Exact difference between the third and second branches of `optTimeOrdered`. -/
public lemma third_sub_second (d₁ d₂ v₁ v₂ D : ℝ) (hv₂ : v₂ ≠ 0) (hv12 : v₁ + v₂ ≠ 0) :
    ((D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂)) - (d₂ + D) / v₂ =
      2 * (v₂ * d₁ - v₁ * d₂) / (v₂ * (v₁ + v₂)) := by
  field_simp
  ring

/-- Exact difference between the third and first branches of `optTimeOrdered`. -/
public lemma third_sub_first (d₁ d₂ v₁ v₂ D : ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hv12 : v₁ + v₂ ≠ 0) :
    ((D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂)) - (d₁ + D) / v₁ =
      -((D * (v₁ + v₂) - (v₁ * d₂ - v₂ * d₁)) * (v₂ - v₁)) / (v₁ * v₂ * (v₁ + v₂)) := by
  field_simp
  ring

/-- When the fast robot arrives at `S` first (`d₂ / v₂ ≤ d₁ / v₁`), `optTimeOrdered` equals
`(d₂ + D) / v₂`. -/
public lemma optTimeOrdered_eq_second {d₁ d₂ v₁ v₂ D : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h12 : v₁ ≤ v₂) (hD : 0 < D) (harr : d₂ / v₂ ≤ d₁ / v₁) :
    optTimeOrdered d₁ d₂ v₁ v₂ D = (d₂ + D) / v₂ := by
  have h12_pos : 0 < v₁ + v₂ := by linarith
  have hvd : v₁ * d₂ ≤ v₂ * d₁ := by
    have := (div_le_div_iff₀ hv₂ hv₁).mp harr
    linarith
  have hle1 : (d₂ + D) / v₂ ≤ (d₁ + D) / v₁ := by
    rw [div_le_div_iff₀ hv₂ hv₁]
    nlinarith
  have hle3 : (d₂ + D) / v₂ ≤ (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂) := by
    have hdiff := third_sub_second d₁ d₂ v₁ v₂ D hv₂.ne' h12_pos.ne'
    have hnn : 0 ≤ 2 * (v₂ * d₁ - v₁ * d₂) / (v₂ * (v₁ + v₂)) := by
      apply div_nonneg <;> nlinarith
    linarith
  unfold optTimeOrdered
  rw [min_eq_left hle3, min_eq_right hle1]

/-- When the slow robot reaches `S` first and meets the fast robot inside or on the boundary,
`optTimeOrdered` equals the cooperative branch. -/
public lemma optTimeOrdered_eq_third {d₁ d₂ v₁ v₂ D : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h12 : v₁ ≤ v₂) (harr : d₁ / v₁ ≤ d₂ / v₂)
    (hmeet : v₁ * d₂ - v₂ * d₁ ≤ D * (v₁ + v₂)) :
    optTimeOrdered d₁ d₂ v₁ v₂ D = (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂) := by
  have h12_pos : 0 < v₁ + v₂ := by linarith
  have hvd : v₂ * d₁ ≤ v₁ * d₂ := by
    have := (div_le_div_iff₀ hv₁ hv₂).mp harr
    linarith
  have h32 : (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂) ≤ (d₂ + D) / v₂ := by
    have hdiff := third_sub_second d₁ d₂ v₁ v₂ D hv₂.ne' h12_pos.ne'
    have hnp : 2 * (v₂ * d₁ - v₁ * d₂) / (v₂ * (v₁ + v₂)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    linarith
  have h31 : (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂) ≤ (d₁ + D) / v₁ := by
    have hdiff := third_sub_first d₁ d₂ v₁ v₂ D hv₁.ne' hv₂.ne' h12_pos.ne'
    have hnp : -((D * (v₁ + v₂) - (v₁ * d₂ - v₂ * d₁)) * (v₂ - v₁)) /
        (v₁ * v₂ * (v₁ + v₂)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith
      · positivity
    linarith
  unfold optTimeOrdered
  rw [min_eq_right h32, min_eq_right h31]

/-- When the slow robot delivers the bomb before meeting the fast robot
(`D * (v₁ + v₂) ≤ v₁ * d₂ - v₂ * d₁`), `optTimeOrdered` equals `(d₁ + D) / v₁`. -/
public lemma optTimeOrdered_eq_first {d₁ d₂ v₁ v₂ D : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h12 : v₁ ≤ v₂) (hD : 0 < D) (hfar : D * (v₁ + v₂) ≤ v₁ * d₂ - v₂ * d₁) :
    optTimeOrdered d₁ d₂ v₁ v₂ D = (d₁ + D) / v₁ := by
  have h12_pos : 0 < v₁ + v₂ := by linarith
  have h12' : (d₁ + D) / v₁ ≤ (d₂ + D) / v₂ := by
    rw [div_le_div_iff₀ hv₁ hv₂]
    nlinarith
  have h13 : (d₁ + D) / v₁ ≤ (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂) := by
    have hdiff := third_sub_first d₁ d₂ v₁ v₂ D hv₁.ne' hv₂.ne' h12_pos.ne'
    have hnn : 0 ≤ -((D * (v₁ + v₂) - (v₁ * d₂ - v₂ * d₁)) * (v₂ - v₁)) /
        (v₁ * v₂ * (v₁ + v₂)) := by
      apply div_nonneg <;> nlinarith [mul_pos hv₁ hv₂]
    linarith
  unfold optTimeOrdered
  exact min_eq_left (le_min h12' h13)

/-- `optTimeOrdered` is always at least `D / v₂`. -/
public lemma radius_div_speed₂_le_optTimeOrdered {d₁ d₂ v₁ v₂ D : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h12 : v₁ ≤ v₂) (hD : 0 < D) :
    D / v₂ ≤ optTimeOrdered d₁ d₂ v₁ v₂ D := by
  have h12_pos : 0 < v₁ + v₂ := by linarith
  unfold optTimeOrdered
  refine le_min ?_ (le_min ?_ ?_)
  · rw [div_le_div_iff₀ hv₂ hv₁]; nlinarith
  · rw [div_le_div_iff₀ hv₂ hv₂]; nlinarith
  · have hsub : ((D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂)) - D / v₂ =
        (2 * v₂ * d₁ + (v₂ - v₁) * d₂) / (v₂ * (v₁ + v₂)) := by
      field_simp; ring
    have hnn : 0 ≤ (2 * v₂ * d₁ + (v₂ - v₁) * d₂) / (v₂ * (v₁ + v₂)) := by
      apply div_nonneg <;> nlinarith
    linarith

/-- Positivity of `optTimeOrdered`. -/
public lemma optTimeOrdered_pos {d₁ d₂ v₁ v₂ D : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h12 : v₁ ≤ v₂) (hD : 0 < D) :
    0 < optTimeOrdered d₁ d₂ v₁ v₂ D :=
  lt_of_lt_of_le (div_pos hD hv₂)
    (radius_div_speed₂_le_optTimeOrdered hd₁ hd₂ hv₁ hv₂ h12 hD)

/-- When `v₁ = v₂`, `optTimeOrdered` is symmetric in `d₁, d₂`. -/
public lemma optTimeOrdered_eq_of_eq {d₁ d₂ v D : ℝ} (hv : 0 < v) :
    optTimeOrdered d₁ d₂ v v D = min ((d₁ + D) / v) ((d₂ + D) / v) := by
  have h3 : (D - d₂) / v + 2 * (d₁ + d₂) / (v + v) = (d₁ + D) / v := by
    have hv' : v ≠ 0 := hv.ne'
    have hv2 : v + v ≠ 0 := by linarith
    field_simp
    ring
  unfold optTimeOrdered
  rw [h3]
  rcases le_total ((d₁ + D) / v) ((d₂ + D) / v) with h | h
  · simp [min_eq_left h, min_eq_right h]
  · simp [min_eq_right h, min_eq_left h]

/-- `offlineOptTime` is positive for every `Instance`. -/
public lemma offlineOptTime_pos (I : Instance) : 0 < offlineOptTime I := by
  unfold offlineOptTime
  split_ifs with h
  · exact optTimeOrdered_pos I.dist₁_nonneg I.dist₂_nonneg I.speed₁_pos I.speed₂_pos h I.radius_pos
  · exact optTimeOrdered_pos I.dist₂_nonneg I.dist₁_nonneg I.speed₂_pos I.speed₁_pos
      (le_of_not_ge h) I.radius_pos

/-- `offlineOptTime` when `I.speed₁ ≤ I.speed₂`. -/
public lemma offlineOptTime_of_le {I : Instance} (h : I.speed₁ ≤ I.speed₂) :
    offlineOptTime I = optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius := by
  simp [offlineOptTime, h]

/-- `offlineOptTime` is symmetric under swapping the two robots. -/
public lemma offlineOptTime_swap (I : Instance) : offlineOptTime I.swap = offlineOptTime I := by
  unfold offlineOptTime
  by_cases h1 : I.speed₁ ≤ I.speed₂
  · by_cases h2 : I.speed₂ ≤ I.speed₁
    · have heq : I.speed₁ = I.speed₂ := le_antisymm h1 h2
      simp only [Instance.swap, Instance.dist₁, Instance.dist₂, heq, le_refl, ↓reduceIte,
        optTimeOrdered_eq_of_eq I.speed₂_pos, min_comm]
    · simp only [Instance.swap, Instance.dist₁, Instance.dist₂, h1, h2, ↓reduceIte]
  · have h2 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h1
    simp only [Instance.swap, Instance.dist₁, Instance.dist₂, h1, h2, ↓reduceIte]

/-- `offlineOptTime` is invariant under rigid motions of the plane. -/
@[simp]
public lemma offlineOptTime_transform (I : Instance) (S' : Plane) (Q : PlaneIsometry) :
    offlineOptTime (I.transform S' Q) = offlineOptTime I := by
  unfold offlineOptTime
  rw [Instance.dist₁_transform, Instance.dist₂_transform]
  rfl

/-- Monotonicity of `optTimeOrdered` in `d₁`. -/
public lemma optTimeOrdered_mono_d₁ {d₁ d₁' d₂ v₁ v₂ D : ℝ} (h : d₁ ≤ d₁')
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    optTimeOrdered d₁ d₂ v₁ v₂ D ≤ optTimeOrdered d₁' d₂ v₁ v₂ D := by
  have hv12 : 0 < v₁ + v₂ := by linarith
  unfold optTimeOrdered
  refine min_le_min ?_ (min_le_min le_rfl ?_)
  · exact div_le_div_of_nonneg_right (by linarith) hv₁.le
  · have h2 : 2 * (d₁ + d₂) / (v₁ + v₂) ≤ 2 * (d₁' + d₂) / (v₁ + v₂) :=
      div_le_div_of_nonneg_right (by linarith) hv12.le
    linarith

/-- Monotonicity of `optTimeOrdered` in `d₂` when `v₁ ≤ v₂`. -/
public lemma optTimeOrdered_mono_d₂ {d₁ d₂ d₂' v₁ v₂ D : ℝ} (h : d₂ ≤ d₂')
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h12 : v₁ ≤ v₂) :
    optTimeOrdered d₁ d₂ v₁ v₂ D ≤ optTimeOrdered d₁ d₂' v₁ v₂ D := by
  have hv12 : 0 < v₁ + v₂ := by linarith
  unfold optTimeOrdered
  refine min_le_min le_rfl (min_le_min ?_ ?_)
  · exact div_le_div_of_nonneg_right (by linarith) hv₂.le
  · have hsub : ((D - d₂') / v₂ + 2 * (d₁ + d₂') / (v₁ + v₂)) -
        ((D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂)) =
        (d₂' - d₂) * (v₂ - v₁) / (v₂ * (v₁ + v₂)) := by
      have hv₂' : v₂ ≠ 0 := hv₂.ne'
      have hv12' : v₁ + v₂ ≠ 0 := hv12.ne'
      field_simp; ring
    have hnn : 0 ≤ (d₂' - d₂) * (v₂ - v₁) / (v₂ * (v₁ + v₂)) := by
      apply div_nonneg <;> nlinarith
    linarith

/-- Exact time-shift decomposition of `optTimeOrdered` (`main.tex` Lemma 1.1):
when `0 < v₁, v₂`, advancing time by `t = d₁ / v₁` reduces `optTimeOrdered d₁ d₂ v₁ v₂ D`
to `t + optTimeOrdered 0 (d₂ - (v₂ / v₁) * d₁) v₁ v₂ D`. -/
public lemma optTimeOrdered_shift {d₁ d₂ v₁ v₂ D : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    optTimeOrdered d₁ d₂ v₁ v₂ D =
      d₁ / v₁ + optTimeOrdered 0 (d₂ - (v₂ / v₁) * d₁) v₁ v₂ D := by
  have hv₁' : v₁ ≠ 0 := hv₁.ne'
  have hv₂' : v₂ ≠ 0 := hv₂.ne'
  have hv12' : v₁ + v₂ ≠ 0 := by linarith
  unfold optTimeOrdered
  rw [add_min, add_min]
  congr 1
  · field_simp; ring
  · congr 1
    · field_simp; ring
    · field_simp; ring

/-- Scaling distances `(d₁, d₂, D)` by `c > 0` scales `optTimeOrdered` by `c`. -/
public lemma optTimeOrdered_scale_dist {d₁ d₂ v₁ v₂ D c : ℝ} (hc : 0 < c) :
    optTimeOrdered (c * d₁) (c * d₂) v₁ v₂ (c * D) = c * optTimeOrdered d₁ d₂ v₁ v₂ D := by
  unfold optTimeOrdered
  rw [mul_min_of_nonneg _ _ hc.le, mul_min_of_nonneg _ _ hc.le]
  congr 1
  · ring
  · congr 1 <;> ring

/-- Scaling speeds `(v₁, v₂)` by `c > 0` scales `optTimeOrdered` by `c⁻¹`. -/
public lemma optTimeOrdered_scale_speed {d₁ d₂ v₁ v₂ D c : ℝ} (hc : 0 < c) :
    optTimeOrdered d₁ d₂ (c * v₁) (c * v₂) D = c⁻¹ * optTimeOrdered d₁ d₂ v₁ v₂ D := by
  have hc' : c ≠ 0 := hc.ne'
  unfold optTimeOrdered
  rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hc.le),
    mul_min_of_nonneg _ _ (inv_nonneg.mpr hc.le)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · rw [← mul_add]; field_simp

/-! ### Delivery schedules (continuous Lipschitz trajectories and F2F bomb motion) -/

/-- A valid continuous-time delivery schedule for a Bomb Squad instance `I` (`main.tex` §1.1):
continuous `v₁`- and `v₂`-Lipschitz trajectories `traj₁, traj₂` in `ℝ²`, together with a bomb
trajectory `bomb` starting at `I.source`, reaching distance at least `I.radius` from `I.source`
at `time`, and moving only while collocated with a carrying robot. -/
public structure DeliverySchedule (I : Instance) where
  /-- Delivery completion time `T ≥ 0`. -/
  time : ℝ
  /-- Nonnegativity of `time`. -/
  time_nonneg : 0 ≤ time
  /-- Trajectory of robot 1 on `[0, time]`. -/
  traj₁ : ℝ → Plane
  /-- Trajectory of robot 2 on `[0, time]`. -/
  traj₂ : ℝ → Plane
  /-- Trajectory of the bomb on `[0, time]`. -/
  bomb : ℝ → Plane
  /-- Robot 1 starts at `I.pos₁`. -/
  traj₁_zero : traj₁ 0 = I.pos₁
  /-- Robot 2 starts at `I.pos₂`. -/
  traj₂_zero : traj₂ 0 = I.pos₂
  /-- The bomb starts at `I.source`. -/
  bomb_zero : bomb 0 = I.source
  /-- At `time`, the bomb is at distance at least `I.radius` from `I.source`. -/
  delivered : I.radius ≤ dist (bomb time) I.source
  /-- Speed bound for robot 1 on `[0, time]`. -/
  traj₁_lip : ∀ t ∈ Set.Icc 0 time, ∀ t' ∈ Set.Icc 0 time,
    dist (traj₁ t) (traj₁ t') ≤ I.speed₁ * |t - t'|
  /-- Speed bound for robot 2 on `[0, time]`. -/
  traj₂_lip : ∀ t ∈ Set.Icc 0 time, ∀ t' ∈ Set.Icc 0 time,
    dist (traj₂ t) (traj₂ t') ≤ I.speed₂ * |t - t'|
  /-- Global speed bound for the bomb (never exceeds `max v₁ v₂`). -/
  bomb_lip_max : ∀ t ∈ Set.Icc 0 time, ∀ t' ∈ Set.Icc 0 time,
    dist (bomb t) (bomb t') ≤ max I.speed₁ I.speed₂ * |t - t'|
  /-- While robot 2 is not collocated with the bomb on `(a, b)`, the bomb moves at speed `≤ v₁`. -/
  bomb_lip₁_of_no_r₂ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ time →
    (∀ t ∈ Set.Ioo a b, traj₂ t ≠ bomb t) → dist (bomb a) (bomb b) ≤ I.speed₁ * (b - a)
  /-- While robot 1 is not collocated with the bomb on `(a, b)`, the bomb moves at speed `≤ v₂`. -/
  bomb_lip₂_of_no_r₁ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ time →
    (∀ t ∈ Set.Ioo a b, traj₁ t ≠ bomb t) → dist (bomb a) (bomb b) ≤ I.speed₂ * (b - a)
  /-- While neither robot is collocated with the bomb on `(a, b)`, the bomb stays stationary. -/
  bomb_const_of_no_robot : ∀ a b, 0 ≤ a → a ≤ b → b ≤ time →
    (∀ t ∈ Set.Ioo a b, traj₁ t ≠ bomb t ∧ traj₂ t ≠ bomb t) → bomb a = bomb b

namespace DeliverySchedule

/-- Robot 1's trajectory is continuous on `[0, S.time]`. -/
public lemma traj₁_continuousOn {I : Instance} (S : DeliverySchedule I) :
    ContinuousOn S.traj₁ (Set.Icc 0 S.time) :=
  continuousOn_of_dist_le I.speed₁_pos.le S.traj₁_lip

/-- Robot 2's trajectory is continuous on `[0, S.time]`. -/
public lemma traj₂_continuousOn {I : Instance} (S : DeliverySchedule I) :
    ContinuousOn S.traj₂ (Set.Icc 0 S.time) :=
  continuousOn_of_dist_le I.speed₂_pos.le S.traj₂_lip

/-- The bomb trajectory is continuous on `[0, S.time]`. -/
public lemma bomb_continuousOn {I : Instance} (S : DeliverySchedule I) :
    ContinuousOn S.bomb (Set.Icc 0 S.time) :=
  continuousOn_of_dist_le (le_trans I.speed₁_pos.le (le_max_left _ _)) S.bomb_lip_max

/-- Delivery time is strictly positive. -/
public lemma time_pos {I : Instance} (S : DeliverySchedule I) : 0 < S.time := by
  by_contra h
  have ht0 : S.time = 0 := le_antisymm (not_lt.mp h) S.time_nonneg
  have hdel := S.delivered
  rw [ht0, S.bomb_zero, dist_self] at hdel
  linarith [I.radius_pos]

/-- Swap robots 1 and 2 in a delivery schedule. -/
public def swap {I : Instance} (S : DeliverySchedule I) : DeliverySchedule I.swap where
  time := S.time
  time_nonneg := S.time_nonneg
  traj₁ := S.traj₂
  traj₂ := S.traj₁
  bomb := S.bomb
  traj₁_zero := S.traj₂_zero
  traj₂_zero := S.traj₁_zero
  bomb_zero := S.bomb_zero
  delivered := S.delivered
  traj₁_lip := S.traj₂_lip
  traj₂_lip := S.traj₁_lip
  bomb_lip_max := fun t ht t' ht' ↦ by
    simpa [Instance.swap, max_comm] using S.bomb_lip_max t ht t' ht'
  bomb_lip₁_of_no_r₂ := S.bomb_lip₂_of_no_r₁
  bomb_lip₂_of_no_r₁ := S.bomb_lip₁_of_no_r₂
  bomb_const_of_no_robot := fun a b ha hab hb hno ↦
    S.bomb_const_of_no_robot a b ha hab hb fun t ht ↦ ⟨(hno t ht).2, (hno t ht).1⟩

/-- Time of swapped schedule equals time of original schedule. -/
@[simp]
public lemma swap_time {I : Instance} (S : DeliverySchedule I) : S.swap.time = S.time := by rfl

/-- Robot 1 trajectory of swapped schedule equals robot 2 trajectory of original schedule. -/
@[simp]
public lemma swap_traj₁ {I : Instance} (S : DeliverySchedule I) : S.swap.traj₁ = S.traj₂ := by rfl

/-- Robot 2 trajectory of swapped schedule equals robot 1 trajectory of original schedule. -/
@[simp]
public lemma swap_traj₂ {I : Instance} (S : DeliverySchedule I) : S.swap.traj₂ = S.traj₁ := by rfl

/-- Bomb trajectory of swapped schedule equals bomb trajectory of original schedule. -/
@[simp]
public lemma swap_bomb {I : Instance} (S : DeliverySchedule I) : S.swap.bomb = S.bomb := by rfl

/-- Rigidly transform a delivery schedule by `(S', Q)`. -/
public def transform {I : Instance} (S : DeliverySchedule I) (S' : Plane)
    (Q : PlaneIsometry) : DeliverySchedule (I.transform S' Q) where
  time := S.time
  time_nonneg := S.time_nonneg
  traj₁ := fun t ↦ S' + Q (S.traj₁ t - I.source)
  traj₂ := fun t ↦ S' + Q (S.traj₂ t - I.source)
  bomb := fun t ↦ S' + Q (S.bomb t - I.source)
  traj₁_zero := by simp [Instance.transform, S.traj₁_zero]
  traj₂_zero := by simp [Instance.transform, S.traj₂_zero]
  bomb_zero := by simp [Instance.transform, S.bomb_zero]
  delivered := by
    have hd : dist (S' + Q (S.bomb S.time - I.source)) S' = dist (S.bomb S.time) I.source := by
      simp [dist_eq_norm, -map_sub]
    change I.radius ≤ dist (S' + Q (S.bomb S.time - I.source)) S'
    rw [hd]
    exact S.delivered
  traj₁_lip := fun t ht t' ht' ↦ by
    have hdist : dist (S' + Q (S.traj₁ t - I.source)) (S' + Q (S.traj₁ t' - I.source)) =
        dist (S.traj₁ t) (S.traj₁ t') := by
      simp [dist_eq_norm, ← map_sub]
    rw [hdist]
    exact S.traj₁_lip t ht t' ht'
  traj₂_lip := fun t ht t' ht' ↦ by
    have hdist : dist (S' + Q (S.traj₂ t - I.source)) (S' + Q (S.traj₂ t' - I.source)) =
        dist (S.traj₂ t) (S.traj₂ t') := by
      simp [dist_eq_norm, ← map_sub]
    rw [hdist]
    exact S.traj₂_lip t ht t' ht'
  bomb_lip_max := fun t ht t' ht' ↦ by
    have hdist : dist (S' + Q (S.bomb t - I.source)) (S' + Q (S.bomb t' - I.source)) =
        dist (S.bomb t) (S.bomb t') := by
      simp [dist_eq_norm, ← map_sub]
    rw [hdist]
    exact S.bomb_lip_max t ht t' ht'
  bomb_lip₁_of_no_r₂ := fun a b ha hab hb hno ↦ by
    have hdist : dist (S' + Q (S.bomb a - I.source)) (S' + Q (S.bomb b - I.source)) =
        dist (S.bomb a) (S.bomb b) := by
      simp [dist_eq_norm, ← map_sub]
    rw [hdist]
    refine S.bomb_lip₁_of_no_r₂ a b ha hab hb fun t ht heq ↦ hno t ht ?_
    rw [heq]
  bomb_lip₂_of_no_r₁ := fun a b ha hab hb hno ↦ by
    have hdist : dist (S' + Q (S.bomb a - I.source)) (S' + Q (S.bomb b - I.source)) =
        dist (S.bomb a) (S.bomb b) := by
      simp [dist_eq_norm, ← map_sub]
    rw [hdist]
    refine S.bomb_lip₂_of_no_r₁ a b ha hab hb fun t ht heq ↦ hno t ht ?_
    rw [heq]
  bomb_const_of_no_robot := fun a b ha hab hb hno ↦ by
    have h : S.bomb a = S.bomb b :=
      S.bomb_const_of_no_robot a b ha hab hb fun t ht ↦
        ⟨fun heq ↦ (hno t ht).1 (by rw [heq]), fun heq ↦ (hno t ht).2 (by rw [heq])⟩
    rw [h]

/-- Time of transformed schedule equals original time. -/
@[simp]
public lemma transform_time {I : Instance} (S : DeliverySchedule I) (S' : Plane)
    (Q : PlaneIsometry) : (S.transform S' Q).time = S.time := by rfl

/-- Robot 1 trajectory of transformed schedule. -/
@[simp]
public lemma transform_traj₁ {I : Instance} (S : DeliverySchedule I) (S' : Plane)
    (Q : PlaneIsometry) (t : ℝ) :
    (S.transform S' Q).traj₁ t = S' + Q (S.traj₁ t - I.source) := by rfl

/-- Robot 2 trajectory of transformed schedule. -/
@[simp]
public lemma transform_traj₂ {I : Instance} (S : DeliverySchedule I) (S' : Plane)
    (Q : PlaneIsometry) (t : ℝ) :
    (S.transform S' Q).traj₂ t = S' + Q (S.traj₂ t - I.source) := by rfl

/-- Bomb trajectory of transformed schedule. -/
@[simp]
public lemma transform_bomb {I : Instance} (S : DeliverySchedule I) (S' : Plane)
    (Q : PlaneIsometry) (t : ℝ) :
    (S.transform S' Q).bomb t = S' + Q (S.bomb t - I.source) := by rfl

end DeliverySchedule

/-! ### Online algorithm models (`OneAxis` and `NoAxis` with three boundary models) -/

/-- An online algorithm in the `OneAxis` model (`main.tex` §1.1, §3): robots share a common
axis/direction and know their own position relative to `S`, own speed, and `D` (for
`VisibleBoundary`, or none for stronger boundary models), exchanging information only
face-to-face. -/
public structure OneAxisAlg where
  /-- Delivery schedule produced on instance `I`. -/
  run : (I : Instance) → DeliverySchedule I
  /-- F2F causality for robot 1 before any contact with robot 2. -/
  causal₁ : ∀ (I I' : Instance),
    I.source = I'.source → I.radius = I'.radius → I.pos₁ = I'.pos₁ → I.speed₁ = I'.speed₁ →
    ∀ t₀, 0 ≤ t₀ → t₀ ≤ (run I).time → t₀ ≤ (run I').time →
    (∀ t ∈ Set.Ico 0 t₀, (run I).traj₂ t ≠ (run I).traj₁ t ∧ (run I).traj₂ t ≠ (run I).bomb t) →
    (∀ t ∈ Set.Ico 0 t₀,
      (run I').traj₂ t ≠ (run I').traj₁ t ∧ (run I').traj₂ t ≠ (run I').bomb t) →
    ∀ t ∈ Set.Icc 0 t₀, (run I).traj₁ t = (run I').traj₁ t ∧ (run I).bomb t = (run I').bomb t
  /-- Symmetric F2F causality for robot 2 before any contact with robot 1. -/
  causal₂ : ∀ (I I' : Instance),
    I.source = I'.source → I.radius = I'.radius → I.pos₂ = I'.pos₂ → I.speed₂ = I'.speed₂ →
    ∀ t₀, 0 ≤ t₀ → t₀ ≤ (run I).time → t₀ ≤ (run I').time →
    (∀ t ∈ Set.Ico 0 t₀, (run I).traj₁ t ≠ (run I).traj₂ t ∧ (run I).traj₁ t ≠ (run I).bomb t) →
    (∀ t ∈ Set.Ico 0 t₀,
      (run I').traj₁ t ≠ (run I').traj₂ t ∧ (run I').traj₁ t ≠ (run I').bomb t) →
    ∀ t ∈ Set.Icc 0 t₀, (run I).traj₂ t = (run I').traj₂ t ∧ (run I).bomb t = (run I').bomb t

/-- An online algorithm in the `NoAxis / VisibleBoundary` model (`main.tex` §1.1, §4.1):
robots are `O(2)`-disoriented (each has an arbitrary local orthogonal frame `O₁, O₂ : O(2)`
around `S`), know `D`, and communicate only F2F. -/
public structure NoAxisVisibleAlg where
  /-- Delivery schedule produced on instance `I` with disoriented local frames `O₁, O₂`. -/
  run : (I : Instance) → (O₁ O₂ : PlaneIsometry) → DeliverySchedule I
  /-- Global rigid-motion equivariance: rotating/translating the entire plane and both local
  frames transforms all trajectories rigidly with the exact same delivery time. -/
  frame_equivariant : ∀ (I : Instance) (O₁ O₂ Q : PlaneIsometry) (S' : Plane),
    let I' := I.transform S' Q
    let sch := run I O₁ O₂
    let sch' := run I' (O₁.trans Q) (O₂.trans Q)
    sch'.time = sch.time ∧
    (∀ t ∈ Set.Icc 0 sch.time,
      sch'.traj₁ t = S' + Q (sch.traj₁ t - I.source) ∧
      sch'.traj₂ t = S' + Q (sch.traj₂ t - I.source) ∧
      sch'.bomb t = S' + Q (sch.bomb t - I.source))
  /-- Local F2F causality for robot 1 in its own local frame `O₁⁻¹ (· - S)`. -/
  local_causal₁ : ∀ (I I' : Instance) (O₁ O₂ O₁' O₂' : PlaneIsometry),
    I.radius = I'.radius → I.speed₁ = I'.speed₁ →
    O₁.symm (I.pos₁ - I.source) = O₁'.symm (I'.pos₁ - I'.source) →
    ∀ t₀, 0 ≤ t₀ → t₀ ≤ (run I O₁ O₂).time → t₀ ≤ (run I' O₁' O₂').time →
    (∀ t ∈ Set.Ico 0 t₀, (run I O₁ O₂).traj₁ t ≠ (run I O₁ O₂).traj₂ t) →
    (∀ t ∈ Set.Ico 0 t₀, (run I' O₁' O₂').traj₁ t ≠ (run I' O₁' O₂').traj₂ t) →
    (∀ t ∈ Set.Ico 0 t₀,
      ((run I O₁ O₂).traj₁ t = I.source ∨ (run I' O₁' O₂').traj₁ t = I'.source) →
      ((run I O₁ O₂).bomb t = I.source ↔ (run I' O₁' O₂').bomb t = I'.source)) →
    ∀ t ∈ Set.Icc 0 t₀,
      O₁.symm ((run I O₁ O₂).traj₁ t - I.source) =
        O₁'.symm ((run I' O₁' O₂').traj₁ t - I'.source)
  /-- Local F2F causality for robot 2 in its own local frame `O₂⁻¹ (· - S)`. -/
  local_causal₂ : ∀ (I I' : Instance) (O₁ O₂ O₁' O₂' : PlaneIsometry),
    I.radius = I'.radius → I.speed₂ = I'.speed₂ →
    O₂.symm (I.pos₂ - I.source) = O₂'.symm (I'.pos₂ - I'.source) →
    ∀ t₀, 0 ≤ t₀ → t₀ ≤ (run I O₁ O₂).time → t₀ ≤ (run I' O₁' O₂').time →
    (∀ t ∈ Set.Ico 0 t₀, (run I O₁ O₂).traj₂ t ≠ (run I O₁ O₂).traj₁ t) →
    (∀ t ∈ Set.Ico 0 t₀, (run I' O₁' O₂').traj₂ t ≠ (run I' O₁' O₂').traj₁ t) →
    (∀ t ∈ Set.Ico 0 t₀,
      ((run I O₁ O₂).traj₂ t = I.source ∨ (run I' O₁' O₂').traj₂ t = I'.source) →
      ((run I O₁ O₂).bomb t = I.source ↔ (run I' O₁' O₂').bomb t = I'.source)) →
    ∀ t ∈ Set.Icc 0 t₀,
      O₂.symm ((run I O₁ O₂).traj₂ t - I.source) =
        O₂'.symm ((run I' O₁' O₂').traj₂ t - I'.source)

/-- An online algorithm in the `NoAxis / DiscoverableBoundary` model (`main.tex` §1.1, §4.2):
same as `NoAxisVisibleAlg`, except that a robot's pre-contact local motion cannot depend on
`I.radius` until it visits the boundary (`dist (traj t) S ≥ I.radius`). -/
public structure NoAxisDiscoverableAlg where
  /-- Delivery schedule produced on instance `I` with disoriented local frames `O₁, O₂`. -/
  run : (I : Instance) → (O₁ O₂ : PlaneIsometry) → DeliverySchedule I
  /-- Global rigid-motion equivariance. -/
  frame_equivariant : ∀ (I : Instance) (O₁ O₂ Q : PlaneIsometry) (S' : Plane),
    let I' := I.transform S' Q
    let sch := run I O₁ O₂
    let sch' := run I' (O₁.trans Q) (O₂.trans Q)
    sch'.time = sch.time ∧
    (∀ t ∈ Set.Icc 0 sch.time,
      sch'.traj₁ t = S' + Q (sch.traj₁ t - I.source) ∧
      sch'.traj₂ t = S' + Q (sch.traj₂ t - I.source) ∧
      sch'.bomb t = S' + Q (sch.bomb t - I.source))
  /-- Local causality for robot 1 while strictly inside the boundary (unknown `D`). -/
  local_causal₁_inside : ∀ (I I' : Instance) (O₁ O₂ O₁' O₂' : PlaneIsometry),
    I.speed₁ = I'.speed₁ →
    O₁.symm (I.pos₁ - I.source) = O₁'.symm (I'.pos₁ - I'.source) →
    ∀ t₀, 0 ≤ t₀ → t₀ ≤ (run I O₁ O₂).time → t₀ ≤ (run I' O₁' O₂').time →
    (∀ t ∈ Set.Ico 0 t₀, dist ((run I O₁ O₂).traj₁ t) I.source < I.radius) →
    (∀ t ∈ Set.Ico 0 t₀, dist ((run I' O₁' O₂').traj₁ t) I'.source < I'.radius) →
    (∀ t ∈ Set.Ico 0 t₀, (run I O₁ O₂).traj₁ t ≠ (run I O₁ O₂).traj₂ t) →
    (∀ t ∈ Set.Ico 0 t₀, (run I' O₁' O₂').traj₁ t ≠ (run I' O₁' O₂').traj₂ t) →
    (∀ t ∈ Set.Ico 0 t₀,
      ((run I O₁ O₂).traj₁ t = I.source ∨ (run I' O₁' O₂').traj₁ t = I'.source) →
      ((run I O₁ O₂).bomb t = I.source ↔ (run I' O₁' O₂').bomb t = I'.source)) →
    ∀ t ∈ Set.Icc 0 t₀,
      O₁.symm ((run I O₁ O₂).traj₁ t - I.source) =
        O₁'.symm ((run I' O₁' O₂').traj₁ t - I'.source)
  /-- Local causality for robot 2 while strictly inside the boundary (unknown `D`). -/
  local_causal₂_inside : ∀ (I I' : Instance) (O₁ O₂ O₁' O₂' : PlaneIsometry),
    I.speed₂ = I'.speed₂ →
    O₂.symm (I.pos₂ - I.source) = O₂'.symm (I'.pos₂ - I'.source) →
    ∀ t₀, 0 ≤ t₀ → t₀ ≤ (run I O₁ O₂).time → t₀ ≤ (run I' O₁' O₂').time →
    (∀ t ∈ Set.Ico 0 t₀, dist ((run I O₁ O₂).traj₂ t) I.source < I.radius) →
    (∀ t ∈ Set.Ico 0 t₀, dist ((run I' O₁' O₂').traj₂ t) I'.source < I'.radius) →
    (∀ t ∈ Set.Ico 0 t₀, (run I O₁ O₂).traj₂ t ≠ (run I O₁ O₂).traj₁ t) →
    (∀ t ∈ Set.Ico 0 t₀, (run I' O₁' O₂').traj₂ t ≠ (run I' O₁' O₂').traj₁ t) →
    (∀ t ∈ Set.Ico 0 t₀,
      ((run I O₁ O₂).traj₂ t = I.source ∨ (run I' O₁' O₂').traj₂ t = I'.source) →
      ((run I O₁ O₂).bomb t = I.source ↔ (run I' O₁' O₂').bomb t = I'.source)) →
    ∀ t ∈ Set.Icc 0 t₀,
      O₂.symm ((run I O₁ O₂).traj₂ t - I.source) =
        O₂'.symm ((run I' O₁' O₂').traj₂ t - I'.source)

/-- A radius-free configuration for the `NoAxis / InvisibleBoundary` model: source, initial
positions, and positive maximum speeds (with NO critical distance `D`). -/
@[ext]
public structure InvisibleConfig where
  /-- Source location `S`. -/
  source : Plane
  /-- Initial position of robot 1. -/
  pos₁ : Plane
  /-- Initial position of robot 2. -/
  pos₂ : Plane
  /-- Maximum speed of robot 1. -/
  speed₁ : ℝ
  /-- Maximum speed of robot 2. -/
  speed₂ : ℝ
  /-- Positivity of robot 1's speed. -/
  speed₁_pos : 0 < speed₁
  /-- Positivity of robot 2's speed. -/
  speed₂_pos : 0 < speed₂

/-- Extract the radius-free configuration of an `Instance`. -/
@[expose, simps]
public def Instance.toInvisible (I : Instance) : InvisibleConfig where
  source := I.source
  pos₁ := I.pos₁
  pos₂ := I.pos₂
  speed₁ := I.speed₁
  speed₂ := I.speed₂
  speed₁_pos := I.speed₁_pos
  speed₂_pos := I.speed₂_pos

/-- Rigidly transform an `InvisibleConfig` by `(S', Q)`. -/
@[expose, simps]
public def InvisibleConfig.transform (C : InvisibleConfig) (S' : Plane)
    (Q : PlaneIsometry) : InvisibleConfig where
  source := S'
  pos₁ := S' + Q (C.pos₁ - C.source)
  pos₂ := S' + Q (C.pos₂ - C.source)
  speed₁ := C.speed₁
  speed₂ := C.speed₂
  speed₁_pos := C.speed₁_pos
  speed₂_pos := C.speed₂_pos

/-- An online algorithm in the `NoAxis / InvisibleBoundary` model on a domain
`Dom : Instance → Prop` (`main.tex` §1.1, §4.3): trajectories depend ONLY on
`(C : InvisibleConfig)` and `(O₁, O₂ : O(2))`, with zero dependence on the unknown critical
distance `D`. -/
public structure NoAxisInvisibleAlg (Dom : Instance → Prop) where
  /-- Robot 1's infinite-horizon trajectory, completely independent of `D`. -/
  traj₁ : InvisibleConfig → PlaneIsometry → PlaneIsometry → ℝ → Plane
  /-- Robot 2's infinite-horizon trajectory, completely independent of `D`. -/
  traj₂ : InvisibleConfig → PlaneIsometry → PlaneIsometry → ℝ → Plane
  /-- Bomb's infinite-horizon trajectory, completely independent of `D`. -/
  bomb : InvisibleConfig → PlaneIsometry → PlaneIsometry → ℝ → Plane
  /-- Delivery time on each instance `I` satisfying `Dom I`. -/
  deliveryTime : (I : Instance) → Dom I → PlaneIsometry → PlaneIsometry → ℝ
  /-- Proof that the radius-independent trajectories form a valid `DeliverySchedule I`
  terminating at `deliveryTime I hI O₁ O₂`. -/
  valid : ∀ (I : Instance) (hI : Dom I) (O₁ O₂ : PlaneIsometry),
    ∃ S : DeliverySchedule I,
      S.time = deliveryTime I hI O₁ O₂ ∧
      S.traj₁ = traj₁ I.toInvisible O₁ O₂ ∧
      S.traj₂ = traj₂ I.toInvisible O₁ O₂ ∧
      S.bomb = bomb I.toInvisible O₁ O₂
  /-- Global rigid-motion equivariance of the radius-independent trajectories. -/
  frame_equivariant : ∀ (C : InvisibleConfig) (O₁ O₂ Q : PlaneIsometry) (S' : Plane) (t : ℝ),
    0 ≤ t →
    traj₁ (C.transform S' Q) (O₁.trans Q) (O₂.trans Q) t = S' + Q (traj₁ C O₁ O₂ t - C.source) ∧
    traj₂ (C.transform S' Q) (O₁.trans Q) (O₂.trans Q) t = S' + Q (traj₂ C O₁ O₂ t - C.source) ∧
    bomb (C.transform S' Q) (O₁.trans Q) (O₂.trans Q) t = S' + Q (bomb C O₁ O₂ t - C.source)
  /-- Local F2F causality for robot 1 (independent of `D` and of robot 2 prior to meeting or
  bomb-absence observation at `S`). -/
  local_causal₁ : ∀ (C C' : InvisibleConfig) (O₁ O₂ O₁' O₂' : PlaneIsometry),
    C.speed₁ = C'.speed₁ →
    O₁.symm (C.pos₁ - C.source) = O₁'.symm (C'.pos₁ - C'.source) →
    ∀ t₀, 0 ≤ t₀ →
    (∀ t ∈ Set.Ico 0 t₀, traj₁ C O₁ O₂ t ≠ traj₂ C O₁ O₂ t) →
    (∀ t ∈ Set.Ico 0 t₀, traj₁ C' O₁' O₂' t ≠ traj₂ C' O₁' O₂' t) →
    (∀ t ∈ Set.Ico 0 t₀,
      (traj₁ C O₁ O₂ t = C.source ∨ traj₁ C' O₁' O₂' t = C'.source) →
      (bomb C O₁ O₂ t = C.source ↔ bomb C' O₁' O₂' t = C'.source)) →
    ∀ t ∈ Set.Icc 0 t₀,
      O₁.symm (traj₁ C O₁ O₂ t - C.source) = O₁'.symm (traj₁ C' O₁' O₂' t - C'.source)
  /-- Local F2F causality for robot 2. -/
  local_causal₂ : ∀ (C C' : InvisibleConfig) (O₁ O₂ O₁' O₂' : PlaneIsometry),
    C.speed₂ = C'.speed₂ →
    O₂.symm (C.pos₂ - C.source) = O₂'.symm (C'.pos₂ - C'.source) →
    ∀ t₀, 0 ≤ t₀ →
    (∀ t ∈ Set.Ico 0 t₀, traj₂ C O₁ O₂ t ≠ traj₁ C O₁ O₂ t) →
    (∀ t ∈ Set.Ico 0 t₀, traj₂ C' O₁' O₂' t ≠ traj₁ C' O₁' O₂' t) →
    (∀ t ∈ Set.Ico 0 t₀,
      (traj₂ C O₁ O₂ t = C.source ∨ traj₂ C' O₁' O₂' t = C'.source) →
      (bomb C O₁ O₂ t = C.source ↔ bomb C' O₁' O₂' t = C'.source)) →
    ∀ t ∈ Set.Icc 0 t₀,
      O₂.symm (traj₂ C O₁ O₂ t - C.source) = O₂'.symm (traj₂ C' O₁' O₂' t - C'.source)

/-! ### Competitive ratio predicates and Lemma 1.1 (`lm:start`) -/

/-- Upper bound `c` on the competitive ratio of a `OneAxisAlg`. -/
@[expose]
public def OneAxisAlg.HasCompetitiveRatio (A : OneAxisAlg) (c : ℝ) : Prop :=
  ∀ I : Instance, (A.run I).time ≤ c * offlineOptTime I

/-- Upper bound `c` on the competitive ratio of a `NoAxisVisibleAlg` across all instances and
disoriented frames `O₁, O₂ : O(2)`. -/
@[expose]
public def NoAxisVisibleAlg.HasCompetitiveRatio (A : NoAxisVisibleAlg) (c : ℝ) : Prop :=
  ∀ (I : Instance) (O₁ O₂ : PlaneIsometry), (A.run I O₁ O₂).time ≤ c * offlineOptTime I

/-- Upper bound `c` on the competitive ratio of a `NoAxisDiscoverableAlg`. -/
@[expose]
public def NoAxisDiscoverableAlg.HasCompetitiveRatio (A : NoAxisDiscoverableAlg) (c : ℝ) : Prop :=
  ∀ (I : Instance) (O₁ O₂ : PlaneIsometry), (A.run I O₁ O₂).time ≤ c * offlineOptTime I

/-- Upper bound `c` on the competitive ratio of a `NoAxisInvisibleAlg` on its domain `Dom`. -/
@[expose]
public def NoAxisInvisibleAlg.HasCompetitiveRatio {Dom : Instance → Prop}
    (A : NoAxisInvisibleAlg Dom) (c : ℝ) : Prop :=
  ∀ (I : Instance) (hI : Dom I) (O₁ O₂ : PlaneIsometry),
    A.deliveryTime I hI O₁ O₂ ≤ c * offlineOptTime I

/-- Exact shifted instance obtained after advancing time by `t = I.dist₁ / I.speed₁` when
robot 1 (the slower robot) moves directly to `I.source` and robot 2 moves directly toward
`I.source` for time `t`. -/
@[expose, simps]
public noncomputable def shiftedInstance (I : Instance) : Instance where
  source := I.source
  radius := I.radius
  radius_pos := I.radius_pos
  pos₁ := I.source
  pos₂ := I.source + (I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁) • eastVec
  speed₁ := I.speed₁
  speed₂ := I.speed₂
  speed₁_pos := I.speed₁_pos
  speed₂_pos := I.speed₂_pos

/-- `dist₁` of `shiftedInstance` is `0`. -/
@[simp]
public lemma dist₁_shiftedInstance (I : Instance) :
    (shiftedInstance I).dist₁ = 0 := by
  simp [shiftedInstance, Instance.dist₁]

/-- `dist₂` of `shiftedInstance` is `I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁` when
`I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂`. -/
public lemma dist₂_shiftedInstance (I : Instance)
    (harr : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂) :
    (shiftedInstance I).dist₂ = I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁ := by
  simp only [shiftedInstance, Instance.dist₂, dist_eq_norm, add_sub_cancel_left, norm_smul,
    norm_eastVec, mul_one, Real.norm_eq_abs]
  have hnn : 0 ≤ I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁ := by
    have h1 := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp harr
    have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]
      linarith
    linarith
  exact abs_of_nonneg hnn

/-- Exact time-shift identity for `offlineOptTime` (`main.tex` Lemma 1.1). -/
public lemma offlineOptTime_shift (I : Instance) (h12 : I.speed₁ ≤ I.speed₂)
    (harr : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂) :
    offlineOptTime I = I.dist₁ / I.speed₁ + offlineOptTime (shiftedInstance I) := by
  have h12' : (shiftedInstance I).speed₁ ≤ (shiftedInstance I).speed₂ := h12
  rw [offlineOptTime_of_le h12, offlineOptTime_of_le h12', dist₁_shiftedInstance,
    dist₂_shiftedInstance I harr]
  exact optTimeOrdered_shift I.speed₁_pos I.speed₂_pos

/-- **Lemma 1.1 (`lm:start`, `main.tex:121-135`, shift-decomposable form)**:
Suppose `I` is an instance in which robot 1 is slower (`v₁ ≤ v₂`) and reaches `S` no later than
robot 2 (`d₁ / v₁ ≤ d₂ / v₂`). If an algorithm's delivery time `cost` splits across the initial
travel time `t = d₁ / v₁` as `cost I ≤ t + cost (shiftedInstance I)` (as used in the proof
at `main.tex:129-133`), and `c ≥ 1` bounds `cost / offlineOptTime` on instances where the slow
robot starts at `S`, then `cost I ≤ c * offlineOptTime I`. -/
public theorem lemma_start {cost : Instance → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hzero : ∀ J : Instance, J.speed₁ ≤ J.speed₂ → J.pos₁ = J.source →
      cost J ≤ c * offlineOptTime J)
    (I : Instance) (h12 : I.speed₁ ≤ I.speed₂)
    (harr : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂)
    (hsplit : cost I ≤ I.dist₁ / I.speed₁ + cost (shiftedInstance I)) :
    cost I ≤ c * offlineOptTime I := by
  have hopt := offlineOptTime_shift I h12 harr
  have hsh : cost (shiftedInstance I) ≤ c * offlineOptTime (shiftedInstance I) :=
    hzero (shiftedInstance I) h12 rfl
  have ht_nn : 0 ≤ I.dist₁ / I.speed₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  rw [hopt]
  nlinarith

/-- Counterexample showing that the literal universal phrasing of Lemma 1.1 (`main.tex:121-123`)
requires the shift-decomposition property of `main.tex:129-133`: without it, a valid delivery
cost function can have competitive ratio `1` on all `pos₁ = source` instances yet exceed any
constant `B` on an instance with `v₁ ≤ v₂` and `d₁ / v₁ ≤ d₂ / v₂`. -/
public theorem lemma_start_counterexample_without_shift (B : ℝ) :
    ∃ (cost : Instance → ℝ),
      (∀ I : Instance, offlineOptTime I ≤ cost I) ∧
      (∀ J : Instance, J.speed₁ ≤ J.speed₂ → J.pos₁ = J.source →
        cost J ≤ 1 * offlineOptTime J) ∧
      (∃ I : Instance, I.speed₁ ≤ I.speed₂ ∧ I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ ∧
        B * offlineOptTime I < cost I) := by
  let M : ℝ := max 1 (B + 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMB : B + 2 ≤ M := le_max_right _ _
  refine ⟨fun I ↦ if I.pos₁ = I.source then offlineOptTime I else (M + 1) * offlineOptTime I,
    ?_, ?_, ?_⟩
  · intro I
    dsimp only
    split_ifs
    · exact le_rfl
    · nlinarith [offlineOptTime_pos I]
  · intro J _ hpos
    simp [hpos]
  · let I : Instance :=
      { source := 0
        radius := 1
        radius_pos := zero_lt_one
        pos₁ := eastVec
        pos₂ := (2 : ℝ) • eastVec
        speed₁ := 1
        speed₂ := 1
        speed₁_pos := zero_lt_one
        speed₂_pos := zero_lt_one }
    have hne : I.pos₁ ≠ I.source := by
      intro heq
      have : ‖I.pos₁‖ = ‖I.source‖ := congrArg norm heq
      simp [I] at this
    refine ⟨I, le_rfl, ?_, ?_⟩
    · simp only [I, Instance.dist₁, Instance.dist₂, dist_zero_right, norm_eastVec,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    · dsimp only
      simp only [hne, ↓reduceIte]
      nlinarith [offlineOptTime_pos I]

end Papers.arxiv_2210_04080
end
