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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# `NoAxis / DiscoverableBoundary` Model: Algorithm 4 and Theorem 4.3 (`15 / 4`)

This module formalizes Section 4.2 (`NoAxis / DiscoverableBoundary`) of Coleman, Kranakis,
Krizanc, and Morales-Ponce (`arXiv:2210.04080`):

1. **Algorithm 4 (`alg:online_noaxis_discoverableboundary`, `main.tex:594-608`)** packaged as a
   genuine `NoAxisDiscoverableAlg` (`discoverableBoundaryAlg`), satisfying `O(2)` frame
   equivariance and interior boundary-ignorant causality (`local_causal₁_inside`,
   `local_causal₂_inside`).
2. **Theorem 4.3 (`main.tex:611-709`)**: Algorithm 4 has competitive ratio at most `15 / 4`
   (`theorem_discoverable_upper`) and this bound is exact (`theorem_discoverable_tight`).
3. **Obstruction witness for omitted Theorem 4.2 (`main.tex:564-590`)**:
   `discoverable_case2_witness_beaten` proves that on the explicit Case 2 instance
   `D = 1, d₁ = 0, v₁ = 1, d₂ = 1 / 2, v₂ = 9 / 2` (`main.tex:582`), a boundary-independent
   logarithmic-spiral interception achieves delivery time strictly below `3 * offlineOptTime I`
   across every pair of disoriented frames `O₁, O₂ : O(2)`.

## Main definitions

- `discoverReadyTime`, `discoverPrepTraj`, `discoverCarryTraj`: robot trajectories of Algorithm 4.
- `discoverableBoundarySchedule`, `discoverableBoundaryAlg`: Algorithm 4 as a
  `NoAxisDiscoverableAlg`.

## Main results

- `theorem_discoverable_upper`: Algorithm 4 has competitive ratio at most `15 / 4`.
- `theorem_discoverable_tight`: Algorithm 4's competitive ratio approaches `15 / 4`.
- `discoverable_case2_witness_beaten`: explicit `< 3` spiral interception on Case 2's witness.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Algorithm 4 (`alg:online_noaxis_discoverableboundary`) -/

/-- Time at which a robot with initial position `p`, speed `v`, and critical distance `D` is ready
at `S` to pick up the bomb in Algorithm 4: `(d + D) / v` if it discovered the boundary on its way
to `S` (`D ≤ d`), and `(d + 2D) / v` otherwise (`d < D`). -/
public noncomputable def discoverReadyTime (p S : Plane) (D v : ℝ) : ℝ :=
  if D ≤ dist p S then (dist p S + D) / v else (dist p S + 2 * D) / v

/-- Preparation trajectory of a robot in Algorithm 4 before time `discoverReadyTime`: move to `S`;
if `D ≤ d` wait `D / v` at `S`; else walk out along `O eastVec` to radius `D` and return to `S`. -/
public noncomputable def discoverPrepTraj (p S : Plane) (O : PlaneIsometry) (D v t : ℝ) : Plane :=
  let t_arr := dist p S / v
  if D ≤ dist p S then
    if t ≤ t_arr then segTraj p S 0 t_arr t else S
  else
    let t_out := t_arr + D / v
    let t_ret := t_arr + 2 * D / v
    if t ≤ t_arr then segTraj p S 0 t_arr t
    else if t ≤ t_out then S + (v * (t - t_arr)) • O eastVec
    else if t ≤ t_ret then S + (D - v * (t - t_out)) • O eastVec
    else S

/-- Full trajectory of the bomb-carrying robot in Algorithm 4: executes `discoverPrepTraj` until
`discoverReadyTime`, then carries the bomb along `O eastVec` at speed `v`. -/
public noncomputable def discoverCarryTraj (p S : Plane) (O : PlaneIsometry) (D v t : ℝ) : Plane :=
  let R := discoverReadyTime p S D v
  if t ≤ R then discoverPrepTraj p S O D v t else S + (v * (t - R)) • O eastVec

private lemma discoverReadyTime_pos {p S : Plane} {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    0 < discoverReadyTime p S D v := by
  unfold discoverReadyTime
  split_ifs <;> exact div_pos (by linarith [dist_nonneg (x := p) (y := S)]) hv

private lemma discoverPrepTraj_zero {p S : Plane} {O : PlaneIsometry} {D v : ℝ} (hv : 0 < v) :
    discoverPrepTraj p S O D v 0 = p := by
  unfold discoverPrepTraj
  dsimp only
  by_cases h : D ≤ dist p S
  · simp [h, div_nonneg dist_nonneg hv.le, segTraj_of_le le_rfl]
  · simp [h, div_nonneg dist_nonneg hv.le, segTraj_of_le le_rfl]

private lemma discoverPrepTraj_at_ready {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    discoverPrepTraj p S O D v (discoverReadyTime p S D v) = S := by
  unfold discoverPrepTraj discoverReadyTime
  dsimp only
  by_cases h : D ≤ dist p S
  · simp only [h, ↓reduceIte]
    have hn : ¬ (dist p S + D) / v ≤ dist p S / v := by
      have : (dist p S + D) / v = dist p S / v + D / v := by ring
      linarith [div_pos hD hv]
    simp [hn]
  · simp only [h, ↓reduceIte]
    have hret : (dist p S + 2 * D) / v = dist p S / v + 2 * D / v := by ring
    have hret2 : dist p S / v + 2 * D / v = dist p S / v + D / v + D / v := by ring
    have hn1 : ¬ dist p S / v + 2 * D / v ≤ dist p S / v := by linarith [div_pos hD hv]
    have hn2 : ¬ dist p S / v + 2 * D / v ≤ dist p S / v + D / v := by linarith [div_pos hD hv]
    rw [hret]
    simp only [hn1, hn2, le_refl, ↓reduceIte]
    have hcoef : D - v * (dist p S / v + 2 * D / v - (dist p S / v + D / v)) = 0 := by
      have hv' : v ≠ 0 := hv.ne'; field_simp; ring
    rw [hcoef]; simp

private lemma discoverPrepTraj_lip {p S : Plane} {O : PlaneIsometry} {D v T : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      dist (discoverPrepTraj p S O D v t) (discoverPrepTraj p S O D v t') ≤ v * |t - t'| := by
  let t_arr := dist p S / v
  have ht_arr_nn : 0 ≤ t_arr := div_nonneg dist_nonneg hv.le
  have hval_arr : segTraj p S 0 t_arr t_arr = S :=
    segTraj_right ht_arr_nn fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  have hu : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
  unfold discoverPrepTraj
  dsimp only
  by_cases h : D ≤ dist p S
  · simp only [h, ↓reduceIte]
    refine dist_le_of_split (c := t_arr) ?_ ?_
    · intro t ht t' ht'
      have ht2 : t ≤ dist p S / v := ht.2
      have ht'2 : t' ≤ dist p S / v := ht'.2
      simp only [ht2, ht'2, ↓reduceIte]
      exact segTraj_lip hv.le ht_arr_nn (by
        have hv' : v ≠ 0 := hv.ne'
        simp only [sub_zero, t_arr]; rw [mul_div_cancel₀ _ hv']) t t'
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_arr T,
          (if s ≤ t_arr then segTraj p S 0 t_arr s else S) = S := by
        intro s hs; split_ifs with ha
        · rw [le_antisymm ha hs.1, hval_arr]
        · rfl
      rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
  · simp only [h, ↓reduceIte]
    let t_out := t_arr + D / v
    let t_ret := t_arr + 2 * D / v
    have h1 : t_arr < t_out := by linarith [div_pos hD hv]
    have h2 : t_out < t_ret := by
      have : t_ret = t_out + D / v := by dsimp only [t_ret, t_out]; ring
      linarith [div_pos hD hv]
    have hval_out : v * (t_out - t_arr) = D := by
      dsimp only [t_out]; have hv' : v ≠ 0 := hv.ne'; field_simp; ring
    have hval_ret : D - v * (t_ret - t_out) = 0 := by
      dsimp only [t_ret, t_out]; have hv' : v ≠ 0 := hv.ne'; field_simp; ring
    refine dist_le_of_split (c := t_arr) ?_
      (dist_le_of_split (c := t_out) ?_ (dist_le_of_split (c := t_ret) ?_ ?_))
    · intro t ht t' ht'
      have ht2 : t ≤ dist p S / v := ht.2
      have ht'2 : t' ≤ dist p S / v := ht'.2
      simp only [ht2, ht'2, ↓reduceIte]
      exact segTraj_lip hv.le ht_arr_nn (by
        have hv' : v ≠ 0 := hv.ne'
        simp only [sub_zero, t_arr]; rw [mul_div_cancel₀ _ hv']) t t'
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_arr t_out,
          (if s ≤ t_arr then segTraj p S 0 t_arr s
           else if s ≤ t_out then S + (v * (s - t_arr)) • O eastVec
           else if s ≤ t_ret then S + (D - v * (s - t_out)) • O eastVec
           else S) = S + (v * (s - t_arr)) • O eastVec := by
        intro s hs; split_ifs with ha ho hr
        · rw [le_antisymm ha hs.1, hval_arr]; simp
        · rfl
        · exact absurd hs.2 ho
        · exact absurd hs.2 ho
      rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu]
      have : v * (t - t_arr) - v * (t' - t_arr) = v * (t - t') := by ring
      rw [this, abs_mul, abs_of_pos hv]
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_out t_ret,
          (if s ≤ t_arr then segTraj p S 0 t_arr s
           else if s ≤ t_out then S + (v * (s - t_arr)) • O eastVec
           else if s ≤ t_ret then S + (D - v * (s - t_out)) • O eastVec
           else S) = S + (D - v * (s - t_out)) • O eastVec := by
        intro s hs; split_ifs with ha ho hr
        · linarith [hs.1]
        · rw [le_antisymm ho hs.1, hval_out]; simp
        · rfl
        · exact absurd hs.2 hr
      rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu]
      have : (D - v * (t - t_out)) - (D - v * (t' - t_out)) = -(v * (t - t')) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hv]
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_ret T,
          (if s ≤ t_arr then segTraj p S 0 t_arr s
           else if s ≤ t_out then S + (v * (s - t_arr)) • O eastVec
           else if s ≤ t_ret then S + (D - v * (s - t_out)) • O eastVec
           else S) = S := by
        intro s hs; split_ifs with ha ho hr
        · linarith [hs.1]
        · linarith [hs.1]
        · rw [le_antisymm hr hs.1, hval_ret]; simp
        · rfl
      rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)

private lemma discoverCarryTraj_lip {p S : Plane} {O : PlaneIsometry} {D v T : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      dist (discoverCarryTraj p S O D v t) (discoverCarryTraj p S O D v t') ≤ v * |t - t'| := by
  let R := discoverReadyTime p S D v
  have hval_R : discoverPrepTraj p S O D v R = S := discoverPrepTraj_at_ready hD hv
  have hu : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
  refine dist_le_of_split (c := R) ?_ ?_
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc 0 R, discoverCarryTraj p S O D v s = discoverPrepTraj p S O D v s := by
      intro s hs
      have hs2 : s ≤ discoverReadyTime p S D v := hs.2
      unfold discoverCarryTraj; simp [hs2]
    rw [heq t ht, heq t' ht']
    exact discoverPrepTraj_lip hD hv t ht t' ht'
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc R T,
        discoverCarryTraj p S O D v s = S + (v * (s - R)) • O eastVec := by
      intro s hs; unfold discoverCarryTraj; dsimp only
      split_ifs with h
      · have hs1 : discoverReadyTime p S D v ≤ s := hs.1
        rw [le_antisymm h hs1]
        have hS : discoverPrepTraj p S O D v (discoverReadyTime p S D v) = S := hval_R
        rw [hS]; simp [R]
      · rfl
    rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu]
    have : v * (t - R) - v * (t' - R) = v * (t - t') := by ring
    rw [this, abs_mul, abs_of_pos hv]

private lemma discoverPrepTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (D v t : ℝ) :
    discoverPrepTraj (S' + Q (p - S)) S' (O.trans Q) D v t =
      S' + Q (discoverPrepTraj p S O D v t - S) := by
  unfold discoverPrepTraj
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  simp only [hd]
  split_ifs
  · simpa using segTraj_transform Q p S S S' 0 (dist p S / v) t
  · simp
  · simpa using segTraj_transform Q p S S S' 0 (dist p S / v) t
  · rw [add_sub_cancel_left, map_smul]; rfl
  · rw [add_sub_cancel_left, map_smul]; rfl
  · simp

private lemma discoverCarryTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (D v t : ℝ) :
    discoverCarryTraj (S' + Q (p - S)) S' (O.trans Q) D v t =
      S' + Q (discoverCarryTraj p S O D v t - S) := by
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  have hR : discoverReadyTime (S' + Q (p - S)) S' D v = discoverReadyTime p S D v := by
    unfold discoverReadyTime; rw [hd]
  unfold discoverCarryTraj
  simp only [hR]
  split_ifs
  · exact discoverPrepTraj_transform Q O p S S' D v t
  · rw [add_sub_cancel_left, map_smul]; rfl

private noncomputable def mkDiscoverCarrier₁Schedule (I : Instance) (O₁ O₂ : PlaneIsometry) :
    DeliverySchedule I :=
  let R₁ := discoverReadyTime I.pos₁ I.source I.radius I.speed₁
  let T := R₁ + I.radius / I.speed₁
  have hR₁_pos : 0 < R₁ := discoverReadyTime_pos I.radius_pos I.speed₁_pos
  have hu : ‖O₁ eastVec‖ = 1 := by rw [O₁.norm_map, norm_eastVec]
  let b : ℝ → Plane := fun t ↦
    if t ≤ R₁ then I.source else I.source + (I.speed₁ * (t - R₁)) • O₁ eastVec
  have hb_lip : ∀ a c : ℝ, dist (b a) (b c) ≤ I.speed₁ * |a - c| := by
    have hmax : ∀ s, b s = I.source + (I.speed₁ * max 0 (s - R₁)) • O₁ eastVec := by
      intro s; dsimp only [b]; split_ifs with h
      · rw [max_eq_left (sub_nonpos.mpr h)]; simp
      · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    intro a c
    rw [hmax a, hmax c, dist_ray_points I.source (O₁ eastVec) hu]
    have h1 : I.speed₁ * max 0 (a - R₁) - I.speed₁ * max 0 (c - R₁) =
        I.speed₁ * (max 0 (a - R₁) - max 0 (c - R₁)) := by ring
    rw [h1, abs_mul, abs_of_pos I.speed₁_pos]
    have hm : |max 0 (a - R₁) - max 0 (c - R₁)| ≤ |(a - R₁) - (c - R₁)| := by
      simpa using abs_max_sub_max_le_max (0 : ℝ) (a - R₁) 0 (c - R₁)
    have hsub : (a - R₁) - (c - R₁) = a - c := by ring
    rw [hsub] at hm
    exact mul_le_mul_of_nonneg_left hm I.speed₁_pos.le
  { time := T
    time_nonneg := by linarith [div_pos I.radius_pos I.speed₁_pos]
    traj₁ := discoverCarryTraj I.pos₁ I.source O₁ I.radius I.speed₁
    traj₂ := discoverPrepTraj I.pos₂ I.source O₂ I.radius I.speed₂
    bomb := b
    traj₁_zero := by
      have h0 : 0 ≤ discoverReadyTime I.pos₁ I.source I.radius I.speed₁ := hR₁_pos.le
      unfold discoverCarryTraj; simp [h0, discoverPrepTraj_zero I.speed₁_pos]
    traj₂_zero := discoverPrepTraj_zero I.speed₂_pos
    bomb_zero := by simp [b, hR₁_pos.le]
    delivered := by
      have hgt : ¬ T ≤ R₁ := not_le.mpr (by linarith [div_pos I.radius_pos I.speed₁_pos])
      dsimp only [b]; simp only [hgt, ↓reduceIte]
      have hcoef : I.speed₁ * (T - R₁) = I.radius := by
        dsimp only [T]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'; field_simp; ring
      rw [hcoef, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos I.radius_pos]
    traj₁_lip := discoverCarryTraj_lip I.radius_pos I.speed₁_pos
    traj₂_lip := discoverPrepTraj_lip I.radius_pos I.speed₂_pos
    bomb_lip_max := fun t _ t' _ ↦
      (hb_lip t t').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    bomb_lip₁_of_no_r₂ := fun a c _ hac _ _ ↦ by
      have h := hb_lip a c; rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
    bomb_lip₂_of_no_r₁ := fun a c _ hac _ hno ↦ by
      rcases eq_or_lt_of_le hac with rfl | hlt
      · simp
      · have hle : c ≤ R₁ := by
          by_contra hgt
          have hc_gt : R₁ < c := lt_of_not_ge hgt
          have hm_mem : (max a R₁ + c) / 2 ∈ Set.Ioo a c :=
            ⟨by linarith [le_max_left a R₁, max_lt hlt hc_gt], by linarith [max_lt hlt hc_gt]⟩
          have hm_gt : R₁ < (max a R₁ + c) / 2 := by
            linarith [le_max_right a R₁, max_lt hlt hc_gt]
          exact hno _ hm_mem (by simp [discoverCarryTraj, b, not_le.mpr hm_gt, R₁])
        dsimp only [b]; simp [hac.trans hle, hle, mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)]
    bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
      rcases eq_or_lt_of_le hac with rfl | hlt
      · rfl
      · have hle : c ≤ R₁ := by
          by_contra hgt
          have hc_gt : R₁ < c := lt_of_not_ge hgt
          have hm_mem : (max a R₁ + c) / 2 ∈ Set.Ioo a c :=
            ⟨by linarith [le_max_left a R₁, max_lt hlt hc_gt], by linarith [max_lt hlt hc_gt]⟩
          have hm_gt : R₁ < (max a R₁ + c) / 2 := by
            linarith [le_max_right a R₁, max_lt hlt hc_gt]
          exact (hno _ hm_mem).1 (by simp [discoverCarryTraj, b, not_le.mpr hm_gt, R₁])
        dsimp only [b]; simp [hac.trans hle, hle] }

/-- Delivery schedule of Algorithm 4
(`alg:online_noaxis_discoverableboundary`, `main.tex:594-608`). -/
public noncomputable def discoverableBoundarySchedule (I : Instance) (O₁ O₂ : PlaneIsometry) :
    DeliverySchedule I :=
  let R₁ := discoverReadyTime I.pos₁ I.source I.radius I.speed₁
  let R₂ := discoverReadyTime I.pos₂ I.source I.radius I.speed₂
  if R₁ < R₂ ∨ (R₁ = R₂ ∧ I.speed₂ ≤ I.speed₁) then
    mkDiscoverCarrier₁Schedule I O₁ O₂
  else
    (mkDiscoverCarrier₁Schedule I.swap O₂ O₁).swap

/-- Exact delivery time of Algorithm 4 (`discoverableBoundarySchedule`). -/
public lemma discoverableBoundarySchedule_time (I : Instance) (O₁ O₂ : PlaneIsometry) :
    (discoverableBoundarySchedule I O₁ O₂).time =
      let R₁ := discoverReadyTime I.pos₁ I.source I.radius I.speed₁
      let R₂ := discoverReadyTime I.pos₂ I.source I.radius I.speed₂
      if R₁ < R₂ ∨ (R₁ = R₂ ∧ I.speed₂ ≤ I.speed₁) then R₁ + I.radius / I.speed₁
      else R₂ + I.radius / I.speed₂ := by
  unfold discoverableBoundarySchedule
  dsimp only
  by_cases h : discoverReadyTime I.pos₁ I.source I.radius I.speed₁ <
      discoverReadyTime I.pos₂ I.source I.radius I.speed₂ ∨
      (discoverReadyTime I.pos₁ I.source I.radius I.speed₁ =
        discoverReadyTime I.pos₂ I.source I.radius I.speed₂ ∧ I.speed₂ ≤ I.speed₁)
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; rw [DeliverySchedule.swap_time]; rfl

private lemma discoverable_traj_inside {p S : Plane} {O : PlaneIsometry} {D v t₀ : ℝ}
    (hD : 0 < D) (hv : 0 < v) (f : ℝ → Plane)
    (hf : f = discoverCarryTraj p S O D v ∨ f = discoverPrepTraj p S O D v)
    (hins : ∀ t ∈ Set.Ico 0 t₀, dist (f t) S < D) :
    ∀ t ∈ Set.Icc 0 t₀,
      O.symm (f t - S) =
        if t ≤ dist p S / v then segTraj (O.symm (p - S)) 0 0 (dist p S / v) t
        else (v * (t - dist p S / v)) • eastVec := by
  rcases le_or_gt t₀ 0 with ht₀_le | ht₀_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm (ht.2.trans ht₀_le) ht.1
    rw [ht0]
    have h0 : f 0 = p := by
      rcases hf with rfl | rfl
      · unfold discoverCarryTraj
        simp [(discoverReadyTime_pos hD hv).le, discoverPrepTraj_zero hv]
      · exact discoverPrepTraj_zero hv
    rw [h0]
    simp [div_nonneg dist_nonneg hv.le, segTraj_of_le le_rfl]
  · have hltD : dist p S < D := by
      have h0 := hins 0 ⟨le_rfl, ht₀_pos⟩
      have hf0 : f 0 = p := by
        rcases hf with rfl | rfl
        · unfold discoverCarryTraj
          simp [(discoverReadyTime_pos hD hv).le, discoverPrepTraj_zero hv]
        · exact discoverPrepTraj_zero hv
      rwa [hf0] at h0
    have hnotD : ¬ D ≤ dist p S := not_le.mpr hltD
    have hR : discoverReadyTime p S D v = dist p S / v + 2 * D / v := by
      unfold discoverReadyTime; simp only [hnotD, ↓reduceIte]; ring
    have ht_out_lt_R : dist p S / v + D / v < discoverReadyTime p S D v := by
      have h2 : dist p S / v + 2 * D / v = dist p S / v + D / v + D / v := by ring
      rw [hR]; linarith [div_pos hD hv]
    have ht₀_le : t₀ ≤ dist p S / v + D / v := by
      by_contra hgt
      have hmem : dist p S / v + D / v ∈ Set.Ico 0 t₀ :=
        ⟨by linarith [div_nonneg (dist_nonneg (x := p) (y := S)) hv.le, div_pos hD hv],
         lt_of_not_ge hgt⟩
      have hdist_out : dist (f (dist p S / v + D / v)) S = D := by
        have hprep :
            f (dist p S / v + D / v) = discoverPrepTraj p S O D v (dist p S / v + D / v) := by
          rcases hf with rfl | rfl
          · unfold discoverCarryTraj; simp [ht_out_lt_R.le]
          · rfl
        rw [hprep]
        unfold discoverPrepTraj; dsimp only
        have hn1 : ¬ dist p S / v + D / v ≤ dist p S / v := by linarith [div_pos hD hv]
        simp only [hnotD, hn1, le_refl, ↓reduceIte]
        have hcoef : v * (dist p S / v + D / v - dist p S / v) = D := by
          have hv' : v ≠ 0 := hv.ne'; field_simp; ring
        rw [hcoef, dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec,
          mul_one, Real.norm_eq_abs, abs_of_pos hD]
      linarith [hins _ hmem]
    intro t ht
    have htle_out : t ≤ dist p S / v + D / v := ht.2.trans ht₀_le
    have htle_R : t ≤ discoverReadyTime p S D v := htle_out.trans ht_out_lt_R.le
    have hprep : f t = discoverPrepTraj p S O D v t := by
      rcases hf with rfl | rfl
      · unfold discoverCarryTraj; simp [htle_R]
      · rfl
    rw [hprep]
    unfold discoverPrepTraj; dsimp only
    simp only [hnotD, ↓reduceIte]
    by_cases ha : t ≤ dist p S / v
    · simp only [ha, ↓reduceIte]
      exact symm_segTraj_to_source O p S _ t
    · simp only [ha, htle_out, ↓reduceIte, add_sub_cancel_left, map_smul, O.symm_apply_apply]

/-- **Algorithm 4 (`alg:online_noaxis_discoverableboundary`, `main.tex:594-608`)** packaged as a
genuine `NoAxisDiscoverableAlg`. -/
public noncomputable def discoverableBoundaryAlg : NoAxisDiscoverableAlg where
  run := discoverableBoundarySchedule
  frame_equivariant := fun I O₁ O₂ Q S' ↦ by
    unfold discoverableBoundarySchedule
    have hd₁ : dist (S' + Q (I.pos₁ - I.source)) S' = I.dist₁ := by
      simp [Instance.dist₁_eq_dist, dist_eq_norm, -map_sub]
    have hd₂ : dist (S' + Q (I.pos₂ - I.source)) S' = I.dist₂ := by
      simp [Instance.dist₂_eq_dist, dist_eq_norm, -map_sub]
    have hR₁ : discoverReadyTime (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ =
        discoverReadyTime I.pos₁ I.source I.radius I.speed₁ := by
      unfold discoverReadyTime; rw [hd₁]; rfl
    have hR₂ : discoverReadyTime (S' + Q (I.pos₂ - I.source)) S' I.radius I.speed₂ =
        discoverReadyTime I.pos₂ I.source I.radius I.speed₂ := by
      unfold discoverReadyTime; rw [hd₂]; rfl
    simp only [Instance.transform_source, Instance.transform_radius, Instance.transform_pos₁,
      Instance.transform_pos₂, Instance.transform_speed₁, Instance.transform_speed₂, hR₁, hR₂]
    by_cases hc : discoverReadyTime I.pos₁ I.source I.radius I.speed₁ <
        discoverReadyTime I.pos₂ I.source I.radius I.speed₂ ∨
        (discoverReadyTime I.pos₁ I.source I.radius I.speed₁ =
          discoverReadyTime I.pos₂ I.source I.radius I.speed₂ ∧ I.speed₂ ≤ I.speed₁)
    · simp only [hc, ↓reduceIte]
      refine ⟨by dsimp only [mkDiscoverCarrier₁Schedule]
                 simp only [Instance.transform_source, Instance.transform_radius,
                   Instance.transform_pos₁, Instance.transform_speed₁, hR₁],
        fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
      · exact discoverCarryTraj_transform Q O₁ I.pos₁ I.source S' I.radius I.speed₁ t
      · exact discoverPrepTraj_transform Q O₂ I.pos₂ I.source S' I.radius I.speed₂ t
      · dsimp only [mkDiscoverCarrier₁Schedule]
        simp only [Instance.transform_source, Instance.transform_radius, Instance.transform_pos₁,
          Instance.transform_speed₁, hR₁]
        split_ifs
        · simp
        · rw [add_sub_cancel_left, map_smul]; rfl
    · simp only [hc, ↓reduceIte]
      refine ⟨by rw [DeliverySchedule.swap_time, DeliverySchedule.swap_time]
                 dsimp only [mkDiscoverCarrier₁Schedule]
                 simp only [Instance.swap_source, Instance.swap_radius, Instance.swap_pos₁,
                   Instance.swap_speed₁, Instance.transform_source, Instance.transform_radius,
                   Instance.transform_pos₂, Instance.transform_speed₂, hR₂],
        fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₁]
        exact discoverPrepTraj_transform Q O₁ I.pos₁ I.source S' I.radius I.speed₁ t
      · rw [DeliverySchedule.swap_traj₂, DeliverySchedule.swap_traj₂]
        exact discoverCarryTraj_transform Q O₂ I.pos₂ I.source S' I.radius I.speed₂ t
      · rw [DeliverySchedule.swap_bomb, DeliverySchedule.swap_bomb]
        dsimp only [mkDiscoverCarrier₁Schedule]
        simp only [Instance.swap_source, Instance.swap_radius, Instance.swap_pos₁,
          Instance.swap_speed₁, Instance.transform_source, Instance.transform_radius,
          Instance.transform_pos₂, Instance.transform_speed₂, hR₂]
        split_ifs
        · simp
        · rw [add_sub_cancel_left, map_smul]; rfl
  local_causal₁_inside := fun I I' O₁ O₂ O₁' O₂' hv₁ hq₁ t₀ _ _ _ hinsI hinsI' _ _ _ t ht ↦ by
    have hd₁ : dist I.pos₁ I.source = dist I'.pos₁ I'.source := by
      have h := congrArg norm hq₁; simpa [dist_eq_norm, -map_sub] using h
    have hf : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry),
        (discoverableBoundarySchedule J P₁ P₂).traj₁ =
          discoverCarryTraj J.pos₁ J.source P₁ J.radius J.speed₁ ∨
        (discoverableBoundarySchedule J P₁ P₂).traj₁ =
          discoverPrepTraj J.pos₁ J.source P₁ J.radius J.speed₁ := by
      intro J P₁ P₂
      unfold discoverableBoundarySchedule; dsimp only
      by_cases h : discoverReadyTime J.pos₁ J.source J.radius J.speed₁ <
          discoverReadyTime J.pos₂ J.source J.radius J.speed₂ ∨
          (discoverReadyTime J.pos₁ J.source J.radius J.speed₁ =
            discoverReadyTime J.pos₂ J.source J.radius J.speed₂ ∧ J.speed₂ ≤ J.speed₁)
      · simp only [h, ↓reduceIte]; exact Or.inl rfl
      · simp only [h, ↓reduceIte]; exact Or.inr (by rw [DeliverySchedule.swap_traj₁]; rfl)
    have hL := discoverable_traj_inside I.radius_pos I.speed₁_pos _ (hf I O₁ O₂) hinsI t ht
    have hR := discoverable_traj_inside I'.radius_pos I'.speed₁_pos _ (hf I' O₁' O₂') hinsI' t ht
    rw [hL, hR, hq₁, hd₁, hv₁]
  local_causal₂_inside := fun I I' O₁ O₂ O₁' O₂' hv₂ hq₂ t₀ _ _ _ hinsI hinsI' _ _ _ t ht ↦ by
    have hd₂ : dist I.pos₂ I.source = dist I'.pos₂ I'.source := by
      have h := congrArg norm hq₂; simpa [dist_eq_norm, -map_sub] using h
    have hf : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry),
        (discoverableBoundarySchedule J P₁ P₂).traj₂ =
          discoverCarryTraj J.pos₂ J.source P₂ J.radius J.speed₂ ∨
        (discoverableBoundarySchedule J P₁ P₂).traj₂ =
          discoverPrepTraj J.pos₂ J.source P₂ J.radius J.speed₂ := by
      intro J P₁ P₂
      unfold discoverableBoundarySchedule; dsimp only
      by_cases h : discoverReadyTime J.pos₁ J.source J.radius J.speed₁ <
          discoverReadyTime J.pos₂ J.source J.radius J.speed₂ ∨
          (discoverReadyTime J.pos₁ J.source J.radius J.speed₁ =
            discoverReadyTime J.pos₂ J.source J.radius J.speed₂ ∧ J.speed₂ ≤ J.speed₁)
      · simp only [h, ↓reduceIte]; exact Or.inr rfl
      · simp only [h, ↓reduceIte]; exact Or.inl (by rw [DeliverySchedule.swap_traj₂]; rfl)
    have hL := discoverable_traj_inside I.radius_pos I.speed₂_pos _ (hf I O₁ O₂) hinsI t ht
    have hR := discoverable_traj_inside I'.radius_pos I'.speed₂_pos _ (hf I' O₁' O₂') hinsI' t ht
    rw [hL, hR, hq₂, hd₂, hv₂]

/-! ### Theorem 4.3 (`main.tex:611-709`): Upper bound `15 / 4` and exact tightness -/

private lemma discoverable_core_c1 {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hx : 0 ≤ x) :
    (if 2 / r < x + 1 then 3 / r else x + 2) ≤ (15 / 4 : ℝ) * (1 + x * (1 - r) / (1 + r)) := by
  have h1r : 0 < 1 + r := by linarith
  split_ifs with hslow
  · have hrx : 2 < r * (x + 1) := by rw [div_lt_iff₀ hr0] at hslow; linarith
    have hden : 0 < 4 * r * (1 + r) := by positivity
    have hr' : r ≠ 0 := hr0.ne'
    have h1r' : 1 + r ≠ 0 := h1r.ne'
    have hL : 3 / r * (4 * r * (1 + r)) = 12 * (1 + r) := by field_simp; ring
    have hR : (15 / 4 : ℝ) * (1 + x * (1 - r) / (1 + r)) * (4 * r * (1 + r)) =
        15 * r * (1 + r + x * (1 - r)) := by field_simp
    have hpoly : 12 * (1 + r) ≤ 15 * r * (1 + r + x * (1 - r)) := by
      have h1 : (2 - r) * (1 - r) ≤ r * x * (1 - r) := by nlinarith
      have hsq : 0 ≤ 15 * (r - 7 / 10) ^ 2 + 33 / 20 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right (by linarith) hden
  · have hrx : r * (x + 1) ≤ 2 := by
      have h := le_of_not_gt hslow; rw [le_div_iff₀ hr0] at h; linarith
    have hden : 0 < 4 * (1 + r) := by positivity
    have h1r' : 1 + r ≠ 0 := h1r.ne'
    have hL : (x + 2) * (4 * (1 + r)) = 4 * (x + 2) * (1 + r) := by ring
    have hR : (15 / 4 : ℝ) * (1 + x * (1 - r) / (1 + r)) * (4 * (1 + r)) =
        15 * (1 + r + x * (1 - r)) := by field_simp
    have hpoly : 4 * (x + 2) * (1 + r) ≤ 15 * (1 + r + x * (1 - r)) := by
      -- `15*(1 + r + x*(1 - r)) - 4*(x + 2)*(1 + r) = 7*(1 + r) + x*(11 - 19*r)`.
      rcases le_or_gt (19 * r) 11 with hlin | hlin
      · nlinarith
      · have hmul : 0 ≤ (7 * (1 + r) + x * (11 - 19 * r)) * r := by
          have h1 : (2 - r) * (11 - 19 * r) ≤ (r * x) * (11 - 19 * r) := by nlinarith
          have hsq : 0 ≤ 26 * (r - 21 / 26) ^ 2 + 131 / 26 := by positivity
          nlinarith
        linarith [nonneg_of_mul_nonneg_left hmul hr0]
    exact le_of_mul_le_mul_right (by linarith) hden

private lemma discoverable_core_c2 {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (if 2 / r < x + 2 then 3 / r else x + 3) ≤ (15 / 4 : ℝ) * (1 + x * (1 - r) / (1 + r)) := by
  have h1r : 0 < 1 + r := by linarith
  split_ifs with hslow
  · have hrx : 2 < r * (x + 2) := by rw [div_lt_iff₀ hr0] at hslow; linarith
    have hr_ge : 2 / 3 ≤ r := by nlinarith
    have hden : 0 < 4 * r * (1 + r) := by positivity
    have hr' : r ≠ 0 := hr0.ne'
    have h1r' : 1 + r ≠ 0 := h1r.ne'
    have hL : 3 / r * (4 * r * (1 + r)) = 12 * (1 + r) := by field_simp; ring
    have hR : (15 / 4 : ℝ) * (1 + x * (1 - r) / (1 + r)) * (4 * r * (1 + r)) =
        15 * r * (1 + r + x * (1 - r)) := by field_simp
    have hpoly : 12 * (1 + r) ≤ 15 * r * (1 + r + x * (1 - r)) := by
      have h1 : (2 - 2 * r) * (1 - r) ≤ r * x * (1 - r) := by nlinarith
      have hfac : 0 ≤ 3 * (3 * r - 2) * (5 * r - 3) := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right (by linarith) hden
  · have hrx : r * (x + 2) ≤ 2 := by
      have h := le_of_not_gt hslow; rw [le_div_iff₀ hr0] at h; linarith
    have hden : 0 < 4 * (1 + r) := by positivity
    have h1r' : 1 + r ≠ 0 := h1r.ne'
    have hL : (x + 3) * (4 * (1 + r)) = 4 * (x + 3) * (1 + r) := by ring
    have hR : (15 / 4 : ℝ) * (1 + x * (1 - r) / (1 + r)) * (4 * (1 + r)) =
        15 * (1 + r + x * (1 - r)) := by field_simp
    have hpoly : 4 * (x + 3) * (1 + r) ≤ 15 * (1 + r + x * (1 - r)) := by
      -- `15*(1 + r + x*(1 - r)) - 4*(x + 3)*(1 + r) = 3*(1 + r) + x*(11 - 19*r)`.
      rcases le_or_gt (19 * r) 11 with hlin | hlin
      · nlinarith
      · rcases le_or_gt r (2 / 3) with hr23 | hr23
        · nlinarith
        · have hmul : 0 ≤ (3 * (1 + r) + x * (11 - 19 * r)) * r := by
            have h1 : (2 - 2 * r) * (11 - 19 * r) ≤ (r * x) * (11 - 19 * r) := by nlinarith
            have hsq : 0 ≤ 41 * (r - 57 / 82) ^ 2 + 359 / 164 := by positivity
            nlinarith
          linarith [nonneg_of_mul_nonneg_left hmul hr0]
    exact le_of_mul_le_mul_right (by linarith) hden

private lemma discoverable_upper_ordered (I : Instance) (O₁ O₂ : PlaneIsometry)
    (h12 : I.speed₁ ≤ I.speed₂) :
    (discoverableBoundaryAlg.run I O₁ O₂).time ≤ (15 / 4 : ℝ) * offlineOptTime I := by
  change (discoverableBoundarySchedule I O₁ O₂).time ≤ (15 / 4 : ℝ) * offlineOptTime I
  rw [discoverableBoundarySchedule_time, offlineOptTime_of_le h12]
  dsimp only
  let R₁ := discoverReadyTime I.pos₁ I.source I.radius I.speed₁
  let R₂ := discoverReadyTime I.pos₂ I.source I.radius I.speed₂
  have hopt_pos : 0 < optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius :=
    optTimeOrdered_pos I.dist₁_nonneg I.dist₂_nonneg I.speed₁_pos I.speed₂_pos h12 I.radius_pos
  -- Note `time ≤ R₁ + D/v₁` when `R₁ < R₂` and `time ≤ R₂ + D/v₂` when `R₂ ≤ R₁`!
  have htime_eq : (if R₁ < R₂ ∨ (R₁ = R₂ ∧ I.speed₂ ≤ I.speed₁) then R₁ + I.radius / I.speed₁
      else R₂ + I.radius / I.speed₂) =
      if R₁ < R₂ then R₁ + I.radius / I.speed₁ else R₂ + I.radius / I.speed₂ := by
    split_ifs with h1 h2 h2
    · rfl
    · rcases h1 with hlt | ⟨heq, h21⟩
      · exact absurd hlt h2
      · rw [heq, le_antisymm h12 h21]
    · exact absurd (Or.inl h2) h1
    · rfl
  rw [htime_eq]
  -- Case 1: Fast robot arrives at `S` first (`d₂ / v₂ ≤ d₁ / v₁`): `T_opt = (d₂ + D) / v₂`.
  by_cases hfast : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁
  · rw [optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfast]
    have hopt_nn : 0 ≤ (I.dist₂ + I.radius) / I.speed₂ :=
      div_nonneg (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos.le
    have hR₂_le : R₂ ≤ (I.dist₂ + 2 * I.radius) / I.speed₂ := by
      dsimp only [R₂, Instance.dist₂_eq_dist]; unfold discoverReadyTime
      split_ifs
      · exact div_le_div_of_nonneg_right (by linarith [I.radius_pos]) I.speed₂_pos.le
      · exact le_rfl
    split_ifs with hslow_win
    · -- Only possible if `R₁ < R₂`, so `D ≤ d₁` and `d₂ < D`!
      have hD_le_d₁ : I.radius ≤ I.dist₁ := by
        by_contra hlt
        have hR₁ : R₁ = (I.dist₁ + 2 * I.radius) / I.speed₁ := by
          dsimp only [R₁, Instance.dist₁_eq_dist] at hlt ⊢; unfold discoverReadyTime; simp [hlt]
        have hge : (I.dist₂ + 2 * I.radius) / I.speed₂ ≤ R₁ := by
          rw [hR₁]
          have h1' : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ := hfast
          have h2' : 2 * I.radius / I.speed₂ ≤ 2 * I.radius / I.speed₁ :=
            div_le_div_of_nonneg_left (by linarith [I.radius_pos]) I.speed₁_pos h12
          have e1 :
              (I.dist₂ + 2 * I.radius) / I.speed₂ = I.dist₂ / I.speed₂ + 2 * I.radius / I.speed₂ :=
            by ring
          have e2 :
              (I.dist₁ + 2 * I.radius) / I.speed₁ = I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁ :=
            by ring
          linarith
        linarith
      have hR₁ : R₁ = (I.dist₁ + I.radius) / I.speed₁ := by
        dsimp only [R₁]; rw [Instance.dist₁_eq_dist] at hD_le_d₁ ⊢
        unfold discoverReadyTime; simp [hD_le_d₁]
      have hle3 : R₁ + I.radius / I.speed₁ ≤ 3 * ((I.dist₂ + I.radius) / I.speed₂) := by
        -- Since `D ≤ d₁`, `R₁ + D/v₁ ≤ (3/2) * R₁ < (3/2) * R₂ ≤ 3 * (d₂ + D)/v₂`.
        have h1' : R₁ + I.radius / I.speed₁ ≤ (3 / 2 : ℝ) * R₁ := by
          rw [hR₁]
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hsub : (3 / 2 : ℝ) * ((I.dist₁ + I.radius) / I.speed₁) -
              ((I.dist₁ + I.radius) / I.speed₁ + I.radius / I.speed₁) =
              (I.dist₁ - I.radius) / (2 * I.speed₁) := by field_simp; ring
          have : 0 ≤ (I.dist₁ - I.radius) / (2 * I.speed₁) :=
            div_nonneg (by linarith) (by linarith [I.speed₁_pos])
          linarith
        have h2' : R₂ ≤ 2 * ((I.dist₂ + I.radius) / I.speed₂) := by
          have : (I.dist₂ + 2 * I.radius) / I.speed₂ ≤ 2 * ((I.dist₂ + I.radius) / I.speed₂) := by
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            have hsub : 2 * ((I.dist₂ + I.radius) / I.speed₂) -
                (I.dist₂ + 2 * I.radius) / I.speed₂ = I.dist₂ / I.speed₂ := by field_simp; ring
            linarith [div_nonneg I.dist₂_nonneg I.speed₂_pos.le]
          linarith
        linarith
      nlinarith
    · have hle3 : R₂ + I.radius / I.speed₂ ≤ 3 * ((I.dist₂ + I.radius) / I.speed₂) := by
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hsub : 3 * ((I.dist₂ + I.radius) / I.speed₂) -
            ((I.dist₂ + 2 * I.radius) / I.speed₂ + I.radius / I.speed₂) =
            2 * I.dist₂ / I.speed₂ := by field_simp; ring
        have : 0 ≤ 2 * I.dist₂ / I.speed₂ :=
          div_nonneg (by linarith [I.dist₂_nonneg]) I.speed₂_pos.le
        linarith
      nlinarith
  · -- Case 2: Slow robot arrives first (`d₁ / v₁ < d₂ / v₂`).
    have hslow : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ := le_of_not_ge hfast
    -- Subcase 2A: `D ≤ d₁`! Then `R₁ = (d₁ + D)/v₁`, and `d₁/v₁ ≤ T_opt`!
    by_cases hD1 : I.radius ≤ I.dist₁
    · have hR₁ : R₁ = (I.dist₁ + I.radius) / I.speed₁ := by
        dsimp only [R₁, Instance.dist₁_eq_dist] at hD1 ⊢; unfold discoverReadyTime; simp [hD1]
      have hd₁_le_opt :
          I.dist₁ / I.speed₁ ≤ optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius := by
        rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
        have hd₂'_nn : 0 ≤ I.dist₂ - I.speed₂ / I.speed₁ * I.dist₁ := by
          have h := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hslow
          have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
          linarith
        linarith [optTimeOrdered_pos le_rfl hd₂'_nn I.speed₁_pos I.speed₂_pos h12 I.radius_pos]
      have htime_le : (if R₁ < R₂ then R₁ + I.radius / I.speed₁ else R₂ + I.radius / I.speed₂) ≤
          R₁ + I.radius / I.speed₁ := by
        split_ifs with h
        · exact le_rfl
        · have hR21 : R₂ ≤ R₁ := le_of_not_gt h
          have hD : I.radius / I.speed₂ ≤ I.radius / I.speed₁ :=
            div_le_div_of_nonneg_left I.radius_pos.le I.speed₁_pos h12
          linarith
      have hle3 : R₁ + I.radius / I.speed₁ ≤ 3 * (I.dist₁ / I.speed₁) := by
        rw [hR₁]
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hsub : 3 * (I.dist₁ / I.speed₁) -
            ((I.dist₁ + I.radius) / I.speed₁ + I.radius / I.speed₁) =
            2 * (I.dist₁ - I.radius) / I.speed₁ := by field_simp; ring
        have : 0 ≤ 2 * (I.dist₁ - I.radius) / I.speed₁ :=
          div_nonneg (by linarith) I.speed₁_pos.le
        linarith
      nlinarith
    · -- Subcase 2B: `d₁ < D` and `d₁/v₁ ≤ d₂/v₂`: shift by `d₁/v₁`!
      have hR₁ : R₁ = (I.dist₁ + 2 * I.radius) / I.speed₁ := by
        dsimp only [R₁, Instance.dist₁_eq_dist] at hD1 ⊢; unfold discoverReadyTime; simp [hD1]
      by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
      · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
        have hopt_nn : 0 ≤ (I.dist₁ + I.radius) / I.speed₁ :=
          div_nonneg (by linarith [I.dist₁_nonneg, I.radius_pos]) I.speed₁_pos.le
        have htime_le : (if R₁ < R₂ then R₁ + I.radius / I.speed₁ else R₂ + I.radius / I.speed₂) ≤
            R₁ + I.radius / I.speed₁ := by
          split_ifs with h
          · exact le_rfl
          · have hD : I.radius / I.speed₂ ≤ I.radius / I.speed₁ :=
              div_le_div_of_nonneg_left I.radius_pos.le I.speed₁_pos h12
            linarith [le_of_not_gt h]
        have hle3 : R₁ + I.radius / I.speed₁ ≤ 3 * ((I.dist₁ + I.radius) / I.speed₁) := by
          rw [hR₁]
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hsub : 3 * ((I.dist₁ + I.radius) / I.speed₁) -
              ((I.dist₁ + 2 * I.radius) / I.speed₁ + I.radius / I.speed₁) =
              2 * I.dist₁ / I.speed₁ := by field_simp; ring
          have : 0 ≤ 2 * I.dist₁ / I.speed₁ :=
            div_nonneg (by linarith [I.dist₁_nonneg]) I.speed₁_pos.le
          linarith
        nlinarith
      · rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
        let d₂' := I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁
        have hd₂'_nn : 0 ≤ d₂' := by
          have h := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hslow
          have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
          linarith
        have hmeet' : I.speed₁ * d₂' - I.speed₂ * 0 ≤ I.radius * (I.speed₁ + I.speed₂) := by
          have hlt := lt_of_not_ge hfar
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have : I.speed₁ * d₂' = I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ := by
            dsimp only [d₂']; field_simp
          linarith
        rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
          (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet']
        let r : ℝ := I.speed₁ / I.speed₂
        let x : ℝ := d₂' / I.radius
        have hr0 : 0 < r := div_pos I.speed₁_pos I.speed₂_pos
        have hr1 : r ≤ 1 := (div_le_one I.speed₂_pos).mpr h12
        have hx0 : 0 ≤ x := div_nonneg hd₂'_nn I.radius_pos.le
        have hscale : 0 < I.radius / I.speed₂ := div_pos I.radius_pos I.speed₂_pos
        have hR₁_sh : R₁ = I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁ := by
          rw [hR₁]; ring
        have hrhs_eq : (I.radius / I.speed₂) * (1 + x * (1 - r) / (1 + r)) =
            (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) := by
          dsimp only [r, x]
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hv21 : I.speed₂ + I.speed₁ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hD : I.radius ≠ 0 := I.radius_pos.ne'
          have h1r' : 1 + I.speed₁ / I.speed₂ ≠ 0 := by positivity
          field_simp; ring
        have ht₁_nn : 0 ≤ I.dist₁ / I.speed₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
        by_cases hD2 : I.radius ≤ I.dist₂
        · -- `D ≤ d₂`, so `R₂ = t₁ + (d₂' + D) / v₂`.
          have hR₂_sh : R₂ = I.dist₁ / I.speed₁ + (d₂' + I.radius) / I.speed₂ := by
            dsimp only [R₂, d₂', Instance.dist₂_eq_dist] at hD2 ⊢
            unfold discoverReadyTime; simp only [hD2, ↓reduceIte]
            have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            field_simp; ring
          have hcmp : (R₁ < R₂) ↔ (2 / r < x + 1) := by
            rw [hR₁_sh, hR₂_sh, add_lt_add_iff_left]
            have h1' : 2 * I.radius / I.speed₁ = (I.radius / I.speed₂) * (2 / r) := by
              dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
              have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp
            have h2' : (d₂' + I.radius) / I.speed₂ = (I.radius / I.speed₂) * (x + 1) := by
              dsimp only [x]; have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
              have hD : I.radius ≠ 0 := I.radius_pos.ne'; field_simp
            rw [h1', h2', mul_lt_mul_iff_right₀ hscale]
          have hcore := mul_le_mul_of_nonneg_left (discoverable_core_c1 hr0 hr1 hx0) hscale.le
          rw [mul_left_comm, hrhs_eq] at hcore
          have hlhs : (if R₁ < R₂ then R₁ + I.radius / I.speed₁ else R₂ + I.radius / I.speed₂) =
              I.dist₁ / I.speed₁ +
                (I.radius / I.speed₂) * (if 2 / r < x + 1 then 3 / r else x + 2) := by
            by_cases h : R₁ < R₂
            · have h' : 2 / r < x + 1 := hcmp.mp h
              simp only [h, h', ↓reduceIte]
              rw [hR₁_sh]
              dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
              have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp; ring
            · have h' : ¬ 2 / r < x + 1 := mt hcmp.mpr h
              simp only [h, h', ↓reduceIte]
              rw [hR₂_sh]
              dsimp only [x]; have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
              have hD : I.radius ≠ 0 := I.radius_pos.ne'; field_simp; ring
          rw [hlhs]; linarith
        · -- `d₂ < D`, so `d₂' ≤ d₂ < D`, hence `x ≤ 1`!
          have hx1 : x ≤ 1 := by
            dsimp only [x, d₂']
            rw [div_le_one I.radius_pos]
            have : 0 ≤ I.speed₂ / I.speed₁ * I.dist₁ := by
              exact mul_nonneg (div_nonneg I.speed₂_pos.le I.speed₁_pos.le) I.dist₁_nonneg
            linarith [lt_of_not_ge hD2]
          have hR₂_sh : R₂ = I.dist₁ / I.speed₁ + (d₂' + 2 * I.radius) / I.speed₂ := by
            dsimp only [R₂, d₂', Instance.dist₂_eq_dist] at hD2 ⊢
            unfold discoverReadyTime; simp only [hD2, ↓reduceIte]
            have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            field_simp; ring
          have hcmp : (R₁ < R₂) ↔ (2 / r < x + 2) := by
            rw [hR₁_sh, hR₂_sh, add_lt_add_iff_left]
            have h1' : 2 * I.radius / I.speed₁ = (I.radius / I.speed₂) * (2 / r) := by
              dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
              have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp
            have h2' : (d₂' + 2 * I.radius) / I.speed₂ = (I.radius / I.speed₂) * (x + 2) := by
              dsimp only [x]; have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
              have hD : I.radius ≠ 0 := I.radius_pos.ne'; field_simp
            rw [h1', h2', mul_lt_mul_iff_right₀ hscale]
          have hcore := mul_le_mul_of_nonneg_left (discoverable_core_c2 hr0 hr1 hx0 hx1) hscale.le
          rw [mul_left_comm, hrhs_eq] at hcore
          have hlhs : (if R₁ < R₂ then R₁ + I.radius / I.speed₁ else R₂ + I.radius / I.speed₂) =
              I.dist₁ / I.speed₁ +
                (I.radius / I.speed₂) * (if 2 / r < x + 2 then 3 / r else x + 3) := by
            by_cases h : R₁ < R₂
            · have h' : 2 / r < x + 2 := hcmp.mp h
              simp only [h, h', ↓reduceIte]
              rw [hR₁_sh]
              dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
              have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp; ring
            · have h' : ¬ 2 / r < x + 2 := mt hcmp.mpr h
              simp only [h, h', ↓reduceIte]
              rw [hR₂_sh]
              dsimp only [x]; have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
              have hD : I.radius ≠ 0 := I.radius_pos.ne'; field_simp; ring
          rw [hlhs]; linarith

private lemma discoverableSchedule_swap (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hneq : I.speed₁ ≠ I.speed₂) :
    (discoverableBoundarySchedule I O₁ O₂).time =
      (discoverableBoundarySchedule I.swap O₂ O₁).time := by
  rw [discoverableBoundarySchedule_time, discoverableBoundarySchedule_time]
  let R₁ := discoverReadyTime I.pos₁ I.source I.radius I.speed₁
  let R₂ := discoverReadyTime I.pos₂ I.source I.radius I.speed₂
  change (if R₁ < R₂ ∨ (R₁ = R₂ ∧ I.speed₂ ≤ I.speed₁) then R₁ + I.radius / I.speed₁
      else R₂ + I.radius / I.speed₂) =
    if R₂ < R₁ ∨ (R₂ = R₁ ∧ I.speed₁ ≤ I.speed₂) then R₂ + I.radius / I.speed₂
      else R₁ + I.radius / I.speed₁
  rcases lt_trichotomy R₁ R₂ with hlt | heq | hgt
  · have hn : ¬ (R₂ < R₁ ∨ (R₂ = R₁ ∧ I.speed₁ ≤ I.speed₂)) := by
      rintro (h | ⟨h, _⟩) <;> linarith
    simp [hlt, hn]
  · rw [heq]
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · have h21 : ¬ I.speed₁ ≤ I.speed₂ := not_le.mpr (lt_of_le_of_ne h12 hneq.symm)
      simp [h12, h21]
    · have h21 : I.speed₁ ≤ I.speed₂ := le_of_not_ge h12
      simp [h12, h21]
  · have hn : ¬ (R₁ < R₂ ∨ (R₁ = R₂ ∧ I.speed₂ ≤ I.speed₁)) := by
      rintro (h | ⟨h, _⟩) <;> linarith
    simp [hgt, hn]

/-- **Theorem 4.3 (Upper Bound, `main.tex:611-709`)**:
Algorithm 4 (`discoverableBoundaryAlg`) has competitive ratio at most `15 / 4`. -/
public theorem theorem_discoverable_upper :
    discoverableBoundaryAlg.HasCompetitiveRatio (15 / 4 : ℝ) := by
  intro I O₁ O₂
  by_cases h12 : I.speed₁ ≤ I.speed₂
  · exact discoverable_upper_ordered I O₁ O₂ h12
  · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h12
    have hneq : I.speed₁ ≠ I.speed₂ := ne_of_gt (lt_of_not_ge h12)
    have htime : (discoverableBoundaryAlg.run I O₁ O₂).time =
        (discoverableBoundaryAlg.run I.swap O₂ O₁).time :=
      discoverableSchedule_swap I O₁ O₂ hneq
    rw [htime, ← offlineOptTime_swap I]
    exact discoverable_upper_ordered I.swap O₂ O₁ h21

/-- **Theorem 4.3 (Exact Tightness, `main.tex:615-627`)**:
Algorithm 4's competitive ratio approaches `15 / 4` arbitrarily closely (witnessed by
`D = 1, d₁ = 0, v₁ = 2 / (3 - 2δ), d₂ = 1 - δ, v₂ = 1` as `δ → 0⁺`). -/
public theorem theorem_discoverable_tight :
    ∀ ε > 0, ∃ (I : Instance) (O₁ O₂ : PlaneIsometry),
      (15 / 4 - ε) * offlineOptTime I < (discoverableBoundaryAlg.run I O₁ O₂).time := by
  intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 10 := min_le_right _ _
  let v₁ : ℝ := 2 / (3 - 2 * δ)
  have hv₁_pos : 0 < v₁ := div_pos two_pos (by linarith)
  have hv₁_le : v₁ ≤ 1 := by dsimp only [v₁]; rw [div_le_one (by linarith)]; linarith
  let I : Instance :=
    { source := 0
      radius := 1
      radius_pos := zero_lt_one
      pos₁ := 0
      pos₂ := (1 - δ) • eastVec
      speed₁ := v₁
      speed₂ := 1
      speed₁_pos := hv₁_pos
      speed₂_pos := zero_lt_one }
  refine ⟨I, LinearIsometryEquiv.refl ℝ Plane, LinearIsometryEquiv.refl ℝ Plane, ?_⟩
  have hd₁ : I.dist₁ = 0 := by simp [I, Instance.dist₁_eq_dist]
  have hd₂ : I.dist₂ = 1 - δ := by
    simp [I, Instance.dist₂_eq_dist, norm_smul, norm_eastVec, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - δ)]
  have hR₁ : discoverReadyTime I.pos₁ I.source I.radius I.speed₁ = 3 - 2 * δ := by
    unfold discoverReadyTime
    have h0 : dist I.pos₁ I.source = 0 := hd₁
    rw [h0]; dsimp only [I, v₁]
    have hn : ¬ (1 : ℝ) ≤ 0 := by norm_num
    simp only [hn, ↓reduceIte]
    have hne : 3 - 2 * δ ≠ 0 := by linarith
    field_simp; ring
  have hR₂ : discoverReadyTime I.pos₂ I.source I.radius I.speed₂ = 3 - δ := by
    unfold discoverReadyTime
    have h2 : dist I.pos₂ I.source = 1 - δ := hd₂
    rw [h2]; dsimp only [I]
    have hn : ¬ (1 : ℝ) ≤ 1 - δ := by linarith
    simp only [hn, ↓reduceIte]; ring
  have htime : (discoverableBoundaryAlg.run I (LinearIsometryEquiv.refl ℝ Plane)
      (LinearIsometryEquiv.refl ℝ Plane)).time = 3 * (3 - 2 * δ) / 2 := by
    change (discoverableBoundarySchedule I _ _).time = _
    rw [discoverableBoundarySchedule_time]
    dsimp only
    rw [hR₁, hR₂]
    have hlt : 3 - 2 * δ < 3 - δ := by linarith
    simp only [hlt, true_or, ↓reduceIte]
    dsimp only [I, v₁]
    have hne : 3 - 2 * δ ≠ 0 := by linarith
    field_simp; ring
  have hopt_le : offlineOptTime I ≤ δ + 2 * (1 - δ) / (v₁ + 1) := by
    rw [offlineOptTime_of_le hv₁_le, hd₁, hd₂]
    have h := optTimeOrdered_le_third 0 (1 - δ) v₁ 1 1
    simp only [zero_add, div_one, sub_sub_cancel] at h
    exact h
  have hopt_val : δ + 2 * (1 - δ) / (v₁ + 1) = (6 - 5 * δ + 2 * δ ^ 2) / (5 - 2 * δ) := by
    dsimp only [v₁]
    have h1 : 3 - 2 * δ ≠ 0 := by linarith
    have h2 : 5 - 2 * δ ≠ 0 := by linarith
    have h3 : 2 / (3 - 2 * δ) + 1 = (5 - 2 * δ) / (3 - 2 * δ) := by field_simp; ring
    rw [h3, div_div_eq_mul_div, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
    ring
  rw [htime]
  have hopt_pos := offlineOptTime_pos I
  rcases le_or_gt (15 / 4 - ε) 0 with hnp | hpos
  · have : 0 < 3 * (3 - 2 * δ) / 2 := by linarith
    nlinarith
  · have h1 : (15 / 4 - ε) * offlineOptTime I ≤
        (15 / 4 - ε) * ((6 - 5 * δ + 2 * δ ^ 2) / (5 - 2 * δ)) := by
      rw [← hopt_val]; exact mul_le_mul_of_nonneg_left hopt_le hpos.le
    have h2 : (15 / 4 - ε) * ((6 - 5 * δ + 2 * δ ^ 2) / (5 - 2 * δ)) < 3 * (3 - 2 * δ) / 2 := by
      have hden : 0 < 5 - 2 * δ := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith

/-! ### Obstruction witness for Case 2 of omitted Theorem 4.2 (`main.tex:580-583`) -/

/-- **Obstruction witness for Case 2 of Theorem 4.2 (`main.tex:580-583`)**:
On the explicit instance `D = 1, d₁ = 0, v₁ = 1, d₂ = 1 / 2, v₂ = 9 / 2` from `main.tex:582`
(where `r₁` leaves `S` immediately with the bomb along `O₁ eastVec`), a boundary-independent
cone-tracking logarithmic spiral by `r₂` catches `r₁` and delivers the bomb in time strictly less
than `3 * offlineOptTime I` uniformly for EVERY pair of disoriented local frames `O₁, O₂ : O(2)`.
This witnesses why Case 2 of Theorem 4.2 depends essentially on refuted Lemma 4.1. -/
public theorem discoverable_case2_witness_beaten :
    let I : Instance :=
      { source := 0
        radius := 1
        radius_pos := zero_lt_one
        pos₁ := 0
        pos₂ := (1 / 2 : ℝ) • eastVec
        speed₁ := 1
        speed₂ := 9 / 2
        speed₁_pos := zero_lt_one
        speed₂_pos := by norm_num }
    ∀ (O₁ O₂ : PlaneIsometry),
      ∃ S : DeliverySchedule I,
        S.time < 3 * offlineOptTime I ∧
        (∀ t ∈ Set.Icc 0 (1 : ℝ), (∀ s ∈ Set.Ico 0 t, S.traj₁ s ≠ S.traj₂ s) →
          S.traj₁ t = t • O₁ eastVec) ∧
        (∀ t ∈ Set.Icc (1 / 9 : ℝ) (1 / 7), (∀ s ∈ Set.Ico 0 t, S.traj₁ s ≠ S.traj₂ s) →
          S.traj₂ t = ((9 / 2 : ℝ) * (t - 1 / 9)) • O₂ eastVec) := by
  intro I O₁ O₂
  have hd₁ : I.dist₁ = 0 := by simp [I, Instance.dist₁_eq_dist]
  have hd₂ : I.dist₂ = 1 / 2 := by simp [I, Instance.dist₂_eq_dist, norm_smul]
  -- Exact optimal offline time: `29 / 99`, so `3 * T_opt = 29 / 33`.
  have hopt : offlineOptTime I = 29 / 99 := by
    rw [offlineOptTime_of_le (by dsimp only [I]; norm_num),
      optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos (by dsimp only [I]; norm_num)]
    · rw [hd₁, hd₂]; dsimp only [I]; norm_num
    · rw [hd₁, hd₂]; dsimp only [I]; norm_num
    · rw [hd₁, hd₂]; dsimp only [I]; norm_num
  -- Pre-collision trajectories: `r₁` walks along `O₁ eastVec` at speed `1`; `r₂` goes to `0` by
  -- `t = 1/9`, radially out to cone `r = t` at `t_cone = 1/7`, then spirals `2π` on `r = t`.
  let f₁ : ℝ → Plane := fun t ↦ t • O₁ eastVec
  let t_end : ℝ := spiralEndTime 1 (9 / 2) 0 (1 / 7)
  have hte_gt : (1 / 7 : ℝ) < t_end := spiralEndTime_gt zero_lt_one (by norm_num) (by norm_num)
  -- Bound `exp(2π / √((9/2)^2 - 1)) < 45 / 10`, so `t_end < 65 / 100`.
  have hte_lt : t_end < 65 / 100 := by
    dsimp only [t_end]
    rw [spiralEndTime_eq]
    have hsq : (877 / 200 : ℝ) < Real.sqrt ((9 / 2 : ℝ) ^ 2 - 1 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq_pos : 0 < Real.sqrt ((9 / 2 : ℝ) ^ 2 - 1 ^ 2) := lt_trans (by norm_num) hsq
    have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    have hx : 2 * Real.pi * 1 / Real.sqrt ((9 / 2 : ℝ) ^ 2 - 1 ^ 2) < 1 + 2 * (217 / 1000 : ℝ) := by
      have h1 : 2 * Real.pi * 1 / Real.sqrt ((9 / 2 : ℝ) ^ 2 - 1 ^ 2) <
          2 * (31416 / 10000) / (877 / 200) := by
        rw [div_lt_div_iff₀ hsq_pos (by norm_num)]
        nlinarith [Real.pi_pos]
      linarith [show (2 : ℝ) * (31416 / 10000) / (877 / 200) < 1 + 2 * (217 / 1000) by norm_num]
    have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsplit : Real.exp (1 + 2 * (217 / 1000 : ℝ)) =
        Real.exp 1 * (Real.exp (217 / 1000)) ^ 2 := by
      rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (217 / 1000 : ℝ) ≤ (1 - 217 / 1000 : ℝ)⁻¹ := by
      have h1 : (1 - 217 / 1000 : ℝ) ≤ (Real.exp (217 / 1000))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(217 / 1000 : ℝ))]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 217 / 1000) h1
    have h2sq : (Real.exp (217 / 1000 : ℝ)) ^ 2 ≤ ((1 - 217 / 1000 : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 2
    have hexp_lt :
        Real.exp (2 * Real.pi * 1 / Real.sqrt ((9 / 2 : ℝ) ^ 2 - 1 ^ 2)) < 45 / 10 := by
      have h3 := Real.exp_lt_exp.mpr hx
      rw [hsplit] at h3
      have h4 : Real.exp 1 * (Real.exp (217 / 1000)) ^ 2 ≤
          (27183 / 10000 : ℝ) * ((1 - 217 / 1000 : ℝ)⁻¹) ^ 2 :=
        mul_le_mul he1.le h2sq (by positivity) (by norm_num)
      linarith [show (27183 / 10000 : ℝ) * ((1 - 217 / 1000 : ℝ)⁻¹) ^ 2 < 45 / 10 by norm_num]
    linarith
  let f₂ : ℝ → Plane := fun t ↦
    if t ≤ 1 / 9 then segTraj I.pos₂ 0 0 (1 / 9) t
    else if t ≤ 1 / 7 then ((9 / 2 : ℝ) * (t - 1 / 9)) • O₂ eastVec
    else if t ≤ t_end then O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t)
    else O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t_end)
  have hf₁_lip : ∀ t ∈ Set.Icc 0 (1 : ℝ), ∀ t' ∈ Set.Icc 0 (1 : ℝ),
      dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'| := by
    intro t _ t' _
    have hu : ‖O₁ eastVec‖ = 1 := by rw [O₁.norm_map, norm_eastVec]
    have h := dist_ray_points 0 (O₁ eastVec) hu t t'
    simpa [f₁, I] using h.le
  have hf₂_lip : ∀ t ∈ Set.Icc 0 (1 : ℝ), ∀ t' ∈ Set.Icc 0 (1 : ℝ),
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'| := by
    have hu : ‖O₂ eastVec‖ = 1 := by rw [O₂.norm_map, norm_eastVec]
    have hval1 : segTraj I.pos₂ 0 0 (1 / 9) (1 / 9) = 0 := segTraj_of_ge (by norm_num) le_rfl
    have hval2 : ((9 / 2 : ℝ) * (1 / 7 - 1 / 9)) • O₂ eastVec =
        O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 (1 / 7)) := by
      rw [spiralTraj_start (by norm_num), map_smul]; norm_num
    refine dist_le_of_split (c := 1 / 9) ?_
      (dist_le_of_split (c := 1 / 7) ?_ (dist_le_of_split (c := t_end) ?_ ?_))
    · intro t ht t' ht'
      simp only [f₂, ht.2, ht'.2, ↓reduceIte]
      have hd₂' : dist I.pos₂ 0 = 1 / 2 := hd₂
      exact segTraj_lip (by norm_num) (by norm_num) (by rw [hd₂']; dsimp only [I]; norm_num) t t'
    · intro t ht t' ht'
      have heq :
          ∀ s ∈ Set.Icc (1 / 9 : ℝ) (1 / 7), f₂ s = ((9 / 2 : ℝ) * (s - 1 / 9)) • O₂ eastVec := by
        intro s hs; dsimp only [f₂]; split_ifs with h1 h2 h3
        · rw [le_antisymm h1 hs.1, hval1]; simp
        · rfl
        · exact absurd hs.2 h2
        · exact absurd hs.2 h2
      rw [heq t ht, heq t' ht']
      have h := dist_ray_points 0 (O₂ eastVec) hu ((9 / 2) * (t - 1 / 9)) ((9 / 2) * (t' - 1 / 9))
      have hsub : (9 / 2 : ℝ) * (t - 1 / 9) - (9 / 2) * (t' - 1 / 9) = (9 / 2) * (t - t') := by
        ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2)] at h
      simpa [I] using h.le
    · intro t ht t' ht'
      have heq :
          ∀ s ∈ Set.Icc (1 / 7 : ℝ) t_end, f₂ s = O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 s) := by
        intro s hs; dsimp only [f₂]; split_ifs with h1 h2 h3
        · linarith [hs.1]
        · rw [le_antisymm h2 hs.1, hval2]
        · rfl
        · exact absurd hs.2 h3
      rw [heq t ht, heq t' ht']
      have hd : dist (O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t))
          (O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t')) =
          dist (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t) (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t') := by
        simp [dist_eq_norm, ← map_sub]
      rw [hd]
      exact spiralTraj_lip zero_lt_one (by norm_num) (by norm_num) (by norm_num) t ht t' ht'
    · intro t ht t' ht'
      have heq :
          ∀ s ∈ Set.Icc t_end (1 : ℝ), f₂ s = O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t_end) := by
        intro s hs; dsimp only [f₂]; split_ifs with h1 h2 h3
        · linarith [hs.1]
        · linarith [hs.1]
        · rw [le_antisymm h3 hs.1]
        · rfl
      rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg I.speed₂_pos.le (abs_nonneg _)
  let S := mkRelaySchedule I O₁ O₂ 1 0 le_rfl zero_le_one f₁ f₂
    (by simp [f₁, I]) (by simp [f₂, segTraj_of_le le_rfl]) hf₁_lip hf₂_lip
    (by simp [f₁, I]) (by simp [f₁, I, O₁.norm_map, norm_eastVec])
  refine ⟨S, ?_, ?_, ?_⟩
  · obtain ⟨t_s, hts_mem, hts_eq⟩ :=
      exists_spiral_collision (u := 1) (v := 9 / 2) (t_base := 0) (t_hit := 1 / 7) (φ₀ := 0)
        zero_lt_one (by norm_num) (by norm_num) O₁ O₂
    have hcol_ts : f₁ t_s = f₂ t_s := by
      have h1 : f₁ t_s = O₁ ((1 * (t_s - 0)) • eastVec) := by simp [f₁, map_smul]
      have h2 : f₂ t_s = O₂ (spiralTraj 1 (9 / 2) 0 (1 / 7) 0 t_s) := by
        dsimp only [f₂]
        have hn1 : ¬ t_s ≤ 1 / 9 := by linarith [hts_mem.1]
        simp only [hn1, ↓reduceIte]
        by_cases h2 : t_s ≤ 1 / 7
        · have heq : t_s = 1 / 7 := le_antisymm h2 hts_mem.1
          simp only [h2, ↓reduceIte]
          rw [heq, spiralTraj_start (by norm_num), map_smul]; norm_num
        · have hle : t_s ≤ t_end := hts_mem.2
          simp only [h2, hle, ↓reduceIte]
      rw [h1, h2, hts_eq]
    have hcases := mkRelaySchedule_time_cases (I := I) (O₁ := O₁) (O₂ := O₂)
      (T_solo := 1) (t_pick := 0) (htp_nn := le_rfl) (htp_le := zero_le_one)
      (f₁ := f₁) (f₂ := f₂)
      (hf₁_zero := by simp [f₁, I]) (hf₂_zero := by simp [f₂, segTraj_of_le le_rfl])
      (hf₁_lip := hf₁_lip) (hf₂_lip := hf₂_lip)
      (hf₁_pick := by simp [f₁, I])
      (hf₁_deliv := by simp [f₁, I, O₁.norm_map, norm_eastVec])
    have hts_in : t_s ∈ Set.Icc 0 (1 : ℝ) := ⟨by linarith [hts_mem.1], by linarith [hts_mem.2]⟩
    rcases hcases with ⟨hno, _⟩ | ⟨t_hit, hmem, _, hmin, _, _, _, hbr⟩
    · exact absurd hcol_ts (hno t_s hts_in)
    · have hth_le : t_hit ≤ t_s := hmin t_s hts_in hcol_ts
      rcases hbr with ⟨hge, heq⟩ | ⟨hlt, _⟩
      · have hS_eq : S.time = t_hit + max 0 (1 - t_hit) / (9 / 2) := by
          change (mkRelaySchedule I O₁ O₂ _ _ _ _ _ _ _ _ _ _ _ _).time = _
          rw [heq]
          have hdist : dist (f₁ t_hit) I.source = t_hit := by
            simp [f₁, I, norm_smul, O₁.norm_map, norm_eastVec, abs_of_nonneg hmem.1]
          rw [hdist]
          have hm : max I.speed₁ I.speed₂ = 9 / 2 := by dsimp only [I]; norm_num
          rw [hm]
        rw [hS_eq, max_eq_right (by linarith [hmem.2]), hopt]
        linarith [hts_mem.2]
      · linarith [hmem.1]
  · intro t ht hno
    exact (mkRelaySchedule_eq_before_hit hno t ⟨ht.1, le_rfl⟩).1
  · intro t ht hno
    have hpre := (mkRelaySchedule_eq_before_hit hno t ⟨by linarith [ht.1], le_rfl⟩).2.1
    rw [hpre]
    dsimp only [f₂]
    split_ifs with h1 h2 h3
    · have heq : t = 1 / 9 := le_antisymm h1 ht.1
      rw [heq, segTraj_of_ge (by norm_num) le_rfl]; simp
    · rfl
    · exact absurd ht.2 h2
    · exact absurd ht.2 h2

end Papers.arxiv_2210_04080
end
