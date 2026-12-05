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

public import Papers.arxiv_2210_04080.ZigZagTraj

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Algorithm 5 (`NoAxis / InvisibleBoundary`) Construction and Validity

This module constructs Algorithm 5 (`alg:online_noaxis_invisibleboundary`, `main.tex:945-979`)
of `arXiv:2210.04080` as a genuine `NoAxisInvisibleAlg (fun I ↦ 1 ≤ I.radius)` whose trajectories
`zzTrajs C O₁ O₂` depend strictly on `(C : InvisibleConfig, O₁, O₂)` with zero dependence on the
unknown critical distance `D`.

## Main definitions

- `zzTrajs`: infinite-horizon trajectories `(traj₁, traj₂, bomb)` strictly independent of `D`.
- `zzDeliveryTime₁`, `zzDeliveryTime`: exact delivery time of Algorithm 5.
- `invisibleBoundaryAlg`: Algorithm 5 packaged as `NoAxisInvisibleAlg (fun I ↦ 1 ≤ I.radius)`.

## Main results

- `invisibleBoundaryAlg_deliveryTime`: `invisibleBoundaryAlg.deliveryTime I hD O₁ O₂ =
  zzDeliveryTime I`.
- `zzDeliveryTime_swap`: robot-swap symmetry when `I.speed₁ ≠ I.speed₂`.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Full two-robot trajectories of Algorithm 5 (`invisibleBoundaryAlg`) -/

/-- Algorithm 5 trajectories in the canonical branch where robot 1 arrives at `S` first
(`t₁ ≤ t₂`): depends ONLY on `(C : InvisibleConfig, O₁, O₂)` with zero dependence on `D`. -/
private noncomputable def zzFirstCarrier₁ (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    (ℝ → Plane) × (ℝ → Plane) × (ℝ → Plane) :=
  let t₁ := dist C.pos₁ C.source / C.speed₁
  let t₂ := dist C.pos₂ C.source / C.speed₂
  if t₂ ≤ t₁ + 2 / C.speed₁ then
    let t_m := max t₁ t₂
    if C.speed₂ ≤ C.speed₁ then
      (waitThenRay C.pos₁ C.source (O₁ eastVec) C.speed₁ t_m,
       segTraj C.pos₂ C.source 0 t₂,
       fun t ↦ if t ≤ t_m then C.source else C.source + (C.speed₁ * (t - t_m)) • O₁ eastVec)
    else
      (segTraj C.pos₁ C.source 0 t₁,
       waitThenRay C.pos₂ C.source (O₂ eastVec) C.speed₂ t_m,
       fun t ↦ if t ≤ t_m then C.source else C.source + (C.speed₂ * (t - t_m)) • O₂ eastVec)
  else
    let i := zzRoundIdx C.speed₁ (t₂ - t₁)
    let t_meet := t₁ + zzRoundStart C.speed₁ (i + 1)
    let B_meet := zzA ^ i
    let v_max := max C.speed₁ C.speed₂
    let b := fun t ↦
      if t ≤ t₁ then C.source
      else if t ≤ t_meet then C.source + (zzBombDist C.speed₁ (t - t₁)) • O₁ eastVec
      else C.source + (max B_meet (v_max * (t - t_meet))) • O₁ eastVec
    if C.speed₂ ≤ C.speed₁ then
      (fun t ↦
        if t ≤ t₁ then segTraj C.pos₁ C.source 0 t₁ t
        else if t ≤ t_meet then C.source + (zzRobotDist C.speed₁ (t - t₁)) • O₁ eastVec
        else C.source + (C.speed₁ * (t - t_meet)) • O₁ eastVec,
       segTraj C.pos₂ C.source 0 t₂,
       b)
    else
      (fun t ↦
        if t ≤ t₁ then segTraj C.pos₁ C.source 0 t₁ t
        else if t ≤ t_meet then C.source + (zzRobotDist C.speed₁ (t - t₁)) • O₁ eastVec
        else C.source,
       fun t ↦
        if t ≤ t_meet then segTraj C.pos₂ C.source 0 t₂ t
        else C.source + (C.speed₂ * (t - t_meet)) • O₁ eastVec,
       b)

/-- Swap the roles of robot 1 and robot 2 in an `InvisibleConfig`. -/
private def InvisibleConfig.swap (C : InvisibleConfig) : InvisibleConfig where
  source := C.source
  pos₁ := C.pos₂
  pos₂ := C.pos₁
  speed₁ := C.speed₂
  speed₂ := C.speed₁
  speed₁_pos := C.speed₂_pos
  speed₂_pos := C.speed₁_pos

/-- Full infinite-horizon trajectories `(traj₁, traj₂, bomb)` of Algorithm 5 on `(C, O₁, O₂)`,
strictly independent of `D`. -/
public noncomputable def zzTrajs (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    (ℝ → Plane) × (ℝ → Plane) × (ℝ → Plane) :=
  let t₁ := dist C.pos₁ C.source / C.speed₁
  let t₂ := dist C.pos₂ C.source / C.speed₂
  if t₁ < t₂ ∨ (t₁ = t₂ ∧ C.speed₂ ≤ C.speed₁) then
    zzFirstCarrier₁ C O₁ O₂
  else
    let res := zzFirstCarrier₁ C.swap O₂ O₁
    (res.2.1, res.1, res.2.2)

/-- Delivery time in the canonical branch where robot 1 arrives first (`t₁ ≤ t₂`). -/
public noncomputable def zzDeliveryTime₁ (I : Instance) : ℝ :=
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  if t₂ ≤ t₁ + 2 / I.speed₁ then
    max t₁ t₂ + I.radius / max I.speed₁ I.speed₂
  else
    let i := zzRoundIdx I.speed₁ (t₂ - t₁)
    if I.radius ≤ zzA ^ i then
      let n := zzDelivRound I.radius
      t₁ + zzRoundStart I.speed₁ n + I.radius / I.speed₁
    else
      t₁ + zzRoundStart I.speed₁ (i + 1) + I.radius / max I.speed₁ I.speed₂

/-- Exact delivery time of Algorithm 5 on instance `I`. -/
public noncomputable def zzDeliveryTime (I : Instance) : ℝ :=
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  if t₁ < t₂ ∨ (t₁ = t₂ ∧ I.speed₂ ≤ I.speed₁) then
    zzDeliveryTime₁ I
  else
    zzDeliveryTime₁ I.swap

/-- Formula for `zzDeliveryTime₁`. -/
public lemma zzDeliveryTime₁_eq (I : Instance) :
    zzDeliveryTime₁ I =
      let t₁ := I.dist₁ / I.speed₁
      let t₂ := I.dist₂ / I.speed₂
      if t₂ ≤ t₁ + 2 / I.speed₁ then
        max t₁ t₂ + I.radius / max I.speed₁ I.speed₂
      else
        let i := zzRoundIdx I.speed₁ (t₂ - t₁)
        if I.radius ≤ zzA ^ i then
          t₁ + zzRoundStart I.speed₁ (zzDelivRound I.radius) + I.radius / I.speed₁
        else
          t₁ + zzRoundStart I.speed₁ (i + 1) + I.radius / max I.speed₁ I.speed₂ := by rfl

/-- Formula for `zzDeliveryTime`. -/
public lemma zzDeliveryTime_eq (I : Instance) :
    zzDeliveryTime I =
      if I.dist₁ / I.speed₁ < I.dist₂ / I.speed₂ ∨
          (I.dist₁ / I.speed₁ = I.dist₂ / I.speed₂ ∧ I.speed₂ ≤ I.speed₁) then
        zzDeliveryTime₁ I
      else
        zzDeliveryTime₁ I.swap := by rfl

private lemma zzFirstCarrier₁_valid (I : Instance) (O₁ O₂ : PlaneIsometry) :
    ∃ S : DeliverySchedule I,
      S.time = zzDeliveryTime₁ I ∧
      S.traj₁ = (zzFirstCarrier₁ I.toInvisible O₁ O₂).1 ∧
      S.traj₂ = (zzFirstCarrier₁ I.toInvisible O₁ O₂).2.1 ∧
      S.bomb = (zzFirstCarrier₁ I.toInvisible O₁ O₂).2.2 := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have hu₁ : ‖O₁ eastVec‖ = 1 := by rw [O₁.norm_map, norm_eastVec]
  have hu₂ : ‖O₂ eastVec‖ = 1 := by rw [O₂.norm_map, norm_eastVec]
  unfold zzFirstCarrier₁ zzDeliveryTime₁
  simp only [Instance.toInvisible_source, Instance.toInvisible_pos₁, Instance.toInvisible_pos₂,
    Instance.toInvisible_speed₁, Instance.toInvisible_speed₂]
  by_cases hwait : t₂ ≤ t₁ + 2 / I.speed₁
  · have hwait' : dist I.pos₂ I.source / I.speed₂ ≤
        dist I.pos₁ I.source / I.speed₁ + 2 / I.speed₁ := hwait
    have hwait'' : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + 2 / I.speed₁ := hwait
    simp only [hwait', hwait'', ↓reduceIte]
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte]
      refine ⟨mkSingleCarrier₁Schedule I (O₁ eastVec) hu₁ (max t₁ t₂) (le_max_left _ _)
          (segTraj I.pos₂ I.source 0 t₂) (segTraj_of_le le_rfl)
          (fun t _ t' _ ↦ segTraj_lip I.speed₂_pos.le ht₂_nn (by
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            dsimp only [t₂]; rw [Instance.dist₂_eq_dist]; simp only [sub_zero]
            rw [mul_div_cancel₀ _ hv₂]) t t'),
        by rw [mkSingleCarrier₁Schedule_time, max_eq_left h12],
        mkSingleCarrier₁Schedule_traj₁,
        mkSingleCarrier₁Schedule_traj₂,
        funext fun t ↦ mkSingleCarrier₁Schedule_bomb t⟩
    · simp only [h12, ↓reduceIte]
      have h21 : I.speed₁ ≤ I.speed₂ := le_of_not_ge h12
      refine ⟨mkSingleCarrier₂Schedule I (O₂ eastVec) hu₂ (max t₁ t₂) (le_max_right _ _)
          (segTraj I.pos₁ I.source 0 t₁) (segTraj_of_le le_rfl)
          (fun t _ t' _ ↦ segTraj_lip I.speed₁_pos.le ht₁_nn (by
            have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            dsimp only [t₁]; rw [Instance.dist₁_eq_dist]; simp only [sub_zero]
            rw [mul_div_cancel₀ _ hv₁]) t t'),
        by rw [mkSingleCarrier₂Schedule_time, max_eq_right h21],
        mkSingleCarrier₂Schedule_traj₁,
        mkSingleCarrier₂Schedule_traj₂,
        funext fun t ↦ mkSingleCarrier₂Schedule_bomb t⟩
  · have hwait' : ¬ dist I.pos₂ I.source / I.speed₂ ≤
        dist I.pos₁ I.source / I.speed₁ + 2 / I.speed₁ := hwait
    have hwait'' : ¬ I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + 2 / I.speed₁ := hwait
    simp only [hwait', hwait'', ↓reduceIte]
    have hgt : 2 / I.speed₁ < t₂ - t₁ := by linarith
    set i := zzRoundIdx I.speed₁ (t₂ - t₁)
    have hi1 : 1 ≤ i := zzRoundIdx_ge_one I.speed₁_pos hgt
    have hispec := zzRoundIdx_spec I.speed₁_pos (lt_trans (div_pos two_pos I.speed₁_pos) hgt)
    set t_meet := t₁ + zzRoundStart I.speed₁ (i + 1)
    set B_meet := zzA ^ i
    set v_max := max I.speed₁ I.speed₂
    have hv_max_pos : 0 < v_max := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
    have ht₁_lt_meet : t₁ < t_meet := by
      dsimp only [t_meet]
      have : 0 < zzRoundStart I.speed₁ (i + 1) := by
        rw [← zzRoundStart_zero I.speed₁]
        exact zzRoundStart_strictMono I.speed₁_pos (Nat.succ_pos i)
      linarith
    have ht₂_le_meet : t₂ ≤ t_meet := by dsimp only [t_meet]; linarith [hispec.2]
    have hseg₁_at : segTraj I.pos₁ I.source 0 t₁ t₁ = I.source :=
      segTraj_right ht₁_nn fun h0 ↦
        dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
    have hseg₂_at_meet : segTraj I.pos₂ I.source 0 t₂ t_meet = I.source := by
      rcases eq_or_lt_of_le ht₂_nn with h0 | hpos
      · have hp : I.pos₂ = I.source :=
          dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
        rw [hp, segTraj_self]
      · exact segTraj_of_ge hpos ht₂_le_meet
    have hB_at_meet : zzBombDist I.speed₁ (t_meet - t₁) = B_meet := by
      have hsub : t_meet - t₁ = zzRoundStart I.speed₁ (i + 1) := by dsimp only [t_meet]; ring
      rw [hsub, zzBombDist_at_roundStart I.speed₁_pos (i + 1)]
      have hn : ¬ i + 1 ≤ 1 := by omega
      simp [hn, B_meet]
    have hR_at_meet : zzRobotDist I.speed₁ (t_meet - t₁) = 0 := by
      have hsub : t_meet - t₁ = zzRoundStart I.speed₁ (i + 1) := by dsimp only [t_meet]; ring
      rw [hsub, zzRobotDist_at_roundStart I.speed₁_pos (i + 1)]
    let b : ℝ → Plane := fun t ↦
      if t ≤ t₁ then I.source
      else if t ≤ t_meet then I.source + (zzBombDist I.speed₁ (t - t₁)) • O₁ eastVec
      else I.source + (max B_meet (v_max * (t - t_meet))) • O₁ eastVec
    let T : ℝ :=
      if I.radius ≤ B_meet then t₁ + zzRoundStart I.speed₁ (zzDelivRound I.radius) +
        I.radius / I.speed₁
      else t_meet + I.radius / v_max
    have hT_nn : 0 ≤ T := by
      dsimp only [T]; split_ifs
      · linarith [zzRoundStart_nonneg I.speed₁_pos (zzDelivRound I.radius),
          div_pos I.radius_pos I.speed₁_pos]
      · linarith [div_pos I.radius_pos hv_max_pos]
    have hb_deliv : I.radius ≤ dist (b T) I.source := by
      dsimp only [T]
      split_ifs with hD
      · set n := zzDelivRound I.radius
        have hns := zzDelivRound_spec I.radius
        have hn_le_i : n ≤ i := by
          by_contra hgt_n
          linarith [hns.2.2 i hi1 (lt_of_not_ge hgt_n)]
        have hT_gt : t₁ < t₁ + zzRoundStart I.speed₁ n + I.radius / I.speed₁ := by
          have : 0 < zzRoundStart I.speed₁ n := by
            rw [← zzRoundStart_zero I.speed₁]
            exact zzRoundStart_strictMono I.speed₁_pos (by omega)
          linarith [div_pos I.radius_pos I.speed₁_pos]
        have hT_le_mid : zzRoundStart I.speed₁ n + I.radius / I.speed₁ ≤
            zzRoundStart I.speed₁ n + zzA ^ n / I.speed₁ := by
          linarith [div_le_div_of_nonneg_right hns.2.1 I.speed₁_pos.le]
        have hT_le_end : zzRoundStart I.speed₁ n + I.radius / I.speed₁ ≤
            zzRoundStart I.speed₁ (n + 1) :=
          hT_le_mid.trans (zzRoundStart_mid_lt I.speed₁_pos n).le
        have hT_le_meet : t₁ + zzRoundStart I.speed₁ n + I.radius / I.speed₁ ≤ t_meet := by
          have h1 := (zzRoundStart_strictMono I.speed₁_pos).monotone (Nat.succ_le_succ hn_le_i)
          dsimp only [t_meet]; linarith
        dsimp only [b]
        simp only [not_le.mpr hT_gt, hT_le_meet, ↓reduceIte]
        have hsub : t₁ + zzRoundStart I.speed₁ n + I.radius / I.speed₁ - t₁ =
            zzRoundStart I.speed₁ n + I.radius / I.speed₁ := by ring
        rw [hsub, zzBombDist_on_round I.speed₁_pos hns.1
          ⟨by linarith [div_pos I.radius_pos I.speed₁_pos], hT_le_end⟩]
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hT_le_mid h]
        have hmul : I.speed₁ * (zzRoundStart I.speed₁ n + I.radius / I.speed₁ -
            zzRoundStart I.speed₁ n) = I.radius := by
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'; field_simp; ring
        rw [hmul, dist_eq_norm, add_sub_cancel_left, norm_smul, hu₁, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (I.radius_pos.le.trans (le_max_right _ _))]
        exact le_max_right _ _
      · have hT_gt_meet : t_meet < t_meet + I.radius / v_max := by
          linarith [div_pos I.radius_pos hv_max_pos]
        dsimp only [b]
        simp only [not_le.mpr (ht₁_lt_meet.trans hT_gt_meet), not_le.mpr hT_gt_meet, ↓reduceIte]
        have hmul : v_max * (t_meet + I.radius / v_max - t_meet) = I.radius := by
          have hv' : v_max ≠ 0 := hv_max_pos.ne'; field_simp; ring
        rw [hmul, max_eq_right (le_of_not_ge hD), dist_eq_norm, add_sub_cancel_left, norm_smul,
          hu₁, mul_one, Real.norm_eq_abs, abs_of_pos I.radius_pos]
    have hb_lip_pre : ∀ t ∈ Set.Icc 0 t_meet, ∀ t' ∈ Set.Icc 0 t_meet,
        dist (b t) (b t') ≤ I.speed₁ * |t - t'| := by
      refine dist_le_of_split (c := t₁) ?_ ?_
      · intro t ht t' ht'
        dsimp only [b]; simp only [ht.2, ht'.2, ↓reduceIte, dist_self]
        exact mul_nonneg I.speed₁_pos.le (abs_nonneg _)
      · intro t ht t' ht'
        have heq : ∀ s ∈ Set.Icc t₁ t_meet,
            b s = I.source + (zzBombDist I.speed₁ (s - t₁)) • O₁ eastVec := by
          intro s hs; dsimp only [b]; split_ifs with h1 h2
          · rw [le_antisymm h1 hs.1, sub_self,
              zzBombDist_of_le (div_pos two_pos I.speed₁_pos).le]; simp
          · rfl
          · exact absurd hs.2 h2
        rw [heq t ht, heq t' ht', dist_ray_points I.source (O₁ eastVec) hu₁]
        have hlip := zzBombDist_lip I.speed₁_pos (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht'.1)
        have hsub : (t - t₁) - (t' - t₁) = t - t' := by ring
        rwa [hsub] at hlip
    have hb_lip_post : ∀ t ∈ Set.Icc t_meet T, ∀ t' ∈ Set.Icc t_meet T,
        dist (b t) (b t') ≤ v_max * |t - t'| := by
      intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_meet T,
          b s = I.source + (max B_meet (v_max * (s - t_meet))) • O₁ eastVec := by
        intro s hs; dsimp only [b]; split_ifs with h1 h2
        · linarith [hs.1]
        · rw [le_antisymm h2 hs.1, hB_at_meet, sub_self, mul_zero,
            max_eq_left (pow_pos zzA_pos i).le]
        · rfl
      rw [heq t ht, heq t' ht', dist_ray_points I.source (O₁ eastVec) hu₁]
      have hm := abs_max_sub_max_le_max B_meet (v_max * (t - t_meet))
        B_meet (v_max * (t' - t_meet))
      have hdiff : v_max * (t - t_meet) - v_max * (t' - t_meet) = v_max * (t - t') := by ring
      rw [sub_self, abs_zero, hdiff, abs_mul, abs_of_pos hv_max_pos,
        max_eq_right (mul_nonneg hv_max_pos.le (abs_nonneg _))] at hm
      exact hm
    have hb_lip_max : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
        dist (b t) (b t') ≤ v_max * |t - t'| :=
      dist_le_of_split (c := t_meet)
        (fun t ht t' ht' ↦ (hb_lip_pre t ht t' ht').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
        hb_lip_post
    have hb_const_pre : ∀ a c, 0 ≤ a → a ≤ c → c ≤ t_meet →
        (∀ m ∈ Set.Ioo a c,
          (if m ≤ t₁ then segTraj I.pos₁ I.source 0 t₁ m
           else if m ≤ t_meet then I.source + (zzRobotDist I.speed₁ (m - t₁)) • O₁ eastVec
           else I.source) ≠ b m) →
        b a = b c := by
      intro a c ha hac hcm hno
      rcases le_total c t₁ with hct₁ | ht₁c
      · dsimp only [b]; simp [hac.trans hct₁, hct₁]
      · have ha' : b a = I.source + (zzBombDist I.speed₁ (max 0 (a - t₁))) • O₁ eastVec := by
          dsimp only [b]
          by_cases h1 : a ≤ t₁
          · simp only [h1, ↓reduceIte]
            rw [max_eq_left (sub_nonpos.mpr h1),
              zzBombDist_of_le (div_pos two_pos I.speed₁_pos).le]; simp
          · simp only [h1, hac.trans hcm, ↓reduceIte,
              max_eq_right (sub_nonneg.mpr (le_of_not_ge h1))]
        have hc' : b c = I.source + (zzBombDist I.speed₁ (c - t₁)) • O₁ eastVec := by
          dsimp only [b]
          by_cases h1 : c ≤ t₁
          · simp only [h1, ↓reduceIte]
            rw [le_antisymm h1 ht₁c, sub_self,
              zzBombDist_of_le (div_pos two_pos I.speed₁_pos).le]; simp
          · simp only [h1, hcm, ↓reduceIte]
        rw [ha', hc']; congr 2
        refine zzBombDist_const_of_no_robot I.speed₁_pos (le_max_left _ _)
          (max_le (sub_nonneg.mpr ht₁c) (by linarith)) ?_
        intro m hm hreq
        have hm1 : t₁ < m + t₁ := by linarith [lt_of_le_of_lt (le_max_left _ _) hm.1]
        have hm2 : m + t₁ < c := by linarith [hm.2]
        have hm_in : m + t₁ ∈ Set.Ioo a c :=
          ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hm.1], hm2⟩
        refine hno (m + t₁) hm_in ?_
        dsimp only [b]
        simp only [not_le.mpr hm1, hm2.le.trans hcm, ↓reduceIte, add_sub_cancel_right, hreq]
    have hb_const_post : ∀ a c, t_meet ≤ a → a ≤ c →
        (∀ m ∈ Set.Ioo a c, I.source + (v_max * (m - t_meet)) • O₁ eastVec ≠ b m) →
        b a = b c := by
      intro a c hma hac hno
      rcases eq_or_lt_of_le hac with rfl | hlt
      · rfl
      · have hle : c ≤ t_meet + B_meet / v_max := by
          by_contra hgt2
          have hc_gt : t_meet + B_meet / v_max < c := lt_of_not_ge hgt2
          let m := (max a (t_meet + B_meet / v_max) + c) / 2
          have hlo : max a (t_meet + B_meet / v_max) < c := max_lt hlt hc_gt
          have hm_mem : m ∈ Set.Ioo a c :=
            ⟨lt_of_le_of_lt (le_max_left a (t_meet + B_meet / v_max))
              (by dsimp only [m]; linarith),
             by dsimp only [m]; linarith⟩
          have hm_gt : t_meet + B_meet / v_max < m :=
            lt_of_le_of_lt (le_max_right a (t_meet + B_meet / v_max))
              (by dsimp only [m]; linarith)
          refine hno m hm_mem ?_
          have hmt : t_meet < m := lt_of_le_of_lt hma hm_mem.1
          dsimp only [b]
          simp only [not_le.mpr (ht₁_lt_meet.trans hmt), not_le.mpr hmt, ↓reduceIte]
          have hge : B_meet ≤ v_max * (m - t_meet) := by
            have h1 := mul_lt_mul_of_pos_left (show B_meet / v_max < m - t_meet by linarith)
              hv_max_pos
            rw [mul_div_cancel₀ _ hv_max_pos.ne'] at h1; exact h1.le
          rw [max_eq_right hge]
        have heq : ∀ s, t_meet ≤ s → s ≤ t_meet + B_meet / v_max →
            b s = I.source + B_meet • O₁ eastVec := by
          intro s hs1 hs2; dsimp only [b]
          split_ifs with h1 h2
          · linarith
          · rw [le_antisymm h2 hs1, hB_at_meet]
          · have hleB : v_max * (s - t_meet) ≤ B_meet := by
              have h1 := mul_le_mul_of_nonneg_left (show s - t_meet ≤ B_meet / v_max by linarith)
                hv_max_pos.le
              rwa [mul_div_cancel₀ _ hv_max_pos.ne'] at h1
            rw [max_eq_left hleB]
        rw [heq a hma (hac.trans hle), heq c (hma.trans hac) hle]
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte]
      have hvmax : v_max = I.speed₁ := max_eq_left h12
      let f₁ : ℝ → Plane := fun t ↦
        if t ≤ t₁ then segTraj I.pos₁ I.source 0 t₁ t
        else if t ≤ t_meet then I.source + (zzRobotDist I.speed₁ (t - t₁)) • O₁ eastVec
        else I.source + (I.speed₁ * (t - t_meet)) • O₁ eastVec
      have hf₁_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'| := by
        refine dist_le_of_split (c := t₁) ?_ (dist_le_of_split (c := t_meet) ?_ ?_)
        · intro t ht t' ht'
          simp only [f₁, ht.2, ht'.2, ↓reduceIte]
          exact segTraj_lip I.speed₁_pos.le ht₁_nn (by
            have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            dsimp only [t₁]; rw [Instance.dist₁_eq_dist]; simp only [sub_zero]
            rw [mul_div_cancel₀ _ hv₁]) t t'
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t₁ t_meet,
              f₁ s = I.source + (zzRobotDist I.speed₁ (s - t₁)) • O₁ eastVec := by
            intro s hs; dsimp only [f₁]; split_ifs with h1 h2
            · rw [le_antisymm h1 hs.1, hseg₁_at, sub_self,
                zzRobotDist_of_le (div_pos two_pos I.speed₁_pos).le]; simp
            · rfl
            · exact absurd hs.2 h2
          rw [heq t ht, heq t' ht', dist_ray_points I.source (O₁ eastVec) hu₁]
          have hlip := zzRobotDist_lip I.speed₁_pos (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht'.1)
          have hsub : (t - t₁) - (t' - t₁) = t - t' := by ring
          rwa [hsub] at hlip
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_meet T,
              f₁ s = I.source + (I.speed₁ * (s - t_meet)) • O₁ eastVec := by
            intro s hs; dsimp only [f₁]; split_ifs with h1 h2
            · linarith [hs.1]
            · rw [le_antisymm h2 hs.1, hR_at_meet]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_ray_points I.source (O₁ eastVec) hu₁]
          have hdiff : I.speed₁ * (t - t_meet) - I.speed₁ * (t' - t_meet) =
              I.speed₁ * (t - t') := by ring
          rw [hdiff, abs_mul, abs_of_pos I.speed₁_pos]
      have hconst : ∀ a c, 0 ≤ a → a ≤ c → c ≤ T →
          (∀ m ∈ Set.Ioo a c, f₁ m ≠ b m) → b a = b c := by
        intro a c ha hac _ hno
        have hno_pre : ∀ m ∈ Set.Ioo a (min c t_meet),
            (if m ≤ t₁ then segTraj I.pos₁ I.source 0 t₁ m
             else if m ≤ t_meet then I.source + (zzRobotDist I.speed₁ (m - t₁)) • O₁ eastVec
             else I.source) ≠ b m := by
          intro m hm
          have h1 := hno m ⟨hm.1, lt_of_lt_of_le hm.2 (min_le_left _ _)⟩
          have hmlt : m ≤ t_meet := hm.2.le.trans (min_le_right _ _)
          dsimp only [f₁] at h1
          by_cases hmt : m ≤ t₁
          · simpa [hmt] using h1
          · simpa [hmt, hmlt] using h1
        have hno_post : ∀ m ∈ Set.Ioo (max a t_meet) c,
            I.source + (v_max * (m - t_meet)) • O₁ eastVec ≠ b m := by
          intro m hm
          have h1 := hno m ⟨lt_of_le_of_lt (le_max_left _ _) hm.1, hm.2⟩
          have hgt_m : t_meet < m := lt_of_le_of_lt (le_max_right _ _) hm.1
          dsimp only [f₁] at h1
          simp only [not_le.mpr (ht₁_lt_meet.trans hgt_m), not_le.mpr hgt_m, ↓reduceIte] at h1
          rwa [hvmax]
        rcases le_total c t_meet with hcm | hmc
        · exact hb_const_pre a c ha hac hcm (by rwa [min_eq_left hcm] at hno_pre)
        · rcases le_total a t_meet with ham | hma
          · have h1 := hb_const_pre a t_meet ha ham le_rfl (by rwa [min_eq_right hmc] at hno_pre)
            have h2 := hb_const_post t_meet c le_rfl hmc (by rwa [max_eq_right ham] at hno_post)
            exact h1.trans h2
          · exact hb_const_post a c hma hac (by rwa [max_eq_left hma] at hno_post)
      refine ⟨{
        time := T
        time_nonneg := hT_nn
        traj₁ := f₁
        traj₂ := segTraj I.pos₂ I.source 0 t₂
        bomb := b
        traj₁_zero := by simp [f₁, ht₁_nn, segTraj_of_le le_rfl]
        traj₂_zero := segTraj_of_le le_rfl
        bomb_zero := by simp [b, ht₁_nn]
        delivered := hb_deliv
        traj₁_lip := hf₁_lip
        traj₂_lip := fun t _ t' _ ↦ segTraj_lip I.speed₂_pos.le ht₂_nn (by
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          dsimp only [t₂]; rw [Instance.dist₂_eq_dist]; simp only [sub_zero]
          rw [mul_div_cancel₀ _ hv₂]) t t'
        bomb_lip_max := hb_lip_max
        bomb_lip₁_of_no_r₂ := fun a c ha hac hc _ ↦ by
          have h := hb_lip_max a ⟨ha, hac.trans hc⟩ c ⟨ha.trans hac, hc⟩
          rw [hvmax, abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
        bomb_lip₂_of_no_r₁ := fun a c ha hac hc hno ↦ by
          rw [hconst a c ha hac hc hno, dist_self]
          exact mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)
        bomb_const_of_no_robot := fun a c ha hac hc hno ↦
          hconst a c ha hac hc fun m hm ↦ (hno m hm).1 },
        rfl, rfl, rfl, rfl⟩
    · simp only [h12, ↓reduceIte]
      have h21 : I.speed₁ ≤ I.speed₂ := le_of_not_ge h12
      have hvmax : v_max = I.speed₂ := max_eq_right h21
      let f₁ : ℝ → Plane := fun t ↦
        if t ≤ t₁ then segTraj I.pos₁ I.source 0 t₁ t
        else if t ≤ t_meet then I.source + (zzRobotDist I.speed₁ (t - t₁)) • O₁ eastVec
        else I.source
      let f₂ : ℝ → Plane := fun t ↦
        if t ≤ t_meet then segTraj I.pos₂ I.source 0 t₂ t
        else I.source + (I.speed₂ * (t - t_meet)) • O₁ eastVec
      have hf₁_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'| := by
        refine dist_le_of_split (c := t₁) ?_ (dist_le_of_split (c := t_meet) ?_ ?_)
        · intro t ht t' ht'
          simp only [f₁, ht.2, ht'.2, ↓reduceIte]
          exact segTraj_lip I.speed₁_pos.le ht₁_nn (by
            have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            dsimp only [t₁]; rw [Instance.dist₁_eq_dist]; simp only [sub_zero]
            rw [mul_div_cancel₀ _ hv₁]) t t'
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t₁ t_meet,
              f₁ s = I.source + (zzRobotDist I.speed₁ (s - t₁)) • O₁ eastVec := by
            intro s hs; dsimp only [f₁]; split_ifs with h1 h2
            · rw [le_antisymm h1 hs.1, hseg₁_at, sub_self,
                zzRobotDist_of_le (div_pos two_pos I.speed₁_pos).le]; simp
            · rfl
            · exact absurd hs.2 h2
          rw [heq t ht, heq t' ht', dist_ray_points I.source (O₁ eastVec) hu₁]
          have hlip := zzRobotDist_lip I.speed₁_pos (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht'.1)
          have hsub : (t - t₁) - (t' - t₁) = t - t' := by ring
          rwa [hsub] at hlip
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_meet T, f₁ s = I.source := by
            intro s hs; dsimp only [f₁]; split_ifs with h1 h2
            · linarith [hs.1]
            · rw [le_antisymm h2 hs.1, hR_at_meet]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg I.speed₁_pos.le (abs_nonneg _)
      have hf₂_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'| := by
        refine dist_le_of_split (c := t_meet) ?_ ?_
        · intro t ht t' ht'
          simp only [f₂, ht.2, ht'.2, ↓reduceIte]
          exact segTraj_lip I.speed₂_pos.le ht₂_nn (by
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            dsimp only [t₂]; rw [Instance.dist₂_eq_dist]; simp only [sub_zero]
            rw [mul_div_cancel₀ _ hv₂]) t t'
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_meet T,
              f₂ s = I.source + (I.speed₂ * (s - t_meet)) • O₁ eastVec := by
            intro s hs; dsimp only [f₂]; split_ifs with h1
            · rw [le_antisymm h1 hs.1, hseg₂_at_meet]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_ray_points I.source (O₁ eastVec) hu₁]
          have hdiff : I.speed₂ * (t - t_meet) - I.speed₂ * (t' - t_meet) =
              I.speed₂ * (t - t') := by ring
          rw [hdiff, abs_mul, abs_of_pos I.speed₂_pos]
      refine ⟨{
        time := T
        time_nonneg := hT_nn
        traj₁ := f₁
        traj₂ := f₂
        bomb := b
        traj₁_zero := by simp [f₁, ht₁_nn, segTraj_of_le le_rfl]
        traj₂_zero := by simp [f₂, ht₁_nn.trans ht₁_lt_meet.le, segTraj_of_le le_rfl]
        bomb_zero := by simp [b, ht₁_nn]
        delivered := hb_deliv
        traj₁_lip := hf₁_lip
        traj₂_lip := hf₂_lip
        bomb_lip_max := hb_lip_max
        bomb_lip₁_of_no_r₂ := fun a c ha hac hc hno ↦ by
          rcases le_total c t_meet with hcm | hmc
          · have h := hb_lip_pre a ⟨ha, hac.trans hcm⟩ c ⟨ha.trans hac, hcm⟩
            rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
          · rcases le_total a t_meet with ham | hma
            · have hpost : b t_meet = b c := hb_const_post t_meet c le_rfl hmc fun m hm ↦ by
                have h1 := hno m ⟨lt_of_le_of_lt ham hm.1, hm.2⟩
                dsimp only [f₂] at h1
                simp only [not_le.mpr hm.1, ↓reduceIte] at h1
                rwa [hvmax]
              rw [← hpost]
              have h := hb_lip_pre a ⟨ha, ham⟩ t_meet ⟨ht₁_nn.trans ht₁_lt_meet.le, le_rfl⟩
              rw [abs_of_nonpos (sub_nonpos.mpr ham)] at h
              nlinarith [I.speed₁_pos]
            · have hpost : b a = b c := hb_const_post a c hma hac fun m hm ↦ by
                have h1 := hno m hm
                dsimp only [f₂] at h1
                simp only [not_le.mpr (lt_of_le_of_lt hma hm.1), ↓reduceIte] at h1
                rwa [hvmax]
              rw [hpost, dist_self]; exact mul_nonneg I.speed₁_pos.le (sub_nonneg.mpr hac)
        bomb_lip₂_of_no_r₁ := fun a c ha hac hc _ ↦ by
          have h := hb_lip_max a ⟨ha, hac.trans hc⟩ c ⟨ha.trans hac, hc⟩
          rw [hvmax, abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
        bomb_const_of_no_robot := fun a c ha hac _ hno ↦ by
          rcases le_total c t_meet with hcm | hmc
          · exact hb_const_pre a c ha hac hcm fun m hm ↦ (hno m hm).1
          · rcases le_total a t_meet with ham | hma
            · have h1 := hb_const_pre a t_meet ha ham le_rfl fun m hm ↦
                (hno m ⟨hm.1, lt_of_lt_of_le hm.2 hmc⟩).1
              have h2 := hb_const_post t_meet c le_rfl hmc fun m hm ↦ by
                have h := (hno m ⟨lt_of_le_of_lt ham hm.1, hm.2⟩).2
                dsimp only [f₂] at h; simp only [not_le.mpr hm.1, ↓reduceIte] at h; rwa [hvmax]
              exact h1.trans h2
            · exact hb_const_post a c hma hac fun m hm ↦ by
                have h := (hno m hm).2
                dsimp only [f₂] at h
                simp only [not_le.mpr (lt_of_le_of_lt hma hm.1), ↓reduceIte] at h
                rwa [hvmax] },
        rfl, rfl, rfl, rfl⟩

private lemma zzFirstCarrier₁_transform (C : InvisibleConfig) (O₁ O₂ Q : PlaneIsometry)
    (S' : Plane) (t : ℝ) :
    (zzFirstCarrier₁ (C.transform S' Q) (O₁.trans Q) (O₂.trans Q)).1 t =
      S' + Q ((zzFirstCarrier₁ C O₁ O₂).1 t - C.source) ∧
    (zzFirstCarrier₁ (C.transform S' Q) (O₁.trans Q) (O₂.trans Q)).2.1 t =
      S' + Q ((zzFirstCarrier₁ C O₁ O₂).2.1 t - C.source) ∧
    (zzFirstCarrier₁ (C.transform S' Q) (O₁.trans Q) (O₂.trans Q)).2.2 t =
      S' + Q ((zzFirstCarrier₁ C O₁ O₂).2.2 t - C.source) := by
  have hd₁ : dist (S' + Q (C.pos₁ - C.source)) S' = dist C.pos₁ C.source := by
    simp [dist_eq_norm, -map_sub]
  have hd₂ : dist (S' + Q (C.pos₂ - C.source)) S' = dist C.pos₂ C.source := by
    simp [dist_eq_norm, -map_sub]
  unfold zzFirstCarrier₁
  simp only [InvisibleConfig.transform_source, InvisibleConfig.transform_pos₁,
    InvisibleConfig.transform_pos₂, InvisibleConfig.transform_speed₁,
    InvisibleConfig.transform_speed₂, hd₁, hd₂]
  by_cases hwait : dist C.pos₂ C.source / C.speed₂ ≤
      dist C.pos₁ C.source / C.speed₁ + 2 / C.speed₁
  · simp only [hwait, ↓reduceIte]
    by_cases h12 : C.speed₂ ≤ C.speed₁
    · simp only [h12, ↓reduceIte]
      refine ⟨waitThenRay_transform Q C.pos₁ C.source (O₁ eastVec) S' C.speed₁ _ t,
        by simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q C.pos₂ C.source C.source S' 0 (dist C.pos₂ C.source / C.speed₂) t,
        ?_⟩
      split_ifs
      · simp
      · rw [add_sub_cancel_left, map_smul]; rfl
    · simp only [h12, ↓reduceIte]
      refine ⟨by simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q C.pos₁ C.source C.source S' 0 (dist C.pos₁ C.source / C.speed₁) t,
        waitThenRay_transform Q C.pos₂ C.source (O₂ eastVec) S' C.speed₂ _ t, ?_⟩
      split_ifs
      · simp
      · rw [add_sub_cancel_left, map_smul]; rfl
  · simp only [hwait, ↓reduceIte]
    have hb : (if t ≤ dist C.pos₁ C.source / C.speed₁ then S'
        else if t ≤ dist C.pos₁ C.source / C.speed₁ +
            zzRoundStart C.speed₁ (zzRoundIdx C.speed₁ (dist C.pos₂ C.source / C.speed₂ -
              dist C.pos₁ C.source / C.speed₁) + 1) then
          S' + (zzBombDist C.speed₁ (t - dist C.pos₁ C.source / C.speed₁)) • (O₁.trans Q) eastVec
        else S' + (max (zzA ^ zzRoundIdx C.speed₁ (dist C.pos₂ C.source / C.speed₂ -
            dist C.pos₁ C.source / C.speed₁))
          (max C.speed₁ C.speed₂ * (t - (dist C.pos₁ C.source / C.speed₁ +
            zzRoundStart C.speed₁ (zzRoundIdx C.speed₁ (dist C.pos₂ C.source / C.speed₂ -
              dist C.pos₁ C.source / C.speed₁) + 1))))) • (O₁.trans Q) eastVec) =
        S' + Q ((if t ≤ dist C.pos₁ C.source / C.speed₁ then C.source
          else if t ≤ dist C.pos₁ C.source / C.speed₁ +
              zzRoundStart C.speed₁ (zzRoundIdx C.speed₁ (dist C.pos₂ C.source / C.speed₂ -
                dist C.pos₁ C.source / C.speed₁) + 1) then
            C.source + (zzBombDist C.speed₁ (t - dist C.pos₁ C.source / C.speed₁)) • O₁ eastVec
          else C.source + (max (zzA ^ zzRoundIdx C.speed₁ (dist C.pos₂ C.source / C.speed₂ -
              dist C.pos₁ C.source / C.speed₁))
            (max C.speed₁ C.speed₂ * (t - (dist C.pos₁ C.source / C.speed₁ +
              zzRoundStart C.speed₁ (zzRoundIdx C.speed₁ (dist C.pos₂ C.source / C.speed₂ -
                dist C.pos₁ C.source / C.speed₁) + 1))))) • O₁ eastVec) - C.source) := by
      split_ifs
      · simp
      · rw [add_sub_cancel_left, map_smul]; rfl
      · rw [add_sub_cancel_left, map_smul]; rfl
    by_cases h12 : C.speed₂ ≤ C.speed₁
    · simp only [h12, ↓reduceIte]
      refine ⟨?_, by simpa only [sub_self, map_zero, add_zero] using
          segTraj_transform Q C.pos₂ C.source C.source S' 0 (dist C.pos₂ C.source / C.speed₂) t, hb⟩
      split_ifs
      · simpa only [sub_self, map_zero, add_zero] using
          segTraj_transform Q C.pos₁ C.source C.source S' 0 (dist C.pos₁ C.source / C.speed₁) t
      · rw [add_sub_cancel_left, map_smul]; rfl
      · rw [add_sub_cancel_left, map_smul]; rfl
    · simp only [h12, ↓reduceIte]
      refine ⟨?_, ?_, hb⟩
      · split_ifs
        · simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q C.pos₁ C.source C.source S' 0 (dist C.pos₁ C.source / C.speed₁) t
        · rw [add_sub_cancel_left, map_smul]; rfl
        · simp
      · split_ifs
        · simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q C.pos₂ C.source C.source S' 0 (dist C.pos₂ C.source / C.speed₂) t
        · rw [add_sub_cancel_left, map_smul]; rfl

private lemma zzTrajs_pre_local₁ (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) {t₀ : ℝ}
    (hno : ∀ t ∈ Set.Ico 0 t₀, (zzTrajs C O₁ O₂).1 t ≠ (zzTrajs C O₁ O₂).2.1 t) :
    let t₁ := dist C.pos₁ C.source / C.speed₁
    let t₂ := dist C.pos₂ C.source / C.speed₂
    ∀ t ∈ Set.Icc 0 t₀,
      O₁.symm ((zzTrajs C O₁ O₂).1 t - C.source) =
        if t₂ + 2 / C.speed₂ < t₁ then
          segTraj (O₁.symm (C.pos₁ - C.source)) 0 0 t₁ t
        else if t ≤ t₁ then
          segTraj (O₁.symm (C.pos₁ - C.source)) 0 0 t₁ t
        else
          (zzRobotDist C.speed₁ (t - t₁)) • eastVec := by
  let t₁ := dist C.pos₁ C.source / C.speed₁
  let t₂ := dist C.pos₂ C.source / C.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg dist_nonneg C.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg dist_nonneg C.speed₂_pos.le
  have hseg_at : ∀ (p S : Plane) (v : ℝ), 0 < v →
      ∀ s, dist p S / v ≤ s → segTraj p S 0 (dist p S / v) s = S := by
    intro p S v hv s hs
    rcases eq_or_lt_of_le (div_nonneg (dist_nonneg (x := p) (y := S)) hv.le) with h0 | hpos
    · have hp : p = S := dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
      rw [hp, segTraj_self]
    · exact segTraj_of_ge hpos hs
  unfold zzTrajs at hno ⊢
  dsimp only at hno ⊢
  by_cases h1first : dist C.pos₁ C.source / C.speed₁ < dist C.pos₂ C.source / C.speed₂ ∨
      (dist C.pos₁ C.source / C.speed₁ = dist C.pos₂ C.source / C.speed₂ ∧ C.speed₂ ≤ C.speed₁)
  · simp only [h1first, ↓reduceIte] at hno ⊢
    have hle12 : dist C.pos₁ C.source / C.speed₁ ≤ dist C.pos₂ C.source / C.speed₂ := by
      rcases h1first with h | ⟨h, _⟩ <;> linarith
    have hnot : ¬ (dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
        dist C.pos₁ C.source / C.speed₁) := by linarith [div_pos two_pos C.speed₂_pos]
    unfold zzFirstCarrier₁ at hno ⊢
    dsimp only at hno ⊢
    by_cases hwait : dist C.pos₂ C.source / C.speed₂ ≤
        dist C.pos₁ C.source / C.speed₁ + 2 / C.speed₁
    · simp only [hwait, ↓reduceIte] at hno ⊢
      have ht₀_le : t₀ ≤ t₂ := by
        by_contra hgt
        have hmem : t₂ ∈ Set.Ico 0 t₀ := ⟨ht₂_nn, lt_of_not_ge hgt⟩
        refine hno t₂ hmem ?_
        by_cases h12 : C.speed₂ ≤ C.speed₁
        · simp only [h12, ↓reduceIte]
          rw [max_eq_right hle12,
            waitThenRay_of_arr_le_rel C.speed₁_pos hle12 le_rfl,
            hseg_at C.pos₂ C.source C.speed₂ C.speed₂_pos t₂ le_rfl]
        · simp only [h12, ↓reduceIte]
          rw [max_eq_right hle12,
            hseg_at C.pos₁ C.source C.speed₁ C.speed₁_pos t₂ hle12,
            waitThenRay_of_arr_le_rel C.speed₂_pos le_rfl le_rfl]
      intro t ht
      have htle : t ≤ t₂ := ht.2.trans ht₀_le
      simp only [hnot, ↓reduceIte]
      by_cases h12 : C.speed₂ ≤ C.speed₁
      · simp only [h12, ↓reduceIte]
        rw [max_eq_right hle12]
        by_cases ha : t ≤ dist C.pos₁ C.source / C.speed₁
        · simp only [ha, ↓reduceIte]
          rw [waitThenRay_of_le_arr ha, symm_segTraj_to_source]
        · simp only [ha, ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel C.speed₁_pos (le_of_not_ge ha) htle, sub_self, map_zero,
            zzRobotDist_of_le (by dsimp only [t₂] at htle; linarith), zero_smul]
      · simp only [h12, ↓reduceIte]
        rw [symm_segTraj_to_source]
        by_cases ha : t ≤ dist C.pos₁ C.source / C.speed₁
        · simp only [ha, ↓reduceIte]
        · simp only [ha, ↓reduceIte]
          have hd_symm : dist (O₁.symm (C.pos₁ - C.source)) 0 = dist C.pos₁ C.source := by
            simp [dist_eq_norm, -map_sub]
          conv_lhs => rw [← hd_symm]
          rw [hseg_at (O₁.symm (C.pos₁ - C.source)) 0 C.speed₁ C.speed₁_pos t
            (by rw [hd_symm]; exact le_of_not_ge ha),
            zzRobotDist_of_le (by dsimp only [t₂] at htle; linarith), zero_smul]
    · simp only [hwait, ↓reduceIte] at hno ⊢
      have hgt : 2 / C.speed₁ < t₂ - t₁ := by dsimp only [t₁, t₂]; linarith
      set i := zzRoundIdx C.speed₁
        (dist C.pos₂ C.source / C.speed₂ - dist C.pos₁ C.source / C.speed₁)
      have hispec := zzRoundIdx_spec C.speed₁_pos (lt_trans (div_pos two_pos C.speed₁_pos) hgt)
      set t_meet := dist C.pos₁ C.source / C.speed₁ + zzRoundStart C.speed₁ (i + 1)
      have ht₁_lt_meet : dist C.pos₁ C.source / C.speed₁ < t_meet := by
        dsimp only [t_meet]
        have : 0 < zzRoundStart C.speed₁ (i + 1) := by
          rw [← zzRoundStart_zero C.speed₁]
          exact zzRoundStart_strictMono C.speed₁_pos (Nat.succ_pos i)
        linarith
      have ht₂_le_meet : dist C.pos₂ C.source / C.speed₂ ≤ t_meet := by
        dsimp only [t_meet, i, t₁, t₂] at hispec ⊢; linarith [hispec.2]
      have ht₀_le : t₀ ≤ t_meet := by
        by_contra hgt_t
        have hmem : t_meet ∈ Set.Ico 0 t₀ := ⟨ht₁_nn.trans ht₁_lt_meet.le, lt_of_not_ge hgt_t⟩
        refine hno t_meet hmem ?_
        have hR0 : zzRobotDist C.speed₁ (t_meet - dist C.pos₁ C.source / C.speed₁) = 0 := by
          have : t_meet - dist C.pos₁ C.source / C.speed₁ = zzRoundStart C.speed₁ (i + 1) := by
            dsimp only [t_meet]; ring
          rw [this, zzRobotDist_at_roundStart C.speed₁_pos (i + 1)]
        have hle_m : t_meet ≤ t_meet := le_rfl
        have hn1 : ¬ t_meet ≤ dist C.pos₁ C.source / C.speed₁ := not_le.mpr ht₁_lt_meet
        by_cases h12 : C.speed₂ ≤ C.speed₁
        · simp only [h12, ↓reduceIte]
          simp only [hn1, hle_m, ↓reduceIte, hR0, zero_smul, add_zero]
          exact (hseg_at C.pos₂ C.source C.speed₂ C.speed₂_pos t_meet ht₂_le_meet).symm
        · simp only [h12, ↓reduceIte]
          simp only [hn1, hle_m, ↓reduceIte, hR0, zero_smul, add_zero]
          exact (hseg_at C.pos₂ C.source C.speed₂ C.speed₂_pos t_meet ht₂_le_meet).symm
      intro t ht
      have htle : t ≤ t_meet := ht.2.trans ht₀_le
      simp only [hnot, ↓reduceIte]
      by_cases h12 : C.speed₂ ≤ C.speed₁ <;>
      · simp only [h12, ↓reduceIte]
        by_cases ha : t ≤ dist C.pos₁ C.source / C.speed₁
        · simp only [ha, ↓reduceIte]
          exact symm_segTraj_to_source O₁ C.pos₁ C.source _ t
        · simp only [ha, htle, ↓reduceIte, add_sub_cancel_left, map_smul, O₁.symm_apply_apply]
  · simp only [h1first, ↓reduceIte] at hno ⊢
    have hle21 : dist C.pos₂ C.source / C.speed₂ ≤ dist C.pos₁ C.source / C.speed₁ := by
      by_contra hlt; exact h1first (Or.inl (lt_of_not_ge hlt))
    unfold zzFirstCarrier₁ at hno ⊢
    dsimp only [InvisibleConfig.swap] at hno ⊢
    by_cases hwait : dist C.pos₁ C.source / C.speed₁ ≤
        dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂
    · simp only [hwait, ↓reduceIte] at hno ⊢
      have hnot : ¬ (dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
          dist C.pos₁ C.source / C.speed₁) := not_lt.mpr hwait
      have ht₀_le : t₀ ≤ t₁ := by
        by_contra hgt
        have hmem : t₁ ∈ Set.Ico 0 t₀ := ⟨ht₁_nn, lt_of_not_ge hgt⟩
        refine hno t₁ hmem ?_
        by_cases h21 : C.speed₁ ≤ C.speed₂
        · simp only [h21, ↓reduceIte]
          rw [max_eq_right hle21,
            hseg_at C.pos₁ C.source C.speed₁ C.speed₁_pos t₁ le_rfl,
            waitThenRay_of_arr_le_rel C.speed₂_pos hle21 le_rfl]
        · simp only [h21, ↓reduceIte]
          rw [max_eq_right hle21,
            waitThenRay_of_arr_le_rel C.speed₁_pos le_rfl le_rfl,
            hseg_at C.pos₂ C.source C.speed₂ C.speed₂_pos t₁ hle21]
      intro t ht
      have htle : t ≤ dist C.pos₁ C.source / C.speed₁ := ht.2.trans ht₀_le
      simp only [hnot, htle, ↓reduceIte]
      by_cases h21 : C.speed₁ ≤ C.speed₂
      · simp only [h21, ↓reduceIte]
        exact symm_segTraj_to_source O₁ C.pos₁ C.source _ t
      · simp only [h21, ↓reduceIte]
        rw [waitThenRay_of_le_arr htle, symm_segTraj_to_source]
    · simp only [hwait, ↓reduceIte] at hno ⊢
      have h2gt : dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
          dist C.pos₁ C.source / C.speed₁ := lt_of_not_ge hwait
      have hgt : 2 / C.speed₂ < t₁ - t₂ := by dsimp only [t₁, t₂]; linarith
      set i := zzRoundIdx C.speed₂
        (dist C.pos₁ C.source / C.speed₁ - dist C.pos₂ C.source / C.speed₂)
      have hispec := zzRoundIdx_spec C.speed₂_pos (lt_trans (div_pos two_pos C.speed₂_pos) hgt)
      set t_meet := dist C.pos₂ C.source / C.speed₂ + zzRoundStart C.speed₂ (i + 1)
      have ht₁_le_meet : dist C.pos₁ C.source / C.speed₁ ≤ t_meet := by
        dsimp only [t_meet, i, t₁, t₂] at hispec ⊢; linarith [hispec.2]
      have ht₂_lt_meet : dist C.pos₂ C.source / C.speed₂ < t_meet := by
        dsimp only [t_meet]
        have : 0 < zzRoundStart C.speed₂ (i + 1) := by
          rw [← zzRoundStart_zero C.speed₂]
          exact zzRoundStart_strictMono C.speed₂_pos (Nat.succ_pos i)
        linarith
      have ht₀_le : t₀ ≤ t_meet := by
        by_contra hgt_t
        have hmem : t_meet ∈ Set.Ico 0 t₀ := ⟨ht₂_nn.trans ht₂_lt_meet.le, lt_of_not_ge hgt_t⟩
        refine hno t_meet hmem ?_
        have hR0 : zzRobotDist C.speed₂ (t_meet - dist C.pos₂ C.source / C.speed₂) = 0 := by
          have : t_meet - dist C.pos₂ C.source / C.speed₂ = zzRoundStart C.speed₂ (i + 1) := by
            dsimp only [t_meet]; ring
          rw [this, zzRobotDist_at_roundStart C.speed₂_pos (i + 1)]
        have hle_m : t_meet ≤ t_meet := le_rfl
        have hn2 : ¬ t_meet ≤ dist C.pos₂ C.source / C.speed₂ := not_le.mpr ht₂_lt_meet
        by_cases h21 : C.speed₁ ≤ C.speed₂
        · simp only [h21, ↓reduceIte]
          simp only [hn2, hle_m, ↓reduceIte, hR0, zero_smul, add_zero]
          exact hseg_at C.pos₁ C.source C.speed₁ C.speed₁_pos t_meet ht₁_le_meet
        · simp only [h21, ↓reduceIte]
          simp only [hn2, hle_m, ↓reduceIte, hR0, zero_smul, add_zero]
          exact hseg_at C.pos₁ C.source C.speed₁ C.speed₁_pos t_meet ht₁_le_meet
      intro t ht
      have htle : t ≤ t_meet := ht.2.trans ht₀_le
      simp only [h2gt, ↓reduceIte]
      by_cases h21 : C.speed₁ ≤ C.speed₂
      · simp only [h21, ↓reduceIte]
        exact symm_segTraj_to_source O₁ C.pos₁ C.source _ t
      · simp only [h21, ↓reduceIte, htle]
        exact symm_segTraj_to_source O₁ C.pos₁ C.source _ t

private lemma zzTrajs_swap (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry)
    (hneq : C.speed₁ ≠ C.speed₂ ∨
      dist C.pos₁ C.source / C.speed₁ ≠ dist C.pos₂ C.source / C.speed₂) :
    (zzTrajs C.swap O₂ O₁).1 = (zzTrajs C O₁ O₂).2.1 ∧
    (zzTrajs C.swap O₂ O₁).2.1 = (zzTrajs C O₁ O₂).1 ∧
    (zzTrajs C.swap O₂ O₁).2.2 = (zzTrajs C O₁ O₂).2.2 := by
  unfold zzTrajs
  dsimp only [InvisibleConfig.swap]
  by_cases h1 : dist C.pos₁ C.source / C.speed₁ < dist C.pos₂ C.source / C.speed₂ ∨
      (dist C.pos₁ C.source / C.speed₁ = dist C.pos₂ C.source / C.speed₂ ∧ C.speed₂ ≤ C.speed₁)
  · have h2 : ¬ (dist C.pos₂ C.source / C.speed₂ < dist C.pos₁ C.source / C.speed₁ ∨
        (dist C.pos₂ C.source / C.speed₂ = dist C.pos₁ C.source / C.speed₁ ∧
          C.speed₁ ≤ C.speed₂)) := by
      rintro (hlt | ⟨heq, hle⟩)
      · rcases h1 with h | ⟨h, _⟩ <;> linarith
      · rcases h1 with h | ⟨_, h21⟩
        · linarith
        · rcases hneq with hs | ht
          · exact hs (le_antisymm hle h21)
          · exact ht heq.symm
    simp only [h1, h2, ↓reduceIte, and_self]
  · have h2 : dist C.pos₂ C.source / C.speed₂ < dist C.pos₁ C.source / C.speed₁ ∨
        (dist C.pos₂ C.source / C.speed₂ = dist C.pos₁ C.source / C.speed₁ ∧
          C.speed₁ ≤ C.speed₂) := by
      rcases lt_trichotomy (dist C.pos₁ C.source / C.speed₁)
          (dist C.pos₂ C.source / C.speed₂) with hlt | heq | hgt
      · exact absurd (Or.inl hlt) h1
      · refine Or.inr ⟨heq.symm, le_of_not_ge fun h21 ↦ h1 (Or.inr ⟨heq, h21⟩)⟩
      · exact Or.inl hgt
    simp only [h1, h2, ↓reduceIte, and_self]

private lemma zzTrajs_bomb_at_arr₁ (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    (zzTrajs C O₁ O₂).2.2 (dist C.pos₁ C.source / C.speed₁) = C.source ↔
      ¬ (dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ < dist C.pos₁ C.source / C.speed₁) := by
  unfold zzTrajs
  dsimp only
  by_cases h1 : dist C.pos₁ C.source / C.speed₁ < dist C.pos₂ C.source / C.speed₂ ∨
      (dist C.pos₁ C.source / C.speed₁ = dist C.pos₂ C.source / C.speed₂ ∧ C.speed₂ ≤ C.speed₁)
  · simp only [h1, ↓reduceIte]
    have hle12 : dist C.pos₁ C.source / C.speed₁ ≤ dist C.pos₂ C.source / C.speed₂ := by
      rcases h1 with h | ⟨h, _⟩ <;> linarith
    have hnot : ¬ (dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
        dist C.pos₁ C.source / C.speed₁) := by linarith [div_pos two_pos C.speed₂_pos]
    unfold zzFirstCarrier₁; dsimp only
    by_cases hwait : dist C.pos₂ C.source / C.speed₂ ≤
        dist C.pos₁ C.source / C.speed₁ + 2 / C.speed₁
    · simp only [hwait, ↓reduceIte]
      by_cases h12 : C.speed₂ ≤ C.speed₁ <;>
        simp only [h12, hnot, le_max_left, ↓reduceIte, not_false_eq_true]
    · simp only [hwait, ↓reduceIte]
      by_cases h12 : C.speed₂ ≤ C.speed₁ <;>
        simp only [h12, hnot, le_refl, ↓reduceIte, not_false_eq_true]
  · simp only [h1, ↓reduceIte]
    unfold zzFirstCarrier₁; dsimp only [InvisibleConfig.swap]
    by_cases hwait : dist C.pos₁ C.source / C.speed₁ ≤
        dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂
    · simp only [hwait, ↓reduceIte]
      have hnot : ¬ (dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
          dist C.pos₁ C.source / C.speed₁) := not_lt.mpr hwait
      by_cases h21 : C.speed₁ ≤ C.speed₂ <;>
        simp only [h21, hnot, le_max_right, ↓reduceIte, not_false_eq_true]
    · simp only [hwait, ↓reduceIte]
      have h2gt : dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
          dist C.pos₁ C.source / C.speed₁ := lt_of_not_ge hwait
      have hgt : 2 / C.speed₂ <
          dist C.pos₁ C.source / C.speed₁ - dist C.pos₂ C.source / C.speed₂ := by linarith
      have hispec := zzRoundIdx_spec C.speed₂_pos (lt_trans (div_pos two_pos C.speed₂_pos) hgt)
      have hnot1 : ¬ (dist C.pos₁ C.source / C.speed₁ ≤ dist C.pos₂ C.source / C.speed₂) := by
        linarith [div_pos two_pos C.speed₂_pos]
      have hle_m : dist C.pos₁ C.source / C.speed₁ ≤ dist C.pos₂ C.source / C.speed₂ +
          zzRoundStart C.speed₂
            (zzRoundIdx C.speed₂
              (dist C.pos₁ C.source / C.speed₁ - dist C.pos₂ C.source / C.speed₂) + 1) := by
        linarith [hispec.2]
      have hpos : 0 < zzBombDist C.speed₂
          (dist C.pos₁ C.source / C.speed₁ - dist C.pos₂ C.source / C.speed₂) :=
        zzBombDist_pos_of_gt C.speed₂_pos hgt
      by_cases h21 : C.speed₁ ≤ C.speed₂ <;>
      · simp only [h21, ↓reduceIte]
        simp only [h2gt, hnot1, hle_m, ↓reduceIte, not_true_eq_false, iff_false]
        intro heq
        have h0 : (zzBombDist C.speed₂
            (dist C.pos₁ C.source / C.speed₁ - dist C.pos₂ C.source / C.speed₂)) • O₂ eastVec =
            0 := by simpa using congrArg (· - C.source) heq
        have hn := congrArg norm h0
        rw [norm_smul, O₂.norm_map, norm_eastVec, mul_one, norm_zero, Real.norm_eq_abs,
          abs_of_pos hpos] at hn
        linarith

/-- **Algorithm 5 (`alg:online_noaxis_invisibleboundary`, `main.tex:945-979`)** packaged as a
genuine `NoAxisInvisibleAlg (fun I ↦ 1 ≤ I.radius)` with strictly radius-independent
trajectories. -/
public noncomputable def invisibleBoundaryAlg : NoAxisInvisibleAlg (fun I ↦ 1 ≤ I.radius) where
  traj₁ := fun C O₁ O₂ ↦ (zzTrajs C O₁ O₂).1
  traj₂ := fun C O₁ O₂ ↦ (zzTrajs C O₁ O₂).2.1
  bomb := fun C O₁ O₂ ↦ (zzTrajs C O₁ O₂).2.2
  deliveryTime := fun I _ _ _ ↦ zzDeliveryTime I
  valid := fun I _ O₁ O₂ ↦ by
    unfold zzTrajs zzDeliveryTime
    simp only [Instance.toInvisible_source, Instance.toInvisible_pos₁, Instance.toInvisible_pos₂,
      Instance.toInvisible_speed₁, Instance.toInvisible_speed₂]
    by_cases h1 : I.dist₁ / I.speed₁ < I.dist₂ / I.speed₂ ∨
        (I.dist₁ / I.speed₁ = I.dist₂ / I.speed₂ ∧ I.speed₂ ≤ I.speed₁)
    · have h1' : dist I.pos₁ I.source / I.speed₁ < dist I.pos₂ I.source / I.speed₂ ∨
          (dist I.pos₁ I.source / I.speed₁ = dist I.pos₂ I.source / I.speed₂ ∧
            I.speed₂ ≤ I.speed₁) := h1
      simp only [h1, h1', ↓reduceIte]
      exact zzFirstCarrier₁_valid I O₁ O₂
    · have h1' : ¬ (dist I.pos₁ I.source / I.speed₁ < dist I.pos₂ I.source / I.speed₂ ∨
          (dist I.pos₁ I.source / I.speed₁ = dist I.pos₂ I.source / I.speed₂ ∧
            I.speed₂ ≤ I.speed₁)) := h1
      simp only [h1, h1', ↓reduceIte]
      obtain ⟨S, htime, ht1, ht2, hb⟩ := zzFirstCarrier₁_valid I.swap O₂ O₁
      refine ⟨S.swap, by rw [DeliverySchedule.swap_time, htime],
        by rw [DeliverySchedule.swap_traj₁, ht2]; rfl,
        by rw [DeliverySchedule.swap_traj₂, ht1]; rfl,
        by rw [DeliverySchedule.swap_bomb, hb]; rfl⟩
  frame_equivariant := fun C O₁ O₂ Q S' t _ ↦ by
    have hd₁ : dist (S' + Q (C.pos₁ - C.source)) S' = dist C.pos₁ C.source := by
      simp [dist_eq_norm, -map_sub]
    have hd₂ : dist (S' + Q (C.pos₂ - C.source)) S' = dist C.pos₂ C.source := by
      simp [dist_eq_norm, -map_sub]
    unfold zzTrajs
    simp only [InvisibleConfig.transform_source, InvisibleConfig.transform_pos₁,
      InvisibleConfig.transform_pos₂, InvisibleConfig.transform_speed₁,
      InvisibleConfig.transform_speed₂, hd₁, hd₂]
    by_cases h1 : dist C.pos₁ C.source / C.speed₁ < dist C.pos₂ C.source / C.speed₂ ∨
        (dist C.pos₁ C.source / C.speed₁ = dist C.pos₂ C.source / C.speed₂ ∧ C.speed₂ ≤ C.speed₁)
    · simp only [h1, ↓reduceIte]
      exact zzFirstCarrier₁_transform C O₁ O₂ Q S' t
    · simp only [h1, ↓reduceIte]
      have htr := zzFirstCarrier₁_transform C.swap O₂ O₁ Q S' t
      exact ⟨htr.2.1, htr.1, htr.2.2⟩
  local_causal₁ := fun C C' O₁ O₂ O₁' O₂' hv₁ hq₁ t₀ _ hnoC hnoC' hobs t ht ↦ by
    have hd₁ : dist C.pos₁ C.source = dist C'.pos₁ C'.source := by
      have h := congrArg norm hq₁; simpa [dist_eq_norm, -map_sub] using h
    have ht₁_eq : dist C.pos₁ C.source / C.speed₁ = dist C'.pos₁ C'.source / C'.speed₁ := by
      rw [hd₁, hv₁]
    have hL := zzTrajs_pre_local₁ C O₁ O₂ hnoC t ht
    have hR := zzTrajs_pre_local₁ C' O₁' O₂' hnoC' t ht
    rw [hL, hR, hq₁, ht₁_eq, hv₁]
    rcases le_or_gt t (dist C'.pos₁ C'.source / C'.speed₁) with hle | hgt
    · split_ifs <;> rfl
    · have ht₁_mem : dist C'.pos₁ C'.source / C'.speed₁ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg dist_nonneg C'.speed₁_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₁_at : (zzTrajs C O₁ O₂).1 (dist C'.pos₁ C'.source / C'.speed₁) = C.source := by
        have hloc := zzTrajs_pre_local₁ C O₁ O₂ hnoC (dist C'.pos₁ C'.source / C'.speed₁)
          ⟨ht₁_mem.1, ht₁_mem.2.le⟩
        have h0 : segTraj (O₁.symm (C.pos₁ - C.source)) 0 0 (dist C.pos₁ C.source / C.speed₁)
            (dist C.pos₁ C.source / C.speed₁) = 0 :=
          segTraj_right (div_nonneg dist_nonneg C.speed₁_pos.le) fun h0 ↦ by
            have hp : C.pos₁ = C.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right C.speed₁_pos.ne')
            simp [hp]
        rw [← ht₁_eq] at hloc ⊢
        have hzero : O₁.symm ((zzTrajs C O₁ O₂).1 (dist C.pos₁ C.source / C.speed₁) -
            C.source) = 0 := by
          rw [hloc]
          by_cases hw : dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
              dist C.pos₁ C.source / C.speed₁
          · simp only [hw, ↓reduceIte]; exact h0
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
        exact sub_eq_zero.mp (O₁.symm.injective (by simpa using hzero))
      have hbC := zzTrajs_bomb_at_arr₁ C O₁ O₂
      have hbC' := zzTrajs_bomb_at_arr₁ C' O₁' O₂'
      have ho := hobs (dist C'.pos₁ C'.source / C'.speed₁) ht₁_mem (Or.inl htraj₁_at)
      rw [ht₁_eq] at hbC
      have hiff : (dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
            dist C'.pos₁ C'.source / C'.speed₁) ↔
          (dist C'.pos₂ C'.source / C'.speed₂ + 2 / C'.speed₂ <
            dist C'.pos₁ C'.source / C'.speed₁) := by tauto
      by_cases hw : dist C.pos₂ C.source / C.speed₂ + 2 / C.speed₂ <
          dist C'.pos₁ C'.source / C'.speed₁
      · simp [hw, hiff.mp hw]
      · simp [hw, mt hiff.mpr hw]
  local_causal₂ := fun C C' O₁ O₂ O₁' O₂' hv₂ hq₂ t₀ _ hnoC hnoC' hobs t ht ↦ by
    have hd₂ : dist C.pos₂ C.source = dist C'.pos₂ C'.source := by
      have h := congrArg norm hq₂; simpa [dist_eq_norm, -map_sub] using h
    have ht₂_eq : dist C.pos₂ C.source / C.speed₂ = dist C'.pos₂ C'.source / C'.speed₂ := by
      rw [hd₂, hv₂]
    have hlocal2 : ∀ (K : InvisibleConfig) (P₁ P₂ : PlaneIsometry)
        (hnoK : ∀ s ∈ Set.Ico 0 t₀, (zzTrajs K P₁ P₂).2.1 s ≠ (zzTrajs K P₁ P₂).1 s),
        ∀ s ∈ Set.Icc 0 t₀,
          P₂.symm ((zzTrajs K P₁ P₂).2.1 s - K.source) =
            if dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ <
                dist K.pos₂ K.source / K.speed₂ then
              segTraj (P₂.symm (K.pos₂ - K.source)) 0 0 (dist K.pos₂ K.source / K.speed₂) s
            else if s ≤ dist K.pos₂ K.source / K.speed₂ then
              segTraj (P₂.symm (K.pos₂ - K.source)) 0 0 (dist K.pos₂ K.source / K.speed₂) s
            else (zzRobotDist K.speed₂ (s - dist K.pos₂ K.source / K.speed₂)) • eastVec := by
      intro K P₁ P₂ hnoK s hs
      by_cases hneq : K.speed₁ ≠ K.speed₂ ∨
          dist K.pos₁ K.source / K.speed₁ ≠ dist K.pos₂ K.source / K.speed₂
      · obtain ⟨h1, h2, _⟩ := zzTrajs_swap K P₁ P₂ hneq
        have hnoS : ∀ u ∈ Set.Ico 0 t₀,
            (zzTrajs K.swap P₂ P₁).1 u ≠ (zzTrajs K.swap P₂ P₁).2.1 u := by
          intro u hu; rw [h1, h2]; exact hnoK u hu
        have h := zzTrajs_pre_local₁ K.swap P₂ P₁ hnoS s hs
        rw [h1] at h; exact h
      · push Not at hneq
        have hmeet : (zzTrajs K P₁ P₂).2.1 (dist K.pos₂ K.source / K.speed₂) =
            (zzTrajs K P₁ P₂).1 (dist K.pos₂ K.source / K.speed₂) := by
          unfold zzTrajs zzFirstCarrier₁
          have h12 : K.speed₂ ≤ K.speed₁ := le_of_eq hneq.1.symm
          have hwait : dist K.pos₂ K.source / K.speed₂ ≤
              dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ := by
            linarith [hneq.2, div_pos two_pos K.speed₁_pos]
          have h1f : dist K.pos₁ K.source / K.speed₁ < dist K.pos₂ K.source / K.speed₂ ∨
              (dist K.pos₁ K.source / K.speed₁ = dist K.pos₂ K.source / K.speed₂ ∧
                K.speed₂ ≤ K.speed₁) := Or.inr ⟨hneq.2, h12⟩
          simp only [h1f, ↓reduceIte]
          simp only [hwait, h12, ↓reduceIte]
          rw [max_eq_right hneq.2.le,
            waitThenRay_of_arr_le_rel K.speed₁_pos hneq.2.le le_rfl]
          exact segTraj_right (div_nonneg dist_nonneg K.speed₂_pos.le) fun h0 ↦
            dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right K.speed₂_pos.ne')
        have ht₀_le : t₀ ≤ dist K.pos₂ K.source / K.speed₂ := by
          by_contra hgt
          exact hnoK _ ⟨div_nonneg dist_nonneg K.speed₂_pos.le, lt_of_not_ge hgt⟩ hmeet
        have hsle : s ≤ dist K.pos₂ K.source / K.speed₂ := hs.2.trans ht₀_le
        have hnot : ¬ dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ <
            dist K.pos₂ K.source / K.speed₂ := by linarith [hneq.2, div_pos two_pos K.speed₁_pos]
        simp only [hnot, hsle, ↓reduceIte]
        unfold zzTrajs zzFirstCarrier₁
        have h12 : K.speed₂ ≤ K.speed₁ := le_of_eq hneq.1.symm
        have hwait : dist K.pos₂ K.source / K.speed₂ ≤
            dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ := by
          linarith [hneq.2, div_pos two_pos K.speed₁_pos]
        have h1f : dist K.pos₁ K.source / K.speed₁ < dist K.pos₂ K.source / K.speed₂ ∨
            (dist K.pos₁ K.source / K.speed₁ = dist K.pos₂ K.source / K.speed₂ ∧
              K.speed₂ ≤ K.speed₁) := Or.inr ⟨hneq.2, h12⟩
        simp only [h1f, ↓reduceIte]
        simp only [hwait, h12, ↓reduceIte]
        exact symm_segTraj_to_source P₂ K.pos₂ K.source _ s
    have hbomb2 : ∀ (K : InvisibleConfig) (P₁ P₂ : PlaneIsometry),
        (zzTrajs K P₁ P₂).2.2 (dist K.pos₂ K.source / K.speed₂) = K.source ↔
          ¬ (dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ <
              dist K.pos₂ K.source / K.speed₂) := by
      intro K P₁ P₂
      by_cases hneq : K.speed₁ ≠ K.speed₂ ∨
          dist K.pos₁ K.source / K.speed₁ ≠ dist K.pos₂ K.source / K.speed₂
      · obtain ⟨_, _, hb⟩ := zzTrajs_swap K P₁ P₂ hneq
        rw [← hb]
        exact zzTrajs_bomb_at_arr₁ K.swap P₂ P₁
      · push Not at hneq
        have hnot : ¬ dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ <
            dist K.pos₂ K.source / K.speed₂ := by linarith [hneq.2, div_pos two_pos K.speed₁_pos]
        unfold zzTrajs zzFirstCarrier₁
        have h12 : K.speed₂ ≤ K.speed₁ := le_of_eq hneq.1.symm
        have hwait : dist K.pos₂ K.source / K.speed₂ ≤
            dist K.pos₁ K.source / K.speed₁ + 2 / K.speed₁ := by
          linarith [hneq.2, div_pos two_pos K.speed₁_pos]
        have h1f : dist K.pos₁ K.source / K.speed₁ < dist K.pos₂ K.source / K.speed₂ ∨
            (dist K.pos₁ K.source / K.speed₁ = dist K.pos₂ K.source / K.speed₂ ∧
              K.speed₂ ≤ K.speed₁) := Or.inr ⟨hneq.2, h12⟩
        simp only [h1f, ↓reduceIte]
        simp only [hwait, h12, le_max_right, hnot, ↓reduceIte, not_false_eq_true]
    have hL := hlocal2 C O₁ O₂ hnoC t ht
    have hR := hlocal2 C' O₁' O₂' hnoC' t ht
    rw [hL, hR, hq₂, ht₂_eq, hv₂]
    rcases le_or_gt t (dist C'.pos₂ C'.source / C'.speed₂) with hle | hgt
    · split_ifs <;> rfl
    · have ht₂_mem : dist C'.pos₂ C'.source / C'.speed₂ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg dist_nonneg C'.speed₂_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₂_at : (zzTrajs C O₁ O₂).2.1 (dist C'.pos₂ C'.source / C'.speed₂) = C.source := by
        have hloc := hlocal2 C O₁ O₂ hnoC (dist C'.pos₂ C'.source / C'.speed₂)
          ⟨ht₂_mem.1, ht₂_mem.2.le⟩
        have h0 : segTraj (O₂.symm (C.pos₂ - C.source)) 0 0 (dist C.pos₂ C.source / C.speed₂)
            (dist C.pos₂ C.source / C.speed₂) = 0 :=
          segTraj_right (div_nonneg dist_nonneg C.speed₂_pos.le) fun h0 ↦ by
            have hp : C.pos₂ = C.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right C.speed₂_pos.ne')
            simp [hp]
        rw [← ht₂_eq] at hloc ⊢
        have hzero : O₂.symm ((zzTrajs C O₁ O₂).2.1 (dist C.pos₂ C.source / C.speed₂) -
            C.source) = 0 := by
          rw [hloc]
          by_cases hw : dist C.pos₁ C.source / C.speed₁ + 2 / C.speed₁ <
              dist C.pos₂ C.source / C.speed₂
          · simp only [hw, ↓reduceIte]; exact h0
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
        exact sub_eq_zero.mp (O₂.symm.injective (by simpa using hzero))
      have hbC := hbomb2 C O₁ O₂
      have hbC' := hbomb2 C' O₁' O₂'
      have ho := hobs (dist C'.pos₂ C'.source / C'.speed₂) ht₂_mem (Or.inl htraj₂_at)
      rw [ht₂_eq] at hbC
      have hiff : (dist C.pos₁ C.source / C.speed₁ + 2 / C.speed₁ <
            dist C'.pos₂ C'.source / C'.speed₂) ↔
          (dist C'.pos₁ C'.source / C'.speed₁ + 2 / C'.speed₁ <
            dist C'.pos₂ C'.source / C'.speed₂) := by tauto
      by_cases hw : dist C.pos₁ C.source / C.speed₁ + 2 / C.speed₁ <
          dist C'.pos₂ C'.source / C'.speed₂
      · simp [hw, hiff.mp hw]
      · simp [hw, mt hiff.mpr hw]

/-- `invisibleBoundaryAlg.deliveryTime` equals `zzDeliveryTime`. -/
public lemma invisibleBoundaryAlg_deliveryTime (I : Instance) (hD : 1 ≤ I.radius)
    (O₁ O₂ : PlaneIsometry) :
    invisibleBoundaryAlg.deliveryTime I hD O₁ O₂ = zzDeliveryTime I := by rfl

/-- Swapping robots preserves `zzDeliveryTime` when `I.speed₁ ≠ I.speed₂`. -/
public lemma zzDeliveryTime_swap (I : Instance) (hneq : I.speed₁ ≠ I.speed₂) :
    zzDeliveryTime I = zzDeliveryTime I.swap := by
  unfold zzDeliveryTime
  simp only [Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_speed₁, Instance.swap_speed₂,
    Instance.swap_swap]
  simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist]
  by_cases h1 : dist I.pos₁ I.source / I.speed₁ < dist I.pos₂ I.source / I.speed₂ ∨
      (dist I.pos₁ I.source / I.speed₁ = dist I.pos₂ I.source / I.speed₂ ∧ I.speed₂ ≤ I.speed₁)
  · have h2 : ¬ (dist I.pos₂ I.source / I.speed₂ < dist I.pos₁ I.source / I.speed₁ ∨
        (dist I.pos₂ I.source / I.speed₂ = dist I.pos₁ I.source / I.speed₁ ∧
          I.speed₁ ≤ I.speed₂)) := by
      rintro (hlt | ⟨heq, hle⟩)
      · rcases h1 with h | ⟨h, _⟩ <;> linarith
      · rcases h1 with h | ⟨_, h21⟩
        · linarith
        · exact hneq (le_antisymm hle h21)
    simp only [h1, h2, ↓reduceIte]
  · have h2 : dist I.pos₂ I.source / I.speed₂ < dist I.pos₁ I.source / I.speed₁ ∨
        (dist I.pos₂ I.source / I.speed₂ = dist I.pos₁ I.source / I.speed₁ ∧
          I.speed₁ ≤ I.speed₂) := by
      rcases lt_trichotomy (dist I.pos₁ I.source / I.speed₁)
          (dist I.pos₂ I.source / I.speed₂) with hlt | heq | hgt
      · exact absurd (Or.inl hlt) h1
      · exact Or.inr ⟨heq.symm, le_of_not_ge fun h21 ↦ h1 (Or.inr ⟨heq, h21⟩)⟩
      · exact Or.inl hgt
    simp only [h1, h2, ↓reduceIte]

end Papers.arxiv_2210_04080
end
