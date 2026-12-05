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


public import Papers.arxiv_2210_04080.Offline

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# `O(2)`-Equivariant Schedule Constructors and F2F Relay Primitives

This module provides reusable `O(2)`-equivariant continuous trajectory and delivery schedule
constructors used across Section 4 (`NoAxis`) of `arXiv:2210.04080`:

- `radialOutDir`: `O(2)`-equivariant unit vector pointing radially outward from `S`.
- `waitThenRay`, `mkSingleCarrier₁Schedule`: single-carrier wait-and-deliver schedule.
- `mkRelaySchedule`: generic first-collision F2F handover schedule constructor splicing arbitrary
  pre-collision trajectories at their earliest meeting point `t_hit`.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### `O(2)`-equivariant radial direction and schedule constructors -/

/-- `O(2)`-equivariant unit direction pointing radially outward from `S` through `p`
(falling back to `O eastVec` when `p = S`). -/
public noncomputable def radialOutDir (O : PlaneIsometry) (p S : Plane) : Plane :=
  if p = S then O eastVec else (1 / dist p S) • (p - S)

/-- `radialOutDir` always has unit norm. -/
public lemma norm_radialOutDir (O : PlaneIsometry) (p S : Plane) :
    ‖radialOutDir O p S‖ = 1 := by
  unfold radialOutDir
  split_ifs with h
  · rw [O.norm_map, norm_eastVec]
  · have hd : 0 < dist p S := dist_pos.mpr h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd), ← dist_eq_norm,
      one_div_mul_cancel hd.ne']

/-- Moving distance `s ≥ 0` from `p` along `radialOutDir O p S` increases distance from `S`
by exactly `s`. -/
public lemma dist_add_smul_radialOutDir (O : PlaneIsometry) (p S : Plane) {s : ℝ} (hs : 0 ≤ s) :
    dist (p + s • radialOutDir O p S) S = dist p S + s := by
  unfold radialOutDir
  split_ifs with h
  · rw [h, dist_self, zero_add, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs, O.norm_map, norm_eastVec, mul_one]
  · have hd : 0 < dist p S := dist_pos.mpr h
    rw [dist_eq_norm]
    have hvec : p + s • ((1 / dist p S) • (p - S)) - S = (1 + s / dist p S) • (p - S) := by
      rw [smul_smul, add_smul, one_smul]
      have hcoef : s * (1 / dist p S) = s / dist p S := by ring
      rw [hcoef]
      abel
    rw [hvec, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      abs_of_pos (by positivity : 0 < 1 + s / dist p S)]
    have hd' : dist p S ≠ 0 := hd.ne'
    field_simp

/-- Exact `O(2)`-equivariance of `radialOutDir`. -/
public lemma radialOutDir_transform (O Q : PlaneIsometry) (p S S' : Plane) :
    radialOutDir (O.trans Q) (S' + Q (p - S)) S' = Q (radialOutDir O p S) := by
  unfold radialOutDir
  by_cases h : p = S
  · simp [h]
  · have h' : S' + Q (p - S) ≠ S' := by
      intro heq
      have h0 : Q (p - S) = 0 := by
        have := congrArg (· - S') heq
        simpa using this
      have hsub : p - S = 0 := by
        have := congrArg Q.symm h0
        simpa using this
      exact h (sub_eq_zero.mp hsub)
    simp only [h, h', ↓reduceIte, add_sub_cancel_left, map_smul]
    have hd : dist (S' + Q (p - S)) S' = dist p S := by
      simp [dist_eq_norm, -map_sub]
    rw [hd]

private lemma exists_gt_in_Ioo {a c d : ℝ} (hac : a < c) (hdc : d < c) :
    ∃ m ∈ Set.Ioo a c, d < m :=
  ⟨(max a d + c) / 2,
    ⟨by linarith [le_max_left a d, max_lt hac hdc], by linarith [max_lt hac hdc]⟩,
    by linarith [le_max_right a d, max_lt hac hdc]⟩

/-- Walk to `S` on `[0, d/v]`, wait at `S` on `[d/v, t_rel]`, then walk straight along `u` at
speed `v` after `t_rel`. -/
public noncomputable def waitThenRay (p S u : Plane) (v t_rel t : ℝ) : Plane :=
  let t_arr := dist p S / v
  if t ≤ t_arr then segTraj p S 0 t_arr t
  else if t ≤ t_rel then S
  else S + (v * (t - t_rel)) • u

public lemma waitThenRay_of_le_arr {p S u : Plane} {v t_rel t : ℝ} (ht : t ≤ dist p S / v) :
    waitThenRay p S u v t_rel t = segTraj p S 0 (dist p S / v) t := by
  simp [waitThenRay, ht]

public lemma waitThenRay_of_arr_le_rel {p S u : Plane} {v t_rel t : ℝ} (hv : 0 < v)
    (h1 : dist p S / v ≤ t) (h2 : t ≤ t_rel) :
    waitThenRay p S u v t_rel t = S := by
  unfold waitThenRay
  dsimp only
  split_ifs with ha
  · have heq : t = dist p S / v := le_antisymm ha h1
    rw [heq]
    exact segTraj_right (div_nonneg dist_nonneg hv.le) fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  · rfl

public lemma waitThenRay_of_ge_rel {p S u : Plane} {v t_rel t : ℝ} (hv : 0 < v)
    (hrel : dist p S / v ≤ t_rel) (ht : t_rel ≤ t) :
    waitThenRay p S u v t_rel t = S + (v * (t - t_rel)) • u := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [waitThenRay_of_arr_le_rel hv hrel le_rfl]
    simp
  · unfold waitThenRay
    dsimp only
    have h1 : ¬ t ≤ dist p S / v := not_le.mpr (lt_of_le_of_lt hrel hlt)
    have h2 : ¬ t ≤ t_rel := not_le.mpr hlt
    simp [h1, h2]

public lemma waitThenRay_lip {p S u : Plane} {v t_rel : ℝ} (hv : 0 < v) (hu : ‖u‖ = 1)
    (hrel : dist p S / v ≤ t_rel) :
    ∀ t t' : ℝ,
      dist (waitThenRay p S u v t_rel t) (waitThenRay p S u v t_rel t') ≤ v * |t - t'| := by
  let t_arr := dist p S / v
  have ht_arr_nn : 0 ≤ t_arr := div_nonneg dist_nonneg hv.le
  have hseg : ∀ a b : ℝ, dist (segTraj p S 0 t_arr a) (segTraj p S 0 t_arr b) ≤ v * |a - b| :=
    segTraj_lip hv.le ht_arr_nn (by
      have hv' : v ≠ 0 := hv.ne'
      simp only [sub_zero, t_arr]; rw [mul_div_cancel₀ _ hv'])
  have hval_arr : segTraj p S 0 t_arr t_arr = S :=
    segTraj_right ht_arr_nn fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  have hray : ∀ a b : ℝ,
      dist (S + (v * (a - t_rel)) • u) (S + (v * (b - t_rel)) • u) ≤ v * |a - b| := by
    intro a b
    rw [dist_ray_points S u hu]
    have : v * (a - t_rel) - v * (b - t_rel) = v * (a - b) := by ring
    rw [this, abs_mul, abs_of_pos hv]
  have hleft : ∀ a b : ℝ, a ≤ t_rel → b ≤ t_rel →
      dist (waitThenRay p S u v t_rel a) (waitThenRay p S u v t_rel b) ≤ v * |a - b| := by
    intro a b ha hb
    rcases le_total a t_arr with ha1 | ha1
    · rcases le_total b t_arr with hb1 | hb1
      · rw [waitThenRay_of_le_arr ha1, waitThenRay_of_le_arr hb1]; exact hseg a b
      · rw [waitThenRay_of_le_arr ha1, waitThenRay_of_arr_le_rel hv hb1 hb]
        have h1 : dist (segTraj p S 0 t_arr a) S ≤ v * |a - t_arr| := by
          simpa [hval_arr] using hseg a t_arr
        rw [abs_of_nonpos (sub_nonpos.mpr ha1)] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr (ha1.trans hb1))]
        nlinarith
    · rcases le_total b t_arr with hb1 | hb1
      · rw [waitThenRay_of_arr_le_rel hv ha1 ha, waitThenRay_of_le_arr hb1]
        have h1 : dist S (segTraj p S 0 t_arr b) ≤ v * |t_arr - b| := by
          simpa [hval_arr] using hseg t_arr b
        rw [abs_of_nonneg (sub_nonneg.mpr hb1)] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr (hb1.trans ha1))]
        nlinarith
      · rw [waitThenRay_of_arr_le_rel hv ha1 ha, waitThenRay_of_arr_le_rel hv hb1 hb, dist_self]
        exact mul_nonneg hv.le (abs_nonneg _)
  intro t t'
  rcases le_total t t_rel with ht | ht
  · rcases le_total t' t_rel with ht' | ht'
    · exact hleft t t' ht ht'
    · calc dist (waitThenRay p S u v t_rel t) (waitThenRay p S u v t_rel t')
          ≤ dist (waitThenRay p S u v t_rel t) (waitThenRay p S u v t_rel t_rel) +
            dist (waitThenRay p S u v t_rel t_rel) (waitThenRay p S u v t_rel t') :=
            dist_triangle _ _ _
        _ ≤ v * |t - t_rel| + v * |t_rel - t'| := by
            refine add_le_add (hleft t t_rel ht le_rfl) ?_
            rw [waitThenRay_of_ge_rel hv hrel le_rfl, waitThenRay_of_ge_rel hv hrel ht']
            exact hray t_rel t'
        _ = v * |t - t'| := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht), abs_of_nonpos (sub_nonpos.mpr ht'),
              abs_of_nonpos (sub_nonpos.mpr (ht.trans ht'))]
            ring
  · rcases le_total t' t_rel with ht' | ht'
    · calc dist (waitThenRay p S u v t_rel t) (waitThenRay p S u v t_rel t')
          ≤ dist (waitThenRay p S u v t_rel t) (waitThenRay p S u v t_rel t_rel) +
            dist (waitThenRay p S u v t_rel t_rel) (waitThenRay p S u v t_rel t') :=
            dist_triangle _ _ _
        _ ≤ v * |t - t_rel| + v * |t_rel - t'| := by
            refine add_le_add ?_ (hleft t_rel t' le_rfl ht')
            rw [waitThenRay_of_ge_rel hv hrel ht, waitThenRay_of_ge_rel hv hrel le_rfl]
            exact hray t t_rel
        _ = v * |t - t'| := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (sub_nonneg.mpr ht'),
              abs_of_nonneg (sub_nonneg.mpr (ht'.trans ht))]
            ring
    · rw [waitThenRay_of_ge_rel hv hrel ht, waitThenRay_of_ge_rel hv hrel ht']
      exact hray t t'

/-- Single-carrier schedule where robot 1 waits until `t_rel ≥ d₁/v₁` and carries the bomb
outward along `u` (`‖u‖ = 1`) at speed `v₁`, while robot 2 executes any valid `v₂`-Lipschitz
trajectory `f₂`. -/
public noncomputable def mkSingleCarrier₁Schedule (I : Instance) (u : Plane) (hu : ‖u‖ = 1)
    (t_rel : ℝ) (ht_rel : I.dist₁ / I.speed₁ ≤ t_rel)
    (f₂ : ℝ → Plane) (hf₂_zero : f₂ 0 = I.pos₂)
    (hf₂_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁),
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|) :
    DeliverySchedule I :=
  let T := t_rel + I.radius / I.speed₁
  have ht_rel_nn : 0 ≤ t_rel := le_trans (div_nonneg I.dist₁_nonneg I.speed₁_pos.le) ht_rel
  have hT_nn : 0 ≤ T := by linarith [div_pos I.radius_pos I.speed₁_pos]
  let b : ℝ → Plane := fun t ↦
    if t ≤ t_rel then I.source else I.source + (I.speed₁ * (t - t_rel)) • u
  have hb_lip : ∀ a c : ℝ, dist (b a) (b c) ≤ I.speed₁ * |a - c| := by
    have hmax : ∀ s, b s = I.source + (I.speed₁ * max 0 (s - t_rel)) • u := by
      intro s; dsimp only [b]
      split_ifs with h
      · rw [max_eq_left (sub_nonpos.mpr h)]; simp
      · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    intro a c
    rw [hmax a, hmax c, dist_ray_points I.source u hu]
    have h1 : I.speed₁ * max 0 (a - t_rel) - I.speed₁ * max 0 (c - t_rel) =
        I.speed₁ * (max 0 (a - t_rel) - max 0 (c - t_rel)) := by ring
    rw [h1, abs_mul, abs_of_pos I.speed₁_pos]
    have hm : |max 0 (a - t_rel) - max 0 (c - t_rel)| ≤ |(a - t_rel) - (c - t_rel)| := by
      simpa using abs_max_sub_max_le_max (0 : ℝ) (a - t_rel) 0 (c - t_rel)
    have hsub : (a - t_rel) - (c - t_rel) = a - c := by ring
    rw [hsub] at hm
    exact mul_le_mul_of_nonneg_left hm I.speed₁_pos.le
  { time := T
    time_nonneg := hT_nn
    traj₁ := waitThenRay I.pos₁ I.source u I.speed₁ t_rel
    traj₂ := f₂
    bomb := b
    traj₁_zero := by
      rw [waitThenRay_of_le_arr (div_nonneg I.dist₁_nonneg I.speed₁_pos.le), segTraj_of_le le_rfl]
    traj₂_zero := hf₂_zero
    bomb_zero := by simp [b, ht_rel_nn]
    delivered := by
      have hgt : ¬ T ≤ t_rel := not_le.mpr (by linarith [div_pos I.radius_pos I.speed₁_pos])
      dsimp only [b]
      simp only [hgt, ↓reduceIte]
      have hsub : I.speed₁ * (T - t_rel) = I.radius := by
        dsimp only [T]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'; field_simp; ring
      rw [hsub, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos I.radius_pos]
    traj₁_lip := fun t _ t' _ ↦ waitThenRay_lip I.speed₁_pos hu ht_rel t t'
    traj₂_lip := hf₂_lip
    bomb_lip_max := fun t _ t' _ ↦
      (hb_lip t t').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    bomb_lip₁_of_no_r₂ := fun a c _ hac _ _ ↦ by
      have h := hb_lip a c
      rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h
      linarith
    bomb_lip₂_of_no_r₁ := fun a c _ hac _ hno ↦ by
      rcases eq_or_lt_of_le hac with rfl | hlt
      · simp
      · have hle : c ≤ t_rel := by
          by_contra hgt
          obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt (lt_of_not_ge hgt)
          exact hno m hm_mem (by
            rw [waitThenRay_of_ge_rel I.speed₁_pos ht_rel hm_gt.le]
            dsimp only [b]; simp [not_le.mpr hm_gt])
        have ha_le : a ≤ t_rel := hac.trans hle
        dsimp only [b]; simp [ha_le, hle, mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)]
    bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
      rcases eq_or_lt_of_le hac with rfl | hlt
      · rfl
      · have hle : c ≤ t_rel := by
          by_contra hgt
          obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt (lt_of_not_ge hgt)
          exact (hno m hm_mem).1 (by
            rw [waitThenRay_of_ge_rel I.speed₁_pos ht_rel hm_gt.le]
            dsimp only [b]; simp [not_le.mpr hm_gt])
        have ha_le : a ≤ t_rel := hac.trans hle
        dsimp only [b]; simp [ha_le, hle] }

/-- Delivery time of `mkSingleCarrier₁Schedule`. -/
public lemma mkSingleCarrier₁Schedule_time {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₁ / I.speed₁ ≤ t_rel} {f₂ : ℝ → Plane} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁), dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|} :
    (mkSingleCarrier₁Schedule I u hu t_rel ht_rel f₂ hf₂_zero hf₂_lip).time =
      t_rel + I.radius / I.speed₁ := by rfl

/-- Robot 1 trajectory of `mkSingleCarrier₁Schedule`. -/
public lemma mkSingleCarrier₁Schedule_traj₁ {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₁ / I.speed₁ ≤ t_rel} {f₂ : ℝ → Plane} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁), dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|} :
    (mkSingleCarrier₁Schedule I u hu t_rel ht_rel f₂ hf₂_zero hf₂_lip).traj₁ =
      waitThenRay I.pos₁ I.source u I.speed₁ t_rel := by rfl

/-- Robot 2 trajectory of `mkSingleCarrier₁Schedule`. -/
public lemma mkSingleCarrier₁Schedule_traj₂ {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₁ / I.speed₁ ≤ t_rel} {f₂ : ℝ → Plane} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁), dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|} :
    (mkSingleCarrier₁Schedule I u hu t_rel ht_rel f₂ hf₂_zero hf₂_lip).traj₂ = f₂ := by rfl

/-- Bomb trajectory of `mkSingleCarrier₁Schedule`. -/
public lemma mkSingleCarrier₁Schedule_bomb {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₁ / I.speed₁ ≤ t_rel} {f₂ : ℝ → Plane} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₁), dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|}
    (t : ℝ) :
    (mkSingleCarrier₁Schedule I u hu t_rel ht_rel f₂ hf₂_zero hf₂_lip).bomb t =
      if t ≤ t_rel then I.source else I.source + (I.speed₁ * (t - t_rel)) • u := by rfl

/-- Generic first-collision F2F relay schedule constructor: given pre-collision continuous
`v₁, v₂`-Lipschitz trajectories `f₁, f₂` on `[0, T_solo]` where robot 1 picks up the bomb at `S`
at time `t_pick` and delivers it by `T_solo`, automatically splices at the earliest collision
`t_hit = sInf { t ∈ [0, T_solo] | f₁ t = f₂ t }` so the faster robot completes delivery radially
outward at full speed `max v₁ v₂`. -/
public noncomputable def mkRelaySchedule (I : Instance) (O₁ O₂ : PlaneIsometry)
    (T_solo t_pick : ℝ) (htp_nn : 0 ≤ t_pick) (htp_le : t_pick ≤ T_solo)
    (f₁ f₂ : ℝ → Plane)
    (hf₁_zero : f₁ 0 = I.pos₁) (hf₂_zero : f₂ 0 = I.pos₂)
    (hf₁_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|)
    (hf₂_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|)
    (hf₁_pick : f₁ t_pick = I.source)
    (hf₁_deliv : I.radius ≤ dist (f₁ T_solo) I.source) : DeliverySchedule I := by
  classical
  let hT_nn : 0 ≤ T_solo := htp_nn.trans htp_le
  let b_pre : ℝ → Plane := fun t ↦ if t ≤ t_pick then I.source else f₁ t
  have hb_pre_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (b_pre t) (b_pre t') ≤ I.speed₁ * |t - t'| := by
    refine dist_le_of_split (c := t_pick) ?_ ?_
    · intro t ht t' ht'
      simp only [b_pre, ht.2, ht'.2, ↓reduceIte, dist_self]
      exact mul_nonneg I.speed₁_pos.le (abs_nonneg _)
    · intro t ht t' ht'
      have hb_eq : ∀ s ∈ Set.Icc t_pick T_solo, b_pre s = f₁ s := by
        intro s hs; dsimp only [b_pre]
        split_ifs with h
        · rw [le_antisymm h hs.1, hf₁_pick]
        · rfl
      rw [hb_eq t ht, hb_eq t' ht']
      exact hf₁_lip t ⟨htp_nn.trans ht.1, ht.2⟩ t' ⟨htp_nn.trans ht'.1, ht'.2⟩
  have hb_pre_no₁ : ∀ a c, 0 ≤ a → a ≤ c → c ≤ T_solo →
      (∀ t ∈ Set.Ioo a c, f₁ t ≠ b_pre t) → b_pre a = b_pre c := by
    intro a c _ hac _ hno
    rcases eq_or_lt_of_le hac with rfl | hlt
    · rfl
    · have hle : c ≤ t_pick := by
        by_contra hgt
        obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt (lt_of_not_ge hgt)
        exact hno m hm_mem (by simp [b_pre, not_le.mpr hm_gt])
      simp [b_pre, hac.trans hle, hle]
  let Hit : Set ℝ := { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }
  exact (
  if hHit : Hit.Nonempty then
    have hHit_closed : IsClosed Hit :=
      isClosed_eq_on_Icc (continuousOn_of_dist_le I.speed₁_pos.le hf₁_lip)
        (continuousOn_of_dist_le I.speed₂_pos.le hf₂_lip)
    have hHit_bdd : BddBelow Hit := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_hit : ℝ := sInf Hit
    have hth_mem : t_hit ∈ Hit := hHit_closed.csInf_mem hHit hHit_bdd
    have hth_nn : 0 ≤ t_hit := hth_mem.1.1
    have hth_le : t_hit ≤ T_solo := hth_mem.1.2
    let P : Plane := f₁ t_hit
    have hP_eq₂ : f₂ t_hit = P := hth_mem.2.symm
    let r : ℝ := dist P I.source
    let v_max : ℝ := max I.speed₁ I.speed₂
    have hv_max_pos : 0 < v_max := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
    let O_fast : PlaneIsometry := if I.speed₂ ≤ I.speed₁ then O₁ else O₂
    if hpick_le : t_pick ≤ t_hit then
      -- Collision occurs at or after pickup: bomb is at `P`, faster robot delivers radially out.
      let rem : ℝ := max 0 (I.radius - r)
      let t_end : ℝ := t_hit + rem / v_max
      have ht_end_ge : t_hit ≤ t_end := by
        have : 0 ≤ rem / v_max := div_nonneg (le_max_left _ _) hv_max_pos.le
        linarith
      let u : Plane := radialOutDir O_fast P I.source
      have hu : ‖u‖ = 1 := norm_radialOutDir O_fast P I.source
      let carry : ℝ → Plane := fun t ↦ P + (v_max * (t - t_hit)) • u
      have hcarry_lip : ∀ t t' : ℝ, dist (carry t) (carry t') ≤ v_max * |t - t'| := by
        intro t t'; dsimp only [carry]
        rw [dist_ray_points P u hu]
        have : v_max * (t - t_hit) - v_max * (t' - t_hit) = v_max * (t - t') := by ring
        rw [this, abs_mul, abs_of_pos hv_max_pos]
      let g₁ : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₁ t else if I.speed₂ ≤ I.speed₁ then carry t else P
      let g₂ : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₂ t else if I.speed₂ ≤ I.speed₁ then P else carry t
      let bg : ℝ → Plane := fun t ↦ if t ≤ t_hit then b_pre t else carry t
      have hbg_th : b_pre t_hit = P := by
        dsimp only [b_pre, P]
        split_ifs with h
        · rw [le_antisymm h hpick_le, hf₁_pick]
        · rfl
      have hg₁_lip : ∀ t ∈ Set.Icc 0 t_end, ∀ t' ∈ Set.Icc 0 t_end,
          dist (g₁ t) (g₁ t') ≤ I.speed₁ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [g₁, ht.2, ht'.2, ↓reduceIte]
          exact hf₁_lip t ⟨ht.1, ht.2.trans hth_le⟩ t' ⟨ht'.1, ht'.2.trans hth_le⟩
        · intro t ht t' ht'
          by_cases h12 : I.speed₂ ≤ I.speed₁
          · have hv_eq : v_max = I.speed₁ := max_eq_left h12
            have heq : ∀ s ∈ Set.Icc t_hit t_end, g₁ s = carry s := by
              intro s hs; dsimp only [g₁, carry]
              split_ifs with h
              · rw [le_antisymm h hs.1]; simp [P]
              · rfl
            rw [heq t ht, heq t' ht', ← hv_eq]
            exact hcarry_lip t t'
          · have heq : ∀ s ∈ Set.Icc t_hit t_end, g₁ s = P := by
              intro s hs; dsimp only [g₁]
              split_ifs with h
              · rw [le_antisymm h hs.1]
              · rfl
            rw [heq t ht, heq t' ht', dist_self]
            exact mul_nonneg I.speed₁_pos.le (abs_nonneg _)
      have hg₂_lip : ∀ t ∈ Set.Icc 0 t_end, ∀ t' ∈ Set.Icc 0 t_end,
          dist (g₂ t) (g₂ t') ≤ I.speed₂ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [g₂, ht.2, ht'.2, ↓reduceIte]
          exact hf₂_lip t ⟨ht.1, ht.2.trans hth_le⟩ t' ⟨ht'.1, ht'.2.trans hth_le⟩
        · intro t ht t' ht'
          by_cases h12 : I.speed₂ ≤ I.speed₁
          · have heq : ∀ s ∈ Set.Icc t_hit t_end, g₂ s = P := by
              intro s hs; dsimp only [g₂]
              split_ifs with h
              · rw [le_antisymm h hs.1]; exact hP_eq₂
              · rfl
            rw [heq t ht, heq t' ht', dist_self]
            exact mul_nonneg I.speed₂_pos.le (abs_nonneg _)
          · have hv_eq : v_max = I.speed₂ := max_eq_right (le_of_not_ge h12)
            have heq : ∀ s ∈ Set.Icc t_hit t_end, g₂ s = carry s := by
              intro s hs; dsimp only [g₂, carry]
              split_ifs with h
              · rw [le_antisymm h hs.1]; simp [hP_eq₂]
              · rfl
            rw [heq t ht, heq t' ht', ← hv_eq]
            exact hcarry_lip t t'
      have hbg_lip : ∀ t ∈ Set.Icc 0 t_end, ∀ t' ∈ Set.Icc 0 t_end,
          dist (bg t) (bg t') ≤ v_max * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [bg, ht.2, ht'.2, ↓reduceIte]
          exact (hb_pre_lip t ⟨ht.1, ht.2.trans hth_le⟩ t' ⟨ht'.1, ht'.2.trans hth_le⟩).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_hit t_end, bg s = carry s := by
            intro s hs; dsimp only [bg, carry]
            split_ifs with h
            · rw [le_antisymm h hs.1, hbg_th]; simp
            · rfl
          rw [heq t ht, heq t' ht']
          exact hcarry_lip t t'
      { time := t_end
        time_nonneg := hth_nn.trans ht_end_ge
        traj₁ := g₁
        traj₂ := g₂
        bomb := bg
        traj₁_zero := by simp [g₁, hth_nn, hf₁_zero]
        traj₂_zero := by simp [g₂, hth_nn, hf₂_zero]
        bomb_zero := by simp [bg, b_pre, hth_nn, htp_nn]
        delivered := by
          have hbg_end : bg t_end = carry t_end := by
            dsimp only [bg, carry]
            split_ifs with h
            · rw [le_antisymm h ht_end_ge, hbg_th]; simp
            · rfl
          rw [hbg_end]
          dsimp only [carry, t_end]
          have hcoef : v_max * (t_hit + rem / v_max - t_hit) = rem := by
            have hv' : v_max ≠ 0 := hv_max_pos.ne'; field_simp; ring
          rw [hcoef, dist_add_smul_radialOutDir O_fast P I.source (le_max_left _ _)]
          dsimp only [rem, r]
          linarith [le_max_right (0 : ℝ) (I.radius - dist P I.source)]
        traj₁_lip := hg₁_lip
        traj₂_lip := hg₂_lip
        bomb_lip_max := hbg_lip
        bomb_lip₁_of_no_r₂ := fun a c ha hac hc hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt_ac
          · simp
          · rcases le_total c t_hit with hcth | hthc
            · simp only [bg, hac.trans hcth, hcth, ↓reduceIte]
              have h := hb_pre_lip a ⟨ha, (hac.trans hcth).trans hth_le⟩ c
                ⟨ha.trans hac, hcth.trans hth_le⟩
              rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
            · rcases eq_or_lt_of_le hthc with rfl | hth_lt_c
              · simp only [bg, hac, le_rfl, ↓reduceIte]
                have h := hb_pre_lip a ⟨ha, hac.trans hth_le⟩ t_hit ⟨hth_nn, hth_le⟩
                rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
              · have h12 : I.speed₂ ≤ I.speed₁ := by
                  by_contra hlt
                  obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt_ac hth_lt_c
                  exact hno m hm_mem (by simp [g₂, bg, not_le.mpr hm_gt, hlt])
                have hv_eq : v_max = I.speed₁ := max_eq_left h12
                have h := hbg_lip a ⟨ha, hac.trans hc⟩ c ⟨ha.trans hac, hc⟩
                rw [hv_eq, abs_of_nonpos (sub_nonpos.mpr hac)] at h
                linarith
        bomb_lip₂_of_no_r₁ := fun a c ha hac hc hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt_ac
          · simp
          · rcases le_total c t_hit with hcth | hthc
            · have heq := hb_pre_no₁ a c ha hac (hcth.trans hth_le) fun t ht ↦ by
                have h1 := hno t ht
                have htle : t ≤ t_hit := ht.2.le.trans hcth
                simpa [g₁, bg, htle] using h1
              simp only [bg, hac.trans hcth, hcth, ↓reduceIte, heq, dist_self]
              exact mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)
            · rcases eq_or_lt_of_le hthc with rfl | hth_lt_c
              · have heq := hb_pre_no₁ a t_hit ha hac hth_le fun t ht ↦ by
                  have h1 := hno t ht
                  simpa [g₁, bg, ht.2.le] using h1
                simp only [bg, hac, le_rfl, ↓reduceIte, heq, dist_self]
                exact mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)
              · have h21 : ¬ I.speed₂ ≤ I.speed₁ := by
                  intro h12
                  obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt_ac hth_lt_c
                  exact hno m hm_mem (by simp [g₁, bg, not_le.mpr hm_gt, h12])
                have hv_eq : v_max = I.speed₂ := max_eq_right (le_of_not_ge h21)
                have h := hbg_lip a ⟨ha, hac.trans hc⟩ c ⟨ha.trans hac, hc⟩
                rw [hv_eq, abs_of_nonpos (sub_nonpos.mpr hac)] at h
                linarith
        bomb_const_of_no_robot := fun a c ha hac hc hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt
          · rfl
          · have hcth : c ≤ t_hit := by
              by_contra hgt
              obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt (lt_of_not_ge hgt)
              by_cases h12 : I.speed₂ ≤ I.speed₁
              · exact (hno m hm_mem).1 (by simp [g₁, bg, not_le.mpr hm_gt, h12])
              · exact (hno m hm_mem).2 (by simp [g₂, bg, not_le.mpr hm_gt, h12])
            simp only [bg, hac.trans hcth, hcth, ↓reduceIte]
            exact hb_pre_no₁ a c ha hac (hcth.trans hth_le) fun t ht ↦ by
              have h1 := (hno t ht).1
              have htle : t ≤ t_hit := ht.2.le.trans hcth
              simpa [g₁, bg, htle] using h1 }
    else
      -- Accidental collision before `t_pick`: bomb is still at `S`; faster goes `P → S → boundary`.
      have hth_lt_pick : t_hit < t_pick := lt_of_not_ge hpick_le
      let t_src : ℝ := t_hit + r / v_max
      let t_end : ℝ := t_src + I.radius / v_max
      have ht_src_ge : t_hit ≤ t_src := by
        have : 0 ≤ r / v_max := div_nonneg dist_nonneg hv_max_pos.le; linarith
      have ht_end_ge : t_src ≤ t_end := by
        have : 0 ≤ I.radius / v_max := div_nonneg I.radius_pos.le hv_max_pos.le; linarith
      let u : Plane := O_fast eastVec
      have hu : ‖u‖ = 1 := by rw [O_fast.norm_map, norm_eastVec]
      let go : ℝ → Plane := fun t ↦
        if t ≤ t_src then segTraj P I.source t_hit t_src t
        else I.source + (v_max * (t - t_src)) • u
      have hgo_th : go t_hit = P := by
        simp [go, ht_src_ge, segTraj_of_le le_rfl]
      have hgo_src : segTraj P I.source t_hit t_src t_src = I.source :=
        segTraj_right ht_src_ge fun h0 ↦ by
          have hr0 : r = 0 := by
            have : r / v_max = 0 := by dsimp only [t_src] at h0; linarith
            exact (div_eq_zero_iff.mp this).resolve_right hv_max_pos.ne'
          exact dist_eq_zero.mp hr0
      have hgo_lip : ∀ t ∈ Set.Icc t_hit t_end, ∀ t' ∈ Set.Icc t_hit t_end,
          dist (go t) (go t') ≤ v_max * |t - t'| := by
        refine dist_le_of_split (c := t_src) ?_ ?_
        · intro t ht t' ht'
          simp only [go, ht.2, ht'.2, ↓reduceIte]
          exact segTraj_lip hv_max_pos.le ht_src_ge (by
            have hv' : v_max ≠ 0 := hv_max_pos.ne'
            have heq : v_max * (t_src - t_hit) = dist P I.source := by
              dsimp only [t_src, r]; field_simp; ring
            exact heq.ge) t t'
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_src t_end, go s = I.source + (v_max * (s - t_src)) • u := by
            intro s hs; dsimp only [go]
            split_ifs with h
            · rw [le_antisymm h hs.1, hgo_src]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_ray_points I.source u hu]
          have : v_max * (t - t_src) - v_max * (t' - t_src) = v_max * (t - t') := by ring
          rw [this, abs_mul, abs_of_pos hv_max_pos]
      let g₁ : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₁ t else if I.speed₂ ≤ I.speed₁ then go t else P
      let g₂ : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₂ t else if I.speed₂ ≤ I.speed₁ then P else go t
      let bg : ℝ → Plane := fun t ↦
        if t ≤ t_src then I.source else I.source + (v_max * (t - t_src)) • u
      have hbg_lip : ∀ a c : ℝ, dist (bg a) (bg c) ≤ v_max * |a - c| := by
        have hmax : ∀ s, bg s = I.source + (v_max * max 0 (s - t_src)) • u := by
          intro s; dsimp only [bg]
          split_ifs with h
          · rw [max_eq_left (sub_nonpos.mpr h)]; simp
          · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
        intro a c
        rw [hmax a, hmax c, dist_ray_points I.source u hu]
        have h1 : v_max * max 0 (a - t_src) - v_max * max 0 (c - t_src) =
            v_max * (max 0 (a - t_src) - max 0 (c - t_src)) := by ring
        rw [h1, abs_mul, abs_of_pos hv_max_pos]
        have hm : |max 0 (a - t_src) - max 0 (c - t_src)| ≤ |(a - t_src) - (c - t_src)| := by
          simpa using abs_max_sub_max_le_max (0 : ℝ) (a - t_src) 0 (c - t_src)
        have hsub : (a - t_src) - (c - t_src) = a - c := by ring
        rw [hsub] at hm
        exact mul_le_mul_of_nonneg_left hm hv_max_pos.le
      have hg₁_lip : ∀ t ∈ Set.Icc 0 t_end, ∀ t' ∈ Set.Icc 0 t_end,
          dist (g₁ t) (g₁ t') ≤ I.speed₁ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [g₁, ht.2, ht'.2, ↓reduceIte]
          exact hf₁_lip t ⟨ht.1, ht.2.trans hth_le⟩ t' ⟨ht'.1, ht'.2.trans hth_le⟩
        · intro t ht t' ht'
          by_cases h12 : I.speed₂ ≤ I.speed₁
          · have hv_eq : v_max = I.speed₁ := max_eq_left h12
            have heq : ∀ s ∈ Set.Icc t_hit t_end, g₁ s = go s := by
              intro s hs; dsimp only [g₁]
              split_ifs with h
              · rw [le_antisymm h hs.1, hgo_th]
              · rfl
            rw [heq t ht, heq t' ht', ← hv_eq]
            exact hgo_lip t ht t' ht'
          · have heq : ∀ s ∈ Set.Icc t_hit t_end, g₁ s = P := by
              intro s hs; dsimp only [g₁]
              split_ifs with h
              · rw [le_antisymm h hs.1]
              · rfl
            rw [heq t ht, heq t' ht', dist_self]
            exact mul_nonneg I.speed₁_pos.le (abs_nonneg _)
      have hg₂_lip : ∀ t ∈ Set.Icc 0 t_end, ∀ t' ∈ Set.Icc 0 t_end,
          dist (g₂ t) (g₂ t') ≤ I.speed₂ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [g₂, ht.2, ht'.2, ↓reduceIte]
          exact hf₂_lip t ⟨ht.1, ht.2.trans hth_le⟩ t' ⟨ht'.1, ht'.2.trans hth_le⟩
        · intro t ht t' ht'
          by_cases h12 : I.speed₂ ≤ I.speed₁
          · have heq : ∀ s ∈ Set.Icc t_hit t_end, g₂ s = P := by
              intro s hs; dsimp only [g₂]
              split_ifs with h
              · rw [le_antisymm h hs.1]; exact hP_eq₂
              · rfl
            rw [heq t ht, heq t' ht', dist_self]
            exact mul_nonneg I.speed₂_pos.le (abs_nonneg _)
          · have hv_eq : v_max = I.speed₂ := max_eq_right (le_of_not_ge h12)
            have heq : ∀ s ∈ Set.Icc t_hit t_end, g₂ s = go s := by
              intro s hs; dsimp only [g₂]
              split_ifs with h
              · rw [le_antisymm h hs.1, hgo_th]; exact hP_eq₂
              · rfl
            rw [heq t ht, heq t' ht', ← hv_eq]
            exact hgo_lip t ht t' ht'
      { time := t_end
        time_nonneg := hth_nn.trans (ht_src_ge.trans ht_end_ge)
        traj₁ := g₁
        traj₂ := g₂
        bomb := bg
        traj₁_zero := by simp [g₁, hth_nn, hf₁_zero]
        traj₂_zero := by simp [g₂, hth_nn, hf₂_zero]
        bomb_zero := by simp [bg, hth_nn.trans ht_src_ge]
        delivered := by
          have hgt : ¬ t_end ≤ t_src :=
            not_le.mpr (by linarith [div_pos I.radius_pos hv_max_pos])
          dsimp only [bg]; simp only [hgt, ↓reduceIte]
          have hsub : v_max * (t_end - t_src) = I.radius := by
            dsimp only [t_end]; have hv' : v_max ≠ 0 := hv_max_pos.ne'; field_simp; ring
          rw [hsub, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
            abs_of_pos I.radius_pos]
        traj₁_lip := hg₁_lip
        traj₂_lip := hg₂_lip
        bomb_lip_max := fun t _ t' _ ↦ hbg_lip t t'
        bomb_lip₁_of_no_r₂ := fun a c _ hac _ hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt_ac
          · simp
          · rcases le_total c t_src with hc | hc
            · simp [bg, hac.trans hc, hc, mul_nonneg I.speed₁_pos.le (sub_nonneg.mpr hac)]
            · rcases eq_or_lt_of_le hc with rfl | hc_gt
              · simp [bg, hac, mul_nonneg I.speed₁_pos.le (sub_nonneg.mpr hac)]
              · have h12 : I.speed₂ ≤ I.speed₁ := by
                  by_contra hlt
                  obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt_ac hc_gt
                  have hm_gt_th : t_hit < m := lt_of_le_of_lt ht_src_ge hm_gt
                  exact hno m hm_mem (by
                    simp [g₂, go, bg, not_le.mpr hm_gt, not_le.mpr hm_gt_th, hlt])
                have hv_eq : v_max = I.speed₁ := max_eq_left h12
                have h := hbg_lip a c
                rw [hv_eq, abs_of_nonpos (sub_nonpos.mpr hac)] at h
                linarith
        bomb_lip₂_of_no_r₁ := fun a c _ hac _ hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt_ac
          · simp
          · rcases le_total c t_src with hc | hc
            · simp [bg, hac.trans hc, hc, mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)]
            · rcases eq_or_lt_of_le hc with rfl | hc_gt
              · simp [bg, hac, mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)]
              · have h21 : ¬ I.speed₂ ≤ I.speed₁ := by
                  intro h12
                  obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt_ac hc_gt
                  have hm_gt_th : t_hit < m := lt_of_le_of_lt ht_src_ge hm_gt
                  exact hno m hm_mem (by
                    simp [g₁, go, bg, not_le.mpr hm_gt, not_le.mpr hm_gt_th, h12])
                have hv_eq : v_max = I.speed₂ := max_eq_right (le_of_not_ge h21)
                have h := hbg_lip a c
                rw [hv_eq, abs_of_nonpos (sub_nonpos.mpr hac)] at h
                linarith
        bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt
          · rfl
          · have hc_le : c ≤ t_src := by
              by_contra hgt
              obtain ⟨m, hm_mem, hm_gt⟩ := exists_gt_in_Ioo hlt (lt_of_not_ge hgt)
              have hm_gt_th : t_hit < m := lt_of_le_of_lt ht_src_ge hm_gt
              by_cases h12 : I.speed₂ ≤ I.speed₁
              · exact (hno m hm_mem).1 (by
                  simp [g₁, go, bg, not_le.mpr hm_gt, not_le.mpr hm_gt_th, h12])
              · exact (hno m hm_mem).2 (by
                  simp [g₂, go, bg, not_le.mpr hm_gt, not_le.mpr hm_gt_th, h12])
            simp [bg, hac.trans hc_le, hc_le] }
  else
    -- No collision on `[0, T_solo]`: execute the solo schedule directly.
    { time := T_solo
      time_nonneg := hT_nn
      traj₁ := f₁
      traj₂ := f₂
      bomb := b_pre
      traj₁_zero := hf₁_zero
      traj₂_zero := hf₂_zero
      bomb_zero := by simp [b_pre, htp_nn]
      delivered := by
        have hbT : b_pre T_solo = f₁ T_solo := by
          dsimp only [b_pre]; split_ifs with h
          · rw [le_antisymm h htp_le, hf₁_pick]
          · rfl
        rw [hbT]; exact hf₁_deliv
      traj₁_lip := hf₁_lip
      traj₂_lip := hf₂_lip
      bomb_lip_max := fun t ht t' ht' ↦
        (hb_pre_lip t ht t' ht').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      bomb_lip₁_of_no_r₂ := fun a c ha hac hc _ ↦ by
        have h := hb_pre_lip a ⟨ha, hac.trans hc⟩ c ⟨ha.trans hac, hc⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h; linarith
      bomb_lip₂_of_no_r₁ := fun a c ha hac hc hno ↦ by
        rw [hb_pre_no₁ a c ha hac hc hno, dist_self]
        exact mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hac)
      bomb_const_of_no_robot := fun a c ha hac hc hno ↦
        hb_pre_no₁ a c ha hac hc fun t ht ↦ (hno t ht).1 })

/-- Before any time `t₀` with no robot collision on `[0, t₀)`, `mkRelaySchedule` agrees
identically with the pre-collision trajectories `f₁, f₂` and `b_pre`. -/
public lemma mkRelaySchedule_eq_before_hit {I : Instance} {O₁ O₂ : PlaneIsometry}
    {T_solo t_pick : ℝ} {htp_nn : 0 ≤ t_pick} {htp_le : t_pick ≤ T_solo}
    {f₁ f₂ : ℝ → Plane}
    {hf₁_zero : f₁ 0 = I.pos₁} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|}
    {hf₁_pick : f₁ t_pick = I.source}
    {hf₁_deliv : I.radius ≤ dist (f₁ T_solo) I.source}
    {t₀ : ℝ}
    (hno : ∀ t ∈ Set.Ico 0 t₀,
      (mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂ hf₁_zero hf₂_zero
        hf₁_lip hf₂_lip hf₁_pick hf₁_deliv).traj₁ t ≠
      (mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂ hf₁_zero hf₂_zero
        hf₁_lip hf₂_lip hf₁_pick hf₁_deliv).traj₂ t) :
    ∀ t ∈ Set.Icc 0 t₀,
      (mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂ hf₁_zero hf₂_zero
        hf₁_lip hf₂_lip hf₁_pick hf₁_deliv).traj₁ t = f₁ t ∧
      (mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂ hf₁_zero hf₂_zero
        hf₁_lip hf₂_lip hf₁_pick hf₁_deliv).traj₂ t = f₂ t ∧
      (mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂ hf₁_zero hf₂_zero
        hf₁_lip hf₂_lip hf₁_pick hf₁_deliv).bomb t = (if t ≤ t_pick then I.source else f₁ t) := by
  classical
  unfold mkRelaySchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hHit : { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }.Nonempty
  · simp only [hHit, ↓reduceDIte] at hno ⊢
    have hHit_closed : IsClosed { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } :=
      isClosed_eq_on_Icc (continuousOn_of_dist_le I.speed₁_pos.le hf₁_lip)
        (continuousOn_of_dist_le I.speed₂_pos.le hf₂_lip)
    have hHit_bdd : BddBelow { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_hit := sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }
    have hth_mem : t_hit ∈ { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } :=
      hHit_closed.csInf_mem hHit hHit_bdd
    by_cases hpick : t_pick ≤ t_hit
    · simp only [show t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } from hpick,
        ↓reduceDIte] at hno ⊢
      have ht₀_le : t₀ ≤ t_hit := by
        by_contra hlt
        have hth_lt : t_hit < t₀ := lt_of_not_ge hlt
        exact hno t_hit ⟨hth_mem.1.1, hth_lt⟩ (by simpa [t_hit] using hth_mem.2)
      intro t ht
      have htle : t ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } := ht.2.trans ht₀_le
      simp only [htle, ↓reduceIte, and_self]
    · simp only [show ¬ t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } from hpick,
        ↓reduceDIte] at hno ⊢
      have ht₀_le : t₀ ≤ t_hit := by
        by_contra hlt
        have hth_lt : t_hit < t₀ := lt_of_not_ge hlt
        exact hno t_hit ⟨hth_mem.1.1, hth_lt⟩ (by simpa [t_hit] using hth_mem.2)
      have hth_lt_pick : t_hit < t_pick := lt_of_not_ge hpick
      intro t ht
      have htle : t ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } := ht.2.trans ht₀_le
      have htle_pick : t ≤ t_pick := (ht.2.trans ht₀_le).trans hth_lt_pick.le
      have htle_src : t ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } +
          dist (f₁ (sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t })) I.source /
            max I.speed₁ I.speed₂ := by
        have : 0 ≤ dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂ :=
          div_nonneg dist_nonneg (lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)).le
        change t ≤ t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂
        linarith [ht.2.trans ht₀_le]
      simp only [htle, htle_pick, htle_src, ↓reduceIte, and_self]
  · simp only [hHit, ↓reduceDIte]
    intro t _; exact ⟨trivial, trivial, trivial⟩

/-- Exact rigid-motion equivariance of `mkRelaySchedule`. -/
public lemma mkRelaySchedule_transform {I : Instance} {O₁ O₂ Q : PlaneIsometry} {S' : Plane}
    {T_solo t_pick : ℝ} {htp_nn : 0 ≤ t_pick} {htp_le : t_pick ≤ T_solo}
    {f₁ f₂ f₁' f₂' : ℝ → Plane}
    {hf₁_zero : f₁ 0 = I.pos₁} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|}
    {hf₁_pick : f₁ t_pick = I.source}
    {hf₁_deliv : I.radius ≤ dist (f₁ T_solo) I.source}
    {hf₁'_zero : f₁' 0 = (I.transform S' Q).pos₁}
    {hf₂'_zero : f₂' 0 = (I.transform S' Q).pos₂}
    {hf₁'_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₁' t) (f₁' t') ≤ (I.transform S' Q).speed₁ * |t - t'|}
    {hf₂'_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₂' t) (f₂' t') ≤ (I.transform S' Q).speed₂ * |t - t'|}
    {hf₁'_pick : f₁' t_pick = (I.transform S' Q).source}
    {hf₁'_deliv : (I.transform S' Q).radius ≤ dist (f₁' T_solo) (I.transform S' Q).source}
    (hf₁_eq : ∀ t, f₁' t = S' + Q (f₁ t - I.source))
    (hf₂_eq : ∀ t, f₂' t = S' + Q (f₂ t - I.source)) :
    let sch := mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂
      hf₁_zero hf₂_zero hf₁_lip hf₂_lip hf₁_pick hf₁_deliv
    let sch' := mkRelaySchedule (I.transform S' Q) (O₁.trans Q) (O₂.trans Q)
      T_solo t_pick htp_nn htp_le f₁' f₂'
      hf₁'_zero hf₂'_zero hf₁'_lip hf₂'_lip hf₁'_pick hf₁'_deliv
    sch'.time = sch.time ∧
    (∀ t, sch'.traj₁ t = S' + Q (sch.traj₁ t - I.source) ∧
          sch'.traj₂ t = S' + Q (sch.traj₂ t - I.source) ∧
          sch'.bomb t = S' + Q (sch.bomb t - I.source)) := by
  classical
  have hHit_eq : { t ∈ Set.Icc 0 T_solo | f₁' t = f₂' t } =
      { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } := by
    ext t
    simp only [Set.mem_ofPred_eq, hf₁_eq, hf₂_eq]
    constructor <;> rintro ⟨ht, heq⟩ <;> refine ⟨ht, ?_⟩
    · have h1 : Q (f₁ t - I.source) = Q (f₂ t - I.source) := add_left_cancel heq
      have h2 : f₁ t - I.source = f₂ t - I.source := Q.injective h1
      exact sub_left_inj.mp h2
    · rw [heq]
  have hOfast : (if I.speed₂ ≤ I.speed₁ then O₁.trans Q else O₂.trans Q) =
      (if I.speed₂ ≤ I.speed₁ then O₁ else O₂).trans Q := by
    split_ifs <;> rfl
  unfold mkRelaySchedule
  simp only [Instance.transform_source, Instance.transform_radius, Instance.transform_speed₁,
    Instance.transform_speed₂]
  have ht_hit_eq : sInf { t ∈ Set.Icc 0 T_solo | f₁' t = f₂' t } =
      sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } := congrArg sInf hHit_eq
  by_cases hHit : { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }.Nonempty
  · have hHit' : { t ∈ Set.Icc 0 T_solo | f₁' t = f₂' t }.Nonempty := by rwa [hHit_eq]
    simp only [hHit, hHit', ↓reduceDIte]
    by_cases hpick : t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }
    · have hpick' : t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁' t = f₂' t } := by
        rw [ht_hit_eq]; exact hpick
      simp only [hpick, hpick', ↓reduceDIte]
      rw [ht_hit_eq]
      set t_hit := sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }
      have hP' : f₁' t_hit = S' + Q (f₁ t_hit - I.source) := hf₁_eq t_hit
      have hr' : dist (f₁' t_hit) S' = dist (f₁ t_hit) I.source := by
        rw [hP']; simp [dist_eq_norm, -map_sub]
      have hu' : radialOutDir (if I.speed₂ ≤ I.speed₁ then O₁.trans Q else O₂.trans Q)
          (f₁' t_hit) S' =
          Q (radialOutDir (if I.speed₂ ≤ I.speed₁ then O₁ else O₂) (f₁ t_hit) I.source) := by
        rw [hOfast, hP', radialOutDir_transform]
      have hcarry' : ∀ t,
          f₁' t_hit + (max I.speed₁ I.speed₂ * (t - t_hit)) •
            radialOutDir (if I.speed₂ ≤ I.speed₁ then O₁.trans Q else O₂.trans Q) (f₁' t_hit) S' =
          S' + Q (f₁ t_hit + (max I.speed₁ I.speed₂ * (t - t_hit)) •
            radialOutDir (if I.speed₂ ≤ I.speed₁ then O₁ else O₂) (f₁ t_hit) I.source -
              I.source) := by
        intro t
        rw [hu', hP', add_assoc, ← map_smul, ← map_add]
        congr 2; abel
      refine ⟨(by rw [hr']), fun t ↦ ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte]
          split_ifs
          · exact hf₁_eq t
          · have hc := hcarry' t; simp only [h12, ↓reduceIte] at hc; exact hc
        · simp only [h12, ↓reduceIte]
          split_ifs
          · exact hf₁_eq t
          · exact hP'
      · by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte]
          split_ifs
          · exact hf₂_eq t
          · exact hP'
        · simp only [h12, ↓reduceIte]
          split_ifs
          · exact hf₂_eq t
          · have hc := hcarry' t; simp only [h12, ↓reduceIte] at hc; exact hc
      · by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte]
          split_ifs
          · simp
          · exact hf₁_eq t
          · have hc := hcarry' t; simp only [h12, ↓reduceIte] at hc; exact hc
        · simp only [h12, ↓reduceIte]
          split_ifs
          · simp
          · exact hf₁_eq t
          · have hc := hcarry' t; simp only [h12, ↓reduceIte] at hc; exact hc
    · have hpick' : ¬ t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁' t = f₂' t } := by
        rw [ht_hit_eq]; exact hpick
      simp only [hpick, hpick', ↓reduceDIte]
      rw [ht_hit_eq]
      set t_hit := sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }
      have hP' : f₁' t_hit = S' + Q (f₁ t_hit - I.source) := hf₁_eq t_hit
      have hr' : dist (f₁' t_hit) S' = dist (f₁ t_hit) I.source := by
        rw [hP']; simp [dist_eq_norm, -map_sub]
      have hu' : (if I.speed₂ ≤ I.speed₁ then O₁.trans Q else O₂.trans Q) eastVec =
          Q ((if I.speed₂ ≤ I.speed₁ then O₁ else O₂) eastVec) := by
        rw [hOfast]; rfl
      refine ⟨(by rw [hr']), fun t ↦ ?_⟩
      have hseg' : segTraj (f₁' t_hit) S' t_hit
          (t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂) t =
          S' + Q (segTraj (f₁ t_hit) I.source t_hit
            (t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂) t - I.source) := by
        rw [hP']
        simpa using segTraj_transform Q (f₁ t_hit) I.source I.source S' t_hit
          (t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂) t
      have hray' : S' + (max I.speed₁ I.speed₂ *
            (t - (t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂))) •
            (if I.speed₂ ≤ I.speed₁ then O₁.trans Q else O₂.trans Q) eastVec =
          S' + Q (I.source + (max I.speed₁ I.speed₂ *
            (t - (t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂))) •
            (if I.speed₂ ≤ I.speed₁ then O₁ else O₂) eastVec - I.source) := by
        rw [hu', add_sub_cancel_left, map_smul]
      refine ⟨?_, ?_, ?_⟩
      · by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte]
          rw [hr']
          split_ifs
          · exact hf₁_eq t
          · exact hseg'
          · have hr := hray'; simp only [h12, ↓reduceIte] at hr; exact hr
        · simp only [h12, ↓reduceIte]
          split_ifs
          · exact hf₁_eq t
          · exact hP'
      · by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte]
          split_ifs
          · exact hf₂_eq t
          · exact hP'
        · simp only [h12, ↓reduceIte]
          rw [hr']
          split_ifs
          · exact hf₂_eq t
          · exact hseg'
          · have hr := hray'; simp only [h12, ↓reduceIte] at hr; exact hr
      · rw [hr']
        by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte]
          split_ifs
          · simp
          · have hr := hray'; simp only [h12, ↓reduceIte] at hr; exact hr
        · simp only [h12, ↓reduceIte]
          split_ifs
          · simp
          · have hr := hray'; simp only [h12, ↓reduceIte] at hr; exact hr
  · have hHit' : ¬ { t ∈ Set.Icc 0 T_solo | f₁' t = f₂' t }.Nonempty := by rwa [hHit_eq]
    simp only [hHit, hHit', ↓reduceDIte]
    refine ⟨trivial, fun t ↦ ⟨hf₁_eq t, hf₂_eq t, ?_⟩⟩
    split_ifs
    · simp
    · exact hf₁_eq t

/-- Characterization of `mkRelaySchedule`'s delivery time and earliest collision point. -/
public lemma mkRelaySchedule_time_cases {I : Instance} {O₁ O₂ : PlaneIsometry}
    {T_solo t_pick : ℝ} {htp_nn : 0 ≤ t_pick} {htp_le : t_pick ≤ T_solo}
    {f₁ f₂ : ℝ → Plane}
    {hf₁_zero : f₁ 0 = I.pos₁} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|}
    {hf₁_pick : f₁ t_pick = I.source}
    {hf₁_deliv : I.radius ≤ dist (f₁ T_solo) I.source} :
    let S := mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂
      hf₁_zero hf₂_zero hf₁_lip hf₂_lip hf₁_pick hf₁_deliv
    ((∀ t ∈ Set.Icc 0 T_solo, f₁ t ≠ f₂ t) ∧ S.time = T_solo) ∨
    (∃ t_hit ∈ Set.Icc 0 T_solo,
      f₁ t_hit = f₂ t_hit ∧
      (∀ t ∈ Set.Icc 0 T_solo, f₁ t = f₂ t → t_hit ≤ t) ∧
      t_hit ≤ S.time ∧ S.traj₁ t_hit = f₁ t_hit ∧ S.traj₂ t_hit = f₂ t_hit ∧
      ((t_pick ≤ t_hit ∧
        S.time = t_hit + max 0 (I.radius - dist (f₁ t_hit) I.source) / max I.speed₁ I.speed₂) ∨
       (t_hit < t_pick ∧
        S.time = t_hit + (dist (f₁ t_hit) I.source + I.radius) / max I.speed₁ I.speed₂))) := by
  classical
  dsimp only
  unfold mkRelaySchedule
  dsimp only
  by_cases hHit : { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }.Nonempty
  · simp only [hHit, ↓reduceDIte]
    have hHit_closed : IsClosed { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } :=
      isClosed_eq_on_Icc (continuousOn_of_dist_le I.speed₁_pos.le hf₁_lip)
        (continuousOn_of_dist_le I.speed₂_pos.le hf₂_lip)
    have hHit_bdd : BddBelow { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_hit := sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t }
    have hth_mem : t_hit ∈ { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } :=
      hHit_closed.csInf_mem hHit hHit_bdd
    have hv_pos : 0 < max I.speed₁ I.speed₂ := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
    by_cases hpick : t_pick ≤ t_hit
    · simp only [show t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } from hpick, ↓reduceDIte]
      right
      refine ⟨t_hit, hth_mem.1, hth_mem.2, fun t ht heq ↦ csInf_le hHit_bdd ⟨ht, heq⟩, ?_,
        by simp [t_hit], by simp [t_hit], Or.inl ⟨hpick, rfl⟩⟩
      have : 0 ≤ max 0 (I.radius - dist (f₁ t_hit) I.source) / max I.speed₁ I.speed₂ :=
        div_nonneg (le_max_left _ _) hv_pos.le
      change t_hit ≤ t_hit + max 0 (I.radius - dist (f₁ t_hit) I.source) / max I.speed₁ I.speed₂
      linarith
    · simp only [show ¬ t_pick ≤ sInf { t ∈ Set.Icc 0 T_solo | f₁ t = f₂ t } from hpick,
        ↓reduceDIte]
      right
      refine ⟨t_hit, hth_mem.1, hth_mem.2, fun t ht heq ↦ csInf_le hHit_bdd ⟨ht, heq⟩, ?_,
        by simp [t_hit], by simp [t_hit], Or.inr ⟨lt_of_not_ge hpick, by
          change t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂ +
            I.radius / max I.speed₁ I.speed₂ = _
          ring⟩⟩
      have h1 : 0 ≤ dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂ :=
        div_nonneg dist_nonneg hv_pos.le
      have h2 : 0 ≤ I.radius / max I.speed₁ I.speed₂ := div_nonneg I.radius_pos.le hv_pos.le
      change t_hit ≤ t_hit + dist (f₁ t_hit) I.source / max I.speed₁ I.speed₂ +
        I.radius / max I.speed₁ I.speed₂
      linarith
  · simp only [hHit, ↓reduceDIte]
    left
    exact ⟨fun t ht heq ↦ hHit ⟨t, ht, heq⟩, trivial⟩

/-- Additional trajectory properties around the earliest collision time `t_hit` of
`mkRelaySchedule`: before `t_hit` the two trajectories are distinct, and after `t_hit` (when
`t_pick ≤ t_hit` and `I.speed₁ < I.speed₂`) robot 1 stays stationary at `f₁ t_hit`. -/
public lemma mkRelaySchedule_hit_traj_props {I : Instance} {O₁ O₂ : PlaneIsometry}
    {T_solo t_pick t_hit : ℝ} {htp_nn : 0 ≤ t_pick} {htp_le : t_pick ≤ T_solo}
    {f₁ f₂ : ℝ → Plane}
    {hf₁_zero : f₁ 0 = I.pos₁} {hf₂_zero : f₂ 0 = I.pos₂}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|}
    {hf₂_lip : ∀ t ∈ Set.Icc 0 T_solo, ∀ t' ∈ Set.Icc 0 T_solo,
      dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'|}
    {hf₁_pick : f₁ t_pick = I.source}
    {hf₁_deliv : I.radius ≤ dist (f₁ T_solo) I.source}
    (hth_mem : t_hit ∈ Set.Icc 0 T_solo) (hth_col : f₁ t_hit = f₂ t_hit)
    (hth_min : ∀ t ∈ Set.Icc 0 T_solo, f₁ t = f₂ t → t_hit ≤ t) :
    let S := mkRelaySchedule I O₁ O₂ T_solo t_pick htp_nn htp_le f₁ f₂
      hf₁_zero hf₂_zero hf₁_lip hf₂_lip hf₁_pick hf₁_deliv
    (∀ s ∈ Set.Ico 0 t_hit, S.traj₁ s ≠ S.traj₂ s) ∧
    (t_pick ≤ t_hit → I.speed₁ < I.speed₂ → ∀ t, t_hit < t → S.traj₁ t = f₁ t_hit) := by
  classical
  dsimp only
  unfold mkRelaySchedule
  dsimp only
  have hHit : { u ∈ Set.Icc 0 T_solo | f₁ u = f₂ u }.Nonempty := ⟨t_hit, hth_mem, hth_col⟩
  have hHit_bdd : BddBelow { u ∈ Set.Icc 0 T_solo | f₁ u = f₂ u } := ⟨0, fun u hu ↦ hu.1.1⟩
  have ht_eq : sInf { u ∈ Set.Icc 0 T_solo | f₁ u = f₂ u } = t_hit :=
    le_antisymm (csInf_le hHit_bdd ⟨hth_mem, hth_col⟩)
      (le_csInf hHit fun u hu ↦ hth_min u hu.1 hu.2)
  simp only [hHit, ↓reduceDIte]
  constructor
  · intro s hs hcol_s
    have hs_in : s ∈ Set.Icc 0 T_solo := ⟨hs.1, hs.2.le.trans hth_mem.2⟩
    have hs_le : s ≤ sInf { u ∈ Set.Icc 0 T_solo | f₁ u = f₂ u } := ht_eq.symm ▸ hs.2.le
    by_cases hpick : t_pick ≤ sInf { u ∈ Set.Icc 0 T_solo | f₁ u = f₂ u }
    · simp only [hpick, ↓reduceDIte, hs_le, ↓reduceIte] at hcol_s
      exact absurd (hth_min s hs_in hcol_s) (not_le.mpr hs.2)
    · simp only [hpick, ↓reduceDIte, hs_le, ↓reduceIte] at hcol_s
      exact absurd (hth_min s hs_in hcol_s) (not_le.mpr hs.2)
  · intro hpick hv t hgt
    have hpick' : t_pick ≤ sInf { u ∈ Set.Icc 0 T_solo | f₁ u = f₂ u } := ht_eq.symm ▸ hpick
    have hnot_le : ¬ t ≤ t_hit := not_le.mpr hgt
    have hnot_v : ¬ I.speed₂ ≤ I.speed₁ := not_le.mpr hv
    simp only [hpick', ↓reduceDIte]
    simp only [ht_eq, hnot_v, hnot_le, ↓reduceIte]

/-- Rigid-motion equivariance of `waitThenRay`. -/
public lemma waitThenRay_transform (Q : PlaneIsometry) (p S u S' : Plane) (v t_rel t : ℝ) :
    waitThenRay (S' + Q (p - S)) S' (Q u) v t_rel t = S' + Q (waitThenRay p S u v t_rel t - S) := by
  unfold waitThenRay
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  simp only [hd]
  split_ifs
  · simpa using segTraj_transform Q p S S S' 0 (dist p S / v) t
  · simp
  · rw [add_sub_cancel_left, map_smul]


end Papers.arxiv_2210_04080
end
