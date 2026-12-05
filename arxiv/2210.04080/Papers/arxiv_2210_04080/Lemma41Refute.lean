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

public import Papers.arxiv_2210_04080.NoAxisVisible

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Refutation of Lemma 4.1 (`lm:meet_at_source`) in the `NoAxis / VisibleBoundary` Model

This module gives a constructive disproof of Lemma 4.1 (`lm:meet_at_source`, `main.tex:392-417`)
of `arXiv:2210.04080`: `circleRendezvousAlg` is a valid `NoAxisVisibleAlg` with constant
competitive ratio `(5 / 4) * (1 + √2)` for which, on the slow-at-source instance
`D = 1, d₁ = 0, v₁ = 1, d₂ = 155, v₂ = 100`, the two robots meet strictly away from `S` (and never
at `S`) under every pair of disoriented local frames `O₁, O₂ : O(2)`.

## Main definitions

- `circleSoloTraj`, `circleSearchTraj`: pre-collision trajectories pausing/circling on `r = D / 2`.
- `circleRendezvousSchedule`, `circleRendezvousAlg`: constant-competitive `NoAxisVisibleAlg`.

## Main results

- `circleRendezvousAlg_competitive`: competitive ratio at most `(5 / 4) * (1 + √2)`.
- `refute_lemma_meet_at_source`: disproof of Lemma 4.1 (`lm:meet_at_source`) on standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2210_04080

/-- Pre-collision solo carrier trajectory of `circleRendezvousAlg`: move to `S`, wait `D / v` at
`S`, walk straight along `O eastVec` to radius `D / 2`, wait `D / (2 v)` at radius `D / 2`, then
walk straight to radius `D`. Total solo delivery time is `d/v + 5D/(2v)`. -/
public noncomputable def circleSoloTraj (p S : Plane) (O : PlaneIsometry) (D v t : ℝ) : Plane :=
  let t_arr := dist p S / v
  let w := t_arr + D / v
  let t_m1 := w + D / (2 * v)
  let t_m2 := w + D / v
  if t ≤ t_arr then segTraj p S 0 t_arr t
  else if t ≤ w then S
  else if t ≤ t_m1 then S + (v * (t - w)) • O eastVec
  else if t ≤ t_m2 then S + (D / 2) • O eastVec
  else S + (D / 2 + v * (t - t_m2)) • O eastVec

/-- Pre-collision search trajectory of `circleRendezvousAlg` when the bomb is already gone at `S`:
move to `S`, walk along `O eastVec` to radius `D / 2`, circle radius `D / 2` for one full `2π`
revolution, then stay stationary at `S + (D / 2) • O eastVec`. -/
public noncomputable def circleSearchTraj (p S : Plane) (O : PlaneIsometry) (D v t : ℝ) : Plane :=
  let t_arr := dist p S / v
  let t_rad := t_arr + D / (2 * v)
  let t_cir := t_rad + Real.pi * D / v
  if t ≤ t_arr then segTraj p S 0 t_arr t
  else if t ≤ t_rad then S + (v * (t - t_arr)) • O eastVec
  else if t ≤ t_cir then S + O (circleTraj (D / 2) v t_rad 0 t)
  else S + (D / 2) • O eastVec

private lemma circleSoloTraj_zero {p S : Plane} {O : PlaneIsometry} {D v : ℝ} (hv : 0 < v) :
    circleSoloTraj p S O D v 0 = p := by
  unfold circleSoloTraj
  have h0 : (0 : ℝ) ≤ dist p S / v := div_nonneg dist_nonneg hv.le
  simp only [h0, ↓reduceIte, segTraj_of_le le_rfl]

private lemma circleSearchTraj_zero {p S : Plane} {O : PlaneIsometry} {D v : ℝ} (hv : 0 < v) :
    circleSearchTraj p S O D v 0 = p := by
  unfold circleSearchTraj
  have h0 : (0 : ℝ) ≤ dist p S / v := div_nonneg dist_nonneg hv.le
  simp only [h0, ↓reduceIte, segTraj_of_le le_rfl]

private lemma circleSoloTraj_lip {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    ∀ t ∈ Set.Icc 0 (dist p S / v + 5 * D / (2 * v)),
    ∀ t' ∈ Set.Icc 0 (dist p S / v + 5 * D / (2 * v)),
      dist (circleSoloTraj p S O D v t) (circleSoloTraj p S O D v t') ≤ v * |t - t'| := by
  let t_arr := dist p S / v
  let w := t_arr + D / v
  let t_m1 := w + D / (2 * v)
  let t_m2 := w + D / v
  let T := t_arr + 5 * D / (2 * v)
  have ht_arr_nn : 0 ≤ t_arr := div_nonneg dist_nonneg hv.le
  have h1 : t_arr < w := by linarith [div_pos hD hv]
  have h2 : w < t_m1 := by linarith [div_pos hD (by linarith : 0 < 2 * v)]
  have h3 : t_m1 < t_m2 := by
    have : D / (2 * v) < D / v := by
      have hv' : v ≠ 0 := hv.ne'; field_simp; linarith
    linarith
  have hu : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
  have hval_arr : segTraj p S 0 t_arr t_arr = S :=
    segTraj_right ht_arr_nn fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  have hval_m1 : v * (t_m1 - w) = D / 2 := by
    dsimp only [t_m1]; have hv' : v ≠ 0 := hv.ne'; field_simp; ring
  refine dist_le_of_split (c := t_arr) ?_ (dist_le_of_split (c := w) ?_
    (dist_le_of_split (c := t_m1) ?_ (dist_le_of_split (c := t_m2) ?_ ?_)))
  · intro t ht t' ht'
    have ht1 : t ≤ dist p S / v := ht.2
    have ht'1 : t' ≤ dist p S / v := ht'.2
    unfold circleSoloTraj
    simp only [ht1, ht'1, ↓reduceIte]
    exact segTraj_lip hv.le ht_arr_nn (by
      have hv' : v ≠ 0 := hv.ne'
      simp only [sub_zero]; rw [mul_div_cancel₀ _ hv']) t t'
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc t_arr w, circleSoloTraj p S O D v s = S := by
      intro s hs; unfold circleSoloTraj
      change (if s ≤ t_arr then segTraj p S 0 t_arr s
        else if s ≤ w then S
        else if s ≤ t_m1 then S + (v * (s - w)) • O eastVec
        else if s ≤ t_m2 then S + (D / 2) • O eastVec
        else S + (D / 2 + v * (s - t_m2)) • O eastVec) = S
      by_cases ha : s ≤ t_arr
      · simp only [ha, ↓reduceIte]
        rw [le_antisymm ha hs.1, hval_arr]
      · simp only [ha, hs.2, ↓reduceIte]
    rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc w t_m1,
        circleSoloTraj p S O D v s = S + (v * (s - w)) • O eastVec := by
      intro s hs; unfold circleSoloTraj
      change (if s ≤ t_arr then segTraj p S 0 t_arr s
        else if s ≤ w then S
        else if s ≤ t_m1 then S + (v * (s - w)) • O eastVec
        else if s ≤ t_m2 then S + (D / 2) • O eastVec
        else S + (D / 2 + v * (s - t_m2)) • O eastVec) = _
      have ha : ¬ s ≤ t_arr := not_le.mpr (lt_of_lt_of_le h1 hs.1)
      by_cases hw : s ≤ w
      · simp only [ha, hw, ↓reduceIte]
        have hse : s = w := le_antisymm hw hs.1
        rw [hse]; simp
      · simp only [ha, hw, hs.2, ↓reduceIte]
    rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu]
    have : v * (t - w) - v * (t' - w) = v * (t - t') := by ring
    rw [this, abs_mul, abs_of_pos hv]
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc t_m1 t_m2,
        circleSoloTraj p S O D v s = S + (D / 2) • O eastVec := by
      intro s hs; unfold circleSoloTraj
      change (if s ≤ t_arr then segTraj p S 0 t_arr s
        else if s ≤ w then S
        else if s ≤ t_m1 then S + (v * (s - w)) • O eastVec
        else if s ≤ t_m2 then S + (D / 2) • O eastVec
        else S + (D / 2 + v * (s - t_m2)) • O eastVec) = _
      have ha : ¬ s ≤ t_arr := not_le.mpr (lt_of_lt_of_le (lt_trans h1 h2) hs.1)
      have hw : ¬ s ≤ w := not_le.mpr (lt_of_lt_of_le h2 hs.1)
      by_cases hm1 : s ≤ t_m1
      · simp only [ha, hw, hm1, ↓reduceIte]
        have hse : s = t_m1 := le_antisymm hm1 hs.1
        rw [hse, hval_m1]
      · simp only [ha, hw, hm1, hs.2, ↓reduceIte]
    rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc t_m2 T,
        circleSoloTraj p S O D v s = S + (D / 2 + v * (s - t_m2)) • O eastVec := by
      intro s hs; unfold circleSoloTraj
      change (if s ≤ t_arr then segTraj p S 0 t_arr s
        else if s ≤ w then S
        else if s ≤ t_m1 then S + (v * (s - w)) • O eastVec
        else if s ≤ t_m2 then S + (D / 2) • O eastVec
        else S + (D / 2 + v * (s - t_m2)) • O eastVec) = _
      have ha : ¬ s ≤ t_arr := not_le.mpr (lt_of_lt_of_le (lt_trans (lt_trans h1 h2) h3) hs.1)
      have hw : ¬ s ≤ w := not_le.mpr (lt_of_lt_of_le (lt_trans h2 h3) hs.1)
      have hm1 : ¬ s ≤ t_m1 := not_le.mpr (lt_of_lt_of_le h3 hs.1)
      by_cases hm2 : s ≤ t_m2
      · simp only [ha, hw, hm1, hm2, ↓reduceIte]
        have hse : s = t_m2 := le_antisymm hm2 hs.1
        rw [hse]; simp
      · simp only [ha, hw, hm1, hm2, ↓reduceIte]
    rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu]
    have : (D / 2 + v * (t - t_m2)) - (D / 2 + v * (t' - t_m2)) = v * (t - t') := by ring
    rw [this, abs_mul, abs_of_pos hv]

private lemma circleSearchTraj_lip {p S : Plane} {O : PlaneIsometry} {D v T : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      dist (circleSearchTraj p S O D v t) (circleSearchTraj p S O D v t') ≤ v * |t - t'| := by
  let t_arr := dist p S / v
  let t_rad := t_arr + D / (2 * v)
  let t_cir := t_rad + Real.pi * D / v
  have ht_arr_nn : 0 ≤ t_arr := div_nonneg dist_nonneg hv.le
  have h1 : t_arr < t_rad := by linarith [div_pos hD (by linarith : 0 < 2 * v)]
  have h2 : t_rad < t_cir := by linarith [div_pos (mul_pos Real.pi_pos hD) hv]
  have hu : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
  have hval_arr : segTraj p S 0 t_arr t_arr = S :=
    segTraj_right ht_arr_nn fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  have hval_rad : v * (t_rad - t_arr) = D / 2 := by
    dsimp only [t_rad]; have hv' : v ≠ 0 := hv.ne'; field_simp; ring
  have hcir_start : circleTraj (D / 2) v t_rad 0 t_rad = (D / 2) • eastVec :=
    circleTraj_start (D / 2) v t_rad
  have hcir_end : circleTraj (D / 2) v t_rad 0 t_cir = (D / 2) • eastVec := by
    have htime : t_cir = t_rad + 2 * Real.pi * (D / 2) / v := by
      dsimp only [t_cir]; ring
    rw [htime]
    exact circleTraj_end (by positivity : 0 < D / 2) hv
  refine dist_le_of_split (c := t_arr) ?_
    (dist_le_of_split (c := t_rad) ?_ (dist_le_of_split (c := t_cir) ?_ ?_))
  · intro t ht t' ht'
    have ht1 : t ≤ dist p S / v := ht.2
    have ht'1 : t' ≤ dist p S / v := ht'.2
    unfold circleSearchTraj
    simp only [ht1, ht'1, ↓reduceIte]
    exact segTraj_lip hv.le ht_arr_nn (by
      have hv' : v ≠ 0 := hv.ne'
      simp only [sub_zero]; rw [mul_div_cancel₀ _ hv']) t t'
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc t_arr t_rad,
        circleSearchTraj p S O D v s = S + (v * (s - t_arr)) • O eastVec := by
      intro s hs; unfold circleSearchTraj
      change (if s ≤ t_arr then segTraj p S 0 t_arr s
        else if s ≤ t_rad then S + (v * (s - t_arr)) • O eastVec
        else if s ≤ t_cir then S + O (circleTraj (D / 2) v t_rad 0 s)
        else S + (D / 2) • O eastVec) = _
      by_cases ha : s ≤ t_arr
      · simp only [ha, ↓reduceIte]
        have hse : s = t_arr := le_antisymm ha hs.1
        rw [hse, hval_arr]; simp
      · simp only [ha, hs.2, ↓reduceIte]
    rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu]
    have : v * (t - t_arr) - v * (t' - t_arr) = v * (t - t') := by ring
    rw [this, abs_mul, abs_of_pos hv]
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc t_rad t_cir,
        circleSearchTraj p S O D v s = S + O (circleTraj (D / 2) v t_rad 0 s) := by
      intro s hs; unfold circleSearchTraj; dsimp only
      split_ifs with ha hr hc
      · linarith [hs.1]
      · rw [le_antisymm hr hs.1, hval_rad, hcir_start, map_smul]
      · rfl
      · exact absurd hs.2 hc
    rw [heq t ht, heq t' ht']
    have hd : dist (S + O (circleTraj (D / 2) v t_rad 0 t))
        (S + O (circleTraj (D / 2) v t_rad 0 t')) =
        dist (circleTraj (D / 2) v t_rad 0 t) (circleTraj (D / 2) v t_rad 0 t') := by
      simp [dist_eq_norm, ← map_sub]
    rw [hd]
    exact circleTraj_lip (by positivity : 0 < D / 2) hv t ht t' ht'
  · intro t ht t' ht'
    have heq : ∀ s ∈ Set.Icc t_cir T,
        circleSearchTraj p S O D v s = S + (D / 2) • O eastVec := by
      intro s hs; unfold circleSearchTraj; dsimp only
      split_ifs with ha hr hc
      · linarith [hs.1]
      · linarith [hs.1]
      · rw [le_antisymm hc hs.1, hcir_end, map_smul]
      · rfl
    rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)

private lemma circleSoloTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (D v t : ℝ) :
    circleSoloTraj (S' + Q (p - S)) S' (O.trans Q) D v t =
      S' + Q (circleSoloTraj p S O D v t - S) := by
  unfold circleSoloTraj
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  simp only [hd]
  split_ifs
  · simpa only [sub_self, map_zero, add_zero] using
      segTraj_transform Q p S S S' 0 (dist p S / v) t
  · simp
  · rw [add_sub_cancel_left, map_smul]; rfl
  · rw [add_sub_cancel_left, map_smul]; rfl
  · rw [add_sub_cancel_left, map_smul]; rfl

private lemma circleSearchTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (D v t : ℝ) :
    circleSearchTraj (S' + Q (p - S)) S' (O.trans Q) D v t =
      S' + Q (circleSearchTraj p S O D v t - S) := by
  unfold circleSearchTraj
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  simp only [hd]
  split_ifs
  · simpa only [sub_self, map_zero, add_zero] using
      segTraj_transform Q p S S S' 0 (dist p S / v) t
  · rw [add_sub_cancel_left, map_smul]; rfl
  · rw [add_sub_cancel_left]; rfl
  · rw [add_sub_cancel_left, map_smul]; rfl

private lemma circleSoloTraj_at_w {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    circleSoloTraj p S O D v (dist p S / v + D / v) = S := by
  unfold circleSoloTraj
  have h1 : ¬ dist p S / v + D / v ≤ dist p S / v := not_le.mpr (by linarith [div_pos hD hv])
  simp [h1]

private lemma circleSoloTraj_at_end {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    D ≤ dist (circleSoloTraj p S O D v (dist p S / v + 5 * D / (2 * v))) S := by
  unfold circleSoloTraj
  have hD1 : 0 < D / v := div_pos hD hv
  have hD2 : 0 < D / (2 * v) := div_pos hD (by linarith)
  have h52 : 5 * D / (2 * v) = D / v + D / v + D / (2 * v) := by
    have hv' : v ≠ 0 := hv.ne'; field_simp; ring
  have hn1 : ¬ dist p S / v + 5 * D / (2 * v) ≤ dist p S / v := by linarith
  have hn2 : ¬ dist p S / v + 5 * D / (2 * v) ≤ dist p S / v + D / v := by linarith
  have hn3 : ¬ dist p S / v + 5 * D / (2 * v) ≤ dist p S / v + D / v + D / (2 * v) := by linarith
  have hn4 : ¬ dist p S / v + 5 * D / (2 * v) ≤ dist p S / v + D / v + D / v := by linarith
  simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
  have hcoef :
      D / 2 + v * (dist p S / v + 5 * D / (2 * v) - (dist p S / v + D / v + D / v)) = D := by
    have hv' : v ≠ 0 := hv.ne'; field_simp; ring
  rw [hcoef, dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec, mul_one,
    Real.norm_eq_abs, abs_of_pos hD]

private lemma circle_solo_le_end {p S : Plane} {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    dist p S / v + D / v ≤ dist p S / v + 5 * D / (2 * v) := by
  have hv' : v ≠ 0 := hv.ne'
  have h1 : 5 * D / (2 * v) = D / v + 3 * D / (2 * v) := by field_simp; ring
  have hpos : 0 < 3 * D / (2 * v) := div_pos (by linarith) (by linarith)
  linarith

/-- Delivery schedule of `circleRendezvousAlg` (counterexample to Lemma 4.1):
identical to Algorithm 3 when the robots meet at `S`; otherwise the waiting robot pauses for
duration `D/(2v)` at radius `D/2`, while the late-arriving robot sweeps the circle of radius `D/2`
for one `2π` revolution, with F2F handover upon first collision via `mkRelaySchedule`. -/
public noncomputable def circleRendezvousSchedule (I : Instance) (O₁ O₂ : PlaneIsometry) :
    DeliverySchedule I :=
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let w₁ := t₁ + I.radius / I.speed₁
  let w₂ := t₂ + I.radius / I.speed₂
  if t₂ ≤ w₁ ∧ t₁ ≤ w₂ then
    visibleBoundarySchedule I O₁ O₂
  else if w₁ < t₂ then
    let T_solo := t₁ + 5 * I.radius / (2 * I.speed₁)
    mkRelaySchedule I O₁ O₂ T_solo w₁
      (by linarith [div_nonneg I.dist₁_nonneg I.speed₁_pos.le, div_pos I.radius_pos I.speed₁_pos])
      (circle_solo_le_end I.radius_pos I.speed₁_pos)
      (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
      (circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
      (circleSoloTraj_zero I.speed₁_pos)
      (circleSearchTraj_zero I.speed₂_pos)
      (circleSoloTraj_lip I.radius_pos I.speed₁_pos)
      (circleSearchTraj_lip I.radius_pos I.speed₂_pos)
      (circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
      (circleSoloTraj_at_end I.radius_pos I.speed₁_pos)
  else
    let T_solo := t₂ + 5 * I.radius / (2 * I.speed₂)
    (mkRelaySchedule I.swap O₂ O₁ T_solo w₂
      (by linarith [div_nonneg I.dist₂_nonneg I.speed₂_pos.le, div_pos I.radius_pos I.speed₂_pos])
      (circle_solo_le_end I.radius_pos I.speed₂_pos)
      (circleSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂)
      (circleSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁)
      (circleSoloTraj_zero I.speed₂_pos)
      (circleSearchTraj_zero I.speed₁_pos)
      (circleSoloTraj_lip I.radius_pos I.speed₂_pos)
      (circleSearchTraj_lip I.radius_pos I.speed₁_pos)
      (circleSoloTraj_at_w I.radius_pos I.speed₂_pos)
      (circleSoloTraj_at_end I.radius_pos I.speed₂_pos)).swap

private lemma circleRendezvous_local_solo (O : PlaneIsometry) (p S : Plane) (D v t : ℝ) :
    O.symm (circleSoloTraj p S O D v t - S) =
      let t_arr := dist p S / v
      let w := t_arr + D / v
      let t_m1 := w + D / (2 * v)
      let t_m2 := w + D / v
      if t ≤ t_arr then segTraj (O.symm (p - S)) 0 0 t_arr t
      else if t ≤ w then 0
      else if t ≤ t_m1 then (v * (t - w)) • eastVec
      else if t ≤ t_m2 then (D / 2) • eastVec
      else (D / 2 + v * (t - t_m2)) • eastVec := by
  unfold circleSoloTraj
  dsimp only
  split_ifs
  · exact symm_segTraj_to_source O p S _ t
  · simp
  · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]
  · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]
  · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]

private lemma circleRendezvous_local_search (O : PlaneIsometry) (p S : Plane) (D v t : ℝ) :
    O.symm (circleSearchTraj p S O D v t - S) =
      let t_arr := dist p S / v
      let t_rad := t_arr + D / (2 * v)
      let t_cir := t_rad + Real.pi * D / v
      if t ≤ t_arr then segTraj (O.symm (p - S)) 0 0 t_arr t
      else if t ≤ t_rad then (v * (t - t_arr)) • eastVec
      else if t ≤ t_cir then circleTraj (D / 2) v t_rad 0 t
      else (D / 2) • eastVec := by
  unfold circleSearchTraj
  dsimp only
  split_ifs
  · exact symm_segTraj_to_source O p S _ t
  · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]
  · rw [add_sub_cancel_left, O.symm_apply_apply]
  · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]

private lemma circleRendezvous_pre_local₁ (I : Instance) (O₁ O₂ : PlaneIsometry)
    {t₀ : ℝ} (hno : ∀ t ∈ Set.Ico 0 t₀,
      (circleRendezvousSchedule I O₁ O₂).traj₁ t ≠
      (circleRendezvousSchedule I O₁ O₂).traj₂ t) :
    let t₁ := I.dist₁ / I.speed₁
    let w₂ := I.dist₂ / I.speed₂ + I.radius / I.speed₂
    ∀ t ∈ Set.Icc 0 t₀,
      O₁.symm ((circleRendezvousSchedule I O₁ O₂).traj₁ t - I.source) =
        if w₂ < t₁ then
          O₁.symm (circleSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁ t - I.source)
        else
          O₁.symm (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t - I.source) := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let w₁ := t₁ + I.radius / I.speed₁
  let w₂ := t₂ + I.radius / I.speed₂
  unfold circleRendezvousSchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte] at hno ⊢
    have hnot : ¬ (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁) :=
      not_lt.mpr hmeet.2
    have hL := visibleBoundarySchedule_local₁ I O₁ O₂ hno
    have ht₀_le : t₀ ≤ max t₁ t₂ := by
      by_contra hlt
      have hm_lt : max t₁ t₂ < t₀ := lt_of_not_ge hlt
      have hm_nn : 0 ≤ max t₁ t₂ :=
        (div_nonneg I.dist₁_nonneg I.speed₁_pos.le).trans (le_max_left _ _)
      have heq := visibleBoundarySchedule_meet_eq I O₁ O₂ hmeet
      exact hno (max t₁ t₂) ⟨hm_nn, hm_lt⟩ (heq.1.trans heq.2.symm)
    intro t ht
    simp only [hnot, ↓reduceIte]
    rw [hL t ht, circleRendezvous_local_solo]
    simp only [hnot, ↓reduceIte]
    have htle_w₁ : t ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ :=
      (ht.2.trans ht₀_le).trans (max_le (by linarith [div_pos I.radius_pos I.speed₁_pos]) hmeet.1)
    by_cases ha : t ≤ I.dist₁ / I.speed₁
    · simp only [ha, ↓reduceIte]
      have ha' : t ≤ dist I.pos₁ I.source / I.speed₁ := ha
      simp only [ha', ↓reduceIte]; rfl
    · have ha' : ¬ t ≤ dist I.pos₁ I.source / I.speed₁ := ha
      have htle_w₁' : t ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ := htle_w₁
      simp only [ha, ha', htle_w₁, htle_w₁', ↓reduceIte]
  · simp only [hmeet, ↓reduceIte] at hno ⊢
    by_cases h1 : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂
    · simp only [h1, ↓reduceIte] at hno ⊢
      have hnot : ¬ (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁) := by
        linarith [div_pos I.radius_pos I.speed₁_pos, div_pos I.radius_pos I.speed₂_pos]
      intro t ht
      simp only [hnot, ↓reduceIte]
      have hpre := mkRelaySchedule_eq_before_hit hno t ht
      rw [hpre.1]
    · simp only [h1, ↓reduceIte] at hno ⊢
      have h2 : I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁ := by
        by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      intro t ht
      simp only [h2, ↓reduceIte]
      rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hno
      have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hno s hs h.symm) t ht
      rw [DeliverySchedule.swap_traj₁, hpre.2.1]

private lemma circleRendezvous_pre_local₂ (I : Instance) (O₁ O₂ : PlaneIsometry)
    {t₀ : ℝ} (hno : ∀ t ∈ Set.Ico 0 t₀,
      (circleRendezvousSchedule I O₁ O₂).traj₂ t ≠
      (circleRendezvousSchedule I O₁ O₂).traj₁ t) :
    let t₂ := I.dist₂ / I.speed₂
    let w₁ := I.dist₁ / I.speed₁ + I.radius / I.speed₁
    ∀ t ∈ Set.Icc 0 t₀,
      O₂.symm ((circleRendezvousSchedule I O₁ O₂).traj₂ t - I.source) =
        if w₁ < t₂ then
          O₂.symm (circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t - I.source)
        else
          O₂.symm (circleSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂ t - I.source) := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  unfold circleRendezvousSchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte] at hno ⊢
    have hnot : ¬ (I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂) :=
      not_lt.mpr hmeet.1
    have hL := visibleBoundarySchedule_local₂ I O₁ O₂ hno
    have ht₀_le : t₀ ≤ max t₁ t₂ := by
      by_contra hlt
      have hm_lt : max t₁ t₂ < t₀ := lt_of_not_ge hlt
      have hm_nn : 0 ≤ max t₁ t₂ :=
        (div_nonneg I.dist₁_nonneg I.speed₁_pos.le).trans (le_max_left _ _)
      have heq := visibleBoundarySchedule_meet_eq I O₁ O₂ hmeet
      exact hno (max t₁ t₂) ⟨hm_nn, hm_lt⟩ (heq.2.trans heq.1.symm)
    intro t ht
    simp only [hnot, ↓reduceIte]
    rw [hL t ht, circleRendezvous_local_solo]
    simp only [hnot, ↓reduceIte]
    have htle_w₂ : t ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂ :=
      (ht.2.trans ht₀_le).trans (max_le hmeet.2 (by linarith [div_pos I.radius_pos I.speed₂_pos]))
    by_cases ha : t ≤ I.dist₂ / I.speed₂
    · simp only [ha, ↓reduceIte]
      have ha' : t ≤ dist I.pos₂ I.source / I.speed₂ := ha
      simp only [ha', ↓reduceIte]; rfl
    · have ha' : ¬ t ≤ dist I.pos₂ I.source / I.speed₂ := ha
      have htle_w₂' : t ≤ dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ := htle_w₂
      simp only [ha, ha', htle_w₂, htle_w₂', ↓reduceIte]
  · simp only [hmeet, ↓reduceIte] at hno ⊢
    by_cases h1 : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂
    · simp only [h1, ↓reduceIte] at hno ⊢
      intro t ht
      have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hno s hs h.symm) t ht
      rw [hpre.2.1]
    · simp only [h1, ↓reduceIte] at hno ⊢
      intro t ht
      rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hno
      have hpre := mkRelaySchedule_eq_before_hit hno t ht
      rw [DeliverySchedule.swap_traj₂, hpre.1]

/-- `circleRendezvousAlg` packaged as a genuine `NoAxisVisibleAlg`. -/
public noncomputable def circleRendezvousAlg : NoAxisVisibleAlg where
  run := circleRendezvousSchedule
  frame_equivariant := fun I O₁ O₂ Q S' ↦ by
    unfold circleRendezvousSchedule
    have hd₁ : dist (S' + Q (I.pos₁ - I.source)) S' = dist I.pos₁ I.source := by
      simp [dist_eq_norm, -map_sub]
    have hd₂ : dist (S' + Q (I.pos₂ - I.source)) S' = dist I.pos₂ I.source := by
      simp [dist_eq_norm, -map_sub]
    simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist, Instance.transform_source,
      Instance.transform_radius, Instance.transform_pos₁, Instance.transform_pos₂,
      Instance.transform_speed₁, Instance.transform_speed₂]
    by_cases hmeet : dist I.pos₂ I.source / I.speed₂ ≤
        dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ ∧
        dist I.pos₁ I.source / I.speed₁ ≤
        dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂
    · have hmeet' : dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ ≤
          dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ + I.radius / I.speed₁ ∧
          dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ ≤
          dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ + I.radius / I.speed₂ := by
        rw [hd₁, hd₂]; exact hmeet
      simp only [hmeet, hmeet', and_self, ↓reduceIte]
      simpa only [visibleBoundaryAlg_run] using
        visibleBoundaryAlg.frame_equivariant I O₁ O₂ Q S'
    · have hmeet' : ¬ (dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ ≤
          dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ + I.radius / I.speed₁ ∧
          dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ ≤
          dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ + I.radius / I.speed₂) := by
        rw [hd₁, hd₂]; exact hmeet
      simp only [hmeet, hmeet', ↓reduceIte]
      by_cases h1 : dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ <
          dist I.pos₂ I.source / I.speed₂
      · have h1' : dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ + I.radius / I.speed₁ <
            dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ := by rw [hd₁, hd₂]; exact h1
        simp only [h1, h1', ↓reduceIte]
        have htr := mkRelaySchedule_transform (I := I) (O₁ := O₁) (O₂ := O₂) (Q := Q) (S' := S')
          (T_solo := dist I.pos₁ I.source / I.speed₁ + 5 * I.radius / (2 * I.speed₁))
          (t_pick := dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁)
          (htp_nn := by
            linarith [div_nonneg (dist_nonneg (x := I.pos₁) (y := I.source)) I.speed₁_pos.le,
              div_pos I.radius_pos I.speed₁_pos])
          (htp_le := circle_solo_le_end I.radius_pos I.speed₁_pos)
          (f₁ := circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
          (f₂ := circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
          (f₁' := circleSoloTraj (S' + Q (I.pos₁ - I.source)) S' (O₁.trans Q) I.radius I.speed₁)
          (f₂' := circleSearchTraj (S' + Q (I.pos₂ - I.source)) S' (O₂.trans Q) I.radius I.speed₂)
          (hf₁_zero := circleSoloTraj_zero I.speed₁_pos)
          (hf₂_zero := circleSearchTraj_zero I.speed₂_pos)
          (hf₁_lip := circleSoloTraj_lip I.radius_pos I.speed₁_pos)
          (hf₂_lip := circleSearchTraj_lip I.radius_pos I.speed₂_pos)
          (hf₁_pick := circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
          (hf₁_deliv := circleSoloTraj_at_end I.radius_pos I.speed₁_pos)
          (hf₁'_zero := circleSoloTraj_zero I.speed₁_pos)
          (hf₂'_zero := circleSearchTraj_zero I.speed₂_pos)
          (hf₁'_lip := by rw [← hd₁]; exact circleSoloTraj_lip I.radius_pos I.speed₁_pos)
          (hf₂'_lip := circleSearchTraj_lip I.radius_pos I.speed₂_pos)
          (hf₁'_pick := by rw [← hd₁]; exact circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
          (hf₁'_deliv := by rw [← hd₁]; exact circleSoloTraj_at_end I.radius_pos I.speed₁_pos)
          (hf₁_eq := fun t ↦ circleSoloTraj_transform Q O₁ I.pos₁ I.source S' I.radius I.speed₁ t)
          (hf₂_eq := fun t ↦ circleSearchTraj_transform Q O₂ I.pos₂ I.source S' I.radius I.speed₂ t)
        simp only [hd₁]
        exact ⟨htr.1, fun t _ ↦ htr.2 t⟩
      · have h1' : ¬ dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ + I.radius / I.speed₁ <
            dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ := by rw [hd₁, hd₂]; exact h1
        simp only [h1, h1', ↓reduceIte]
        have htr := mkRelaySchedule_transform (I := I.swap) (O₁ := O₂) (O₂ := O₁) (Q := Q)
          (S' := S') (T_solo := dist I.pos₂ I.source / I.speed₂ + 5 * I.radius / (2 * I.speed₂))
          (t_pick := dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂)
          (htp_nn := by
            linarith [div_nonneg (dist_nonneg (x := I.pos₂) (y := I.source)) I.speed₂_pos.le,
              div_pos I.radius_pos I.speed₂_pos])
          (htp_le := circle_solo_le_end I.radius_pos I.speed₂_pos)
          (f₁ := circleSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂)
          (f₂ := circleSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁)
          (f₁' := circleSoloTraj (S' + Q (I.pos₂ - I.source)) S' (O₂.trans Q) I.radius I.speed₂)
          (f₂' := circleSearchTraj (S' + Q (I.pos₁ - I.source)) S' (O₁.trans Q) I.radius I.speed₁)
          (hf₁_zero := circleSoloTraj_zero I.speed₂_pos)
          (hf₂_zero := circleSearchTraj_zero I.speed₁_pos)
          (hf₁_lip := circleSoloTraj_lip I.radius_pos I.speed₂_pos)
          (hf₂_lip := circleSearchTraj_lip I.radius_pos I.speed₁_pos)
          (hf₁_pick := circleSoloTraj_at_w I.radius_pos I.speed₂_pos)
          (hf₁_deliv := circleSoloTraj_at_end I.radius_pos I.speed₂_pos)
          (hf₁'_zero := circleSoloTraj_zero I.speed₂_pos)
          (hf₂'_zero := circleSearchTraj_zero I.speed₁_pos)
          (hf₁'_lip := by rw [← hd₂]; exact circleSoloTraj_lip I.radius_pos I.speed₂_pos)
          (hf₂'_lip := circleSearchTraj_lip I.radius_pos I.speed₁_pos)
          (hf₁'_pick := by rw [← hd₂]; exact circleSoloTraj_at_w I.radius_pos I.speed₂_pos)
          (hf₁'_deliv := by rw [← hd₂]; exact circleSoloTraj_at_end I.radius_pos I.speed₂_pos)
          (hf₁_eq := fun t ↦ circleSoloTraj_transform Q O₂ I.pos₂ I.source S' I.radius I.speed₂ t)
          (hf₂_eq := fun t ↦ circleSearchTraj_transform Q O₁ I.pos₁ I.source S' I.radius I.speed₁ t)
        simp only [hd₂]
        refine ⟨by rw [DeliverySchedule.swap_time, DeliverySchedule.swap_time]; exact htr.1,
          fun t _ ↦ ⟨by rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₁]
                        exact (htr.2 t).2.1,
                     by rw [DeliverySchedule.swap_traj₂, DeliverySchedule.swap_traj₂]
                        exact (htr.2 t).1,
                     by rw [DeliverySchedule.swap_bomb, DeliverySchedule.swap_bomb]
                        exact (htr.2 t).2.2⟩⟩
  local_causal₁ := fun I I' O₁ O₂ O₁' O₂' hD hv₁ hq₁ t₀ ht₀ _ _ hnoI hnoI' hobs t ht ↦ by
    have hd₁ : I.dist₁ = I'.dist₁ := by
      have h := congrArg norm hq₁; simpa [Instance.dist₁_eq_dist, dist_eq_norm, -map_sub] using h
    have ht₁_eq : I.dist₁ / I.speed₁ = I'.dist₁ / I'.speed₁ := by rw [hd₁, hv₁]
    have hL := circleRendezvous_pre_local₁ I O₁ O₂ hnoI t ht
    have hR := circleRendezvous_pre_local₁ I' O₁' O₂' hnoI' t ht
    rw [hL, hR, circleRendezvous_local_search, circleRendezvous_local_solo,
      circleRendezvous_local_search, circleRendezvous_local_solo]
    dsimp only
    have hd₁' : dist I.pos₁ I.source = dist I'.pos₁ I'.source := hd₁
    rw [hq₁, hd₁', hD, hv₁]
    rcases le_or_gt t (dist I'.pos₁ I'.source / I'.speed₁) with hle | hgt
    · split_ifs <;> rfl
    · have ht₁_mem : I'.dist₁ / I'.speed₁ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg I'.dist₁_nonneg I'.speed₁_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₁_at : (circleRendezvousSchedule I O₁ O₂).traj₁ (I'.dist₁ / I'.speed₁) =
          I.source := by
        have hloc := circleRendezvous_pre_local₁ I O₁ O₂ hnoI (I'.dist₁ / I'.speed₁)
          ⟨ht₁_mem.1, ht₁_mem.2.le⟩
        rw [circleRendezvous_local_search, circleRendezvous_local_solo] at hloc
        have h0 : segTraj (O₁.symm (I.pos₁ - I.source)) 0 0 (I.dist₁ / I.speed₁)
            (I.dist₁ / I.speed₁) = 0 :=
          segTraj_right (div_nonneg I.dist₁_nonneg I.speed₁_pos.le) fun h0 ↦ by
            have hp : I.pos₁ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
            simp [hp]
        rw [← ht₁_eq] at hloc ⊢
        have hzero : O₁.symm ((circleRendezvousSchedule I O₁ O₂).traj₁ (I.dist₁ / I.speed₁) -
            I.source) = 0 := by
          rw [hloc]; dsimp only [Instance.dist₁_eq_dist] at h0 ⊢
          by_cases hw : I.dist₂ / I.speed₂ + I.radius / I.speed₂ < dist I.pos₁ I.source / I.speed₁
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
        exact sub_eq_zero.mp (O₁.symm.injective (by simpa using hzero))
      have hbomb_at : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry) (ht0' : J.dist₁ / J.speed₁ < t₀)
          (hnoJ : ∀ s ∈ Set.Ico 0 t₀,
            (circleRendezvousSchedule J P₁ P₂).traj₁ s ≠
            (circleRendezvousSchedule J P₁ P₂).traj₂ s),
          (circleRendezvousSchedule J P₁ P₂).bomb (J.dist₁ / J.speed₁) = J.source ↔
            ¬ (J.dist₂ / J.speed₂ + J.radius / J.speed₂ < J.dist₁ / J.speed₁) := by
        intro J P₁ P₂ ht0' hnoJ
        unfold circleRendezvousSchedule at hnoJ ⊢
        dsimp only at hnoJ ⊢
        by_cases hmeet : J.dist₂ / J.speed₂ ≤ J.dist₁ / J.speed₁ + J.radius / J.speed₁ ∧
            J.dist₁ / J.speed₁ ≤ J.dist₂ / J.speed₂ + J.radius / J.speed₂
        · simp only [hmeet, and_self, ↓reduceIte]
          rw [visibleBoundarySchedule_bomb_of_meet J P₁ P₂ hmeet (le_max_left _ _)]
          simp [hmeet.2]
        · simp only [hmeet, ↓reduceIte] at hnoJ ⊢
          by_cases h1 : J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            have hpre := mkRelaySchedule_eq_before_hit hnoJ (J.dist₁ / J.speed₁)
              ⟨div_nonneg J.dist₁_nonneg J.speed₁_pos.le, ht0'.le⟩
            rw [hpre.2.2]
            have hnot : ¬ J.dist₂ / J.speed₂ + J.radius / J.speed₂ < J.dist₁ / J.speed₁ := by
              linarith [div_pos J.radius_pos J.speed₁_pos, div_pos J.radius_pos J.speed₂_pos]
            simp [hnot, div_nonneg J.radius_pos.le J.speed₁_pos.le]
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            have h2 : J.dist₂ / J.speed₂ + J.radius / J.speed₂ < J.dist₁ / J.speed₁ := by
              by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
            rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hnoJ
            have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hnoJ s hs h.symm)
              (J.dist₁ / J.speed₁) ⟨div_nonneg J.dist₁_nonneg J.speed₁_pos.le, ht0'.le⟩
            rw [DeliverySchedule.swap_bomb, hpre.2.2]
            have hnot_le : ¬ J.dist₁ / J.speed₁ ≤ J.dist₂ / J.speed₂ + J.radius / J.speed₂ :=
              not_le.mpr h2
            simp only [hnot_le, h2, ↓reduceIte, not_true_eq_false, iff_false]
            unfold circleSoloTraj
            dsimp only [Instance.dist₂_eq_dist] at hnot_le h2 ⊢
            have hn1 : ¬ J.dist₁ / J.speed₁ ≤ dist J.pos₂ J.source / J.speed₂ := by
              linarith [div_pos J.radius_pos J.speed₂_pos]
            simp only [hn1, hnot_le, ↓reduceIte]
            split_ifs with hm1 hm2
            · intro heq
              have hnorm := congrArg (fun x ↦ ‖x - J.source‖) heq
              simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, P₂.norm_map,
                norm_eastVec, mul_one, Real.norm_eq_abs,
                abs_of_pos (mul_pos J.speed₂_pos (sub_pos.mpr h2))] at hnorm
              linarith [mul_pos J.speed₂_pos (sub_pos.mpr h2)]
            · intro heq
              have hnorm := congrArg (fun x ↦ ‖x - J.source‖) heq
              simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, P₂.norm_map,
                norm_eastVec, mul_one, Real.norm_eq_abs,
                abs_of_pos (div_pos J.radius_pos two_pos)] at hnorm
              linarith [div_pos J.radius_pos two_pos]
            · intro heq
              have hpos : 0 < J.radius / 2 + J.speed₂ * (J.dist₁ / J.speed₁ -
                  (dist J.pos₂ J.source / J.speed₂ + J.radius / J.speed₂ +
                    J.radius / J.speed₂)) := by
                have : dist J.pos₂ J.source / J.speed₂ + J.radius / J.speed₂ +
                    J.radius / J.speed₂ < J.dist₁ / J.speed₁ := lt_of_not_ge hm2
                nlinarith [J.radius_pos, J.speed₂_pos]
              have hnorm := congrArg (fun x ↦ ‖x - J.source‖) heq
              simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, P₂.norm_map,
                norm_eastVec, mul_one, Real.norm_eq_abs, abs_of_pos hpos] at hnorm
              linarith
      have hbI := hbomb_at I O₁ O₂ (by rw [ht₁_eq]; exact ht₁_mem.2) hnoI
      have hbI' := hbomb_at I' O₁' O₂' ht₁_mem.2 hnoI'
      have ho := hobs (I'.dist₁ / I'.speed₁) ht₁_mem (Or.inl htraj₁_at)
      rw [ht₁_eq] at hbI
      have hiff : (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I'.dist₁ / I'.speed₁) ↔
          (I'.dist₂ / I'.speed₂ + I'.radius / I'.speed₂ < I'.dist₁ / I'.speed₁) := by tauto
      rw [hD] at hiff
      rw [hd₁]
      by_cases hw : I.dist₂ / I.speed₂ + I'.radius / I.speed₂ < I'.dist₁ / I'.speed₁
      · simp only [hw, hiff.mp hw, ↓reduceIte]
      · simp only [hw, mt hiff.mpr hw, ↓reduceIte]
  local_causal₂ := fun I I' O₁ O₂ O₁' O₂' hD hv₂ hq₂ t₀ ht₀ _ _ hnoI hnoI' hobs t ht ↦ by
    have hd₂ : I.dist₂ = I'.dist₂ := by
      have h := congrArg norm hq₂; simpa [Instance.dist₂_eq_dist, dist_eq_norm, -map_sub] using h
    have ht₂_eq : I.dist₂ / I.speed₂ = I'.dist₂ / I'.speed₂ := by rw [hd₂, hv₂]
    have hL := circleRendezvous_pre_local₂ I O₁ O₂ hnoI t ht
    have hR := circleRendezvous_pre_local₂ I' O₁' O₂' hnoI' t ht
    rw [hL, hR, circleRendezvous_local_search, circleRendezvous_local_solo,
      circleRendezvous_local_search, circleRendezvous_local_solo]
    dsimp only
    have hd₂' : dist I.pos₂ I.source = dist I'.pos₂ I'.source := hd₂
    rw [hq₂, hd₂', hD, hv₂]
    rcases le_or_gt t (dist I'.pos₂ I'.source / I'.speed₂) with hle | hgt
    · split_ifs <;> rfl
    · have ht₂_mem : I'.dist₂ / I'.speed₂ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg I'.dist₂_nonneg I'.speed₂_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₂_at : (circleRendezvousSchedule I O₁ O₂).traj₂ (I'.dist₂ / I'.speed₂) =
          I.source := by
        have hloc := circleRendezvous_pre_local₂ I O₁ O₂ hnoI (I'.dist₂ / I'.speed₂)
          ⟨ht₂_mem.1, ht₂_mem.2.le⟩
        rw [circleRendezvous_local_search, circleRendezvous_local_solo] at hloc
        have h0 : segTraj (O₂.symm (I.pos₂ - I.source)) 0 0 (I.dist₂ / I.speed₂)
            (I.dist₂ / I.speed₂) = 0 :=
          segTraj_right (div_nonneg I.dist₂_nonneg I.speed₂_pos.le) fun h0 ↦ by
            have hp : I.pos₂ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
            simp [hp]
        rw [← ht₂_eq] at hloc ⊢
        have hzero : O₂.symm ((circleRendezvousSchedule I O₁ O₂).traj₂ (I.dist₂ / I.speed₂) -
            I.source) = 0 := by
          rw [hloc]; dsimp only [Instance.dist₂_eq_dist] at h0 ⊢
          by_cases hw : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < dist I.pos₂ I.source / I.speed₂
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
        exact sub_eq_zero.mp (O₂.symm.injective (by simpa using hzero))
      have hbomb_at : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry) (ht0' : J.dist₂ / J.speed₂ < t₀)
          (hnoJ : ∀ s ∈ Set.Ico 0 t₀,
            (circleRendezvousSchedule J P₁ P₂).traj₂ s ≠
            (circleRendezvousSchedule J P₁ P₂).traj₁ s),
          (circleRendezvousSchedule J P₁ P₂).bomb (J.dist₂ / J.speed₂) = J.source ↔
            ¬ (J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂) := by
        intro J P₁ P₂ ht0' hnoJ
        unfold circleRendezvousSchedule at hnoJ ⊢
        dsimp only at hnoJ ⊢
        by_cases hmeet : J.dist₂ / J.speed₂ ≤ J.dist₁ / J.speed₁ + J.radius / J.speed₁ ∧
            J.dist₁ / J.speed₁ ≤ J.dist₂ / J.speed₂ + J.radius / J.speed₂
        · simp only [hmeet, and_self, ↓reduceIte]
          rw [visibleBoundarySchedule_bomb_of_meet J P₁ P₂ hmeet (le_max_right _ _)]
          simp [hmeet.1]
        · simp only [hmeet, ↓reduceIte] at hnoJ ⊢
          by_cases h1 : J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hnoJ s hs h.symm)
              (J.dist₂ / J.speed₂) ⟨div_nonneg J.dist₂_nonneg J.speed₂_pos.le, ht0'.le⟩
            rw [hpre.2.2]
            have hnot_le : ¬ J.dist₂ / J.speed₂ ≤ J.dist₁ / J.speed₁ + J.radius / J.speed₁ :=
              not_le.mpr h1
            simp only [hnot_le, ↓reduceIte, not_true_eq_false, iff_false]
            unfold circleSoloTraj
            dsimp only [Instance.dist₁_eq_dist] at hnot_le h1 ⊢
            have hn1 : ¬ J.dist₂ / J.speed₂ ≤ dist J.pos₁ J.source / J.speed₁ := by
              linarith [div_pos J.radius_pos J.speed₁_pos]
            simp only [hn1, hnot_le, ↓reduceIte]
            split_ifs with hm1 hm2
            · intro heq
              have hnorm := congrArg (fun x ↦ ‖x - J.source‖) heq
              simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, P₁.norm_map,
                norm_eastVec, mul_one, Real.norm_eq_abs,
                abs_of_pos (mul_pos J.speed₁_pos (sub_pos.mpr h1))] at hnorm
              linarith [mul_pos J.speed₁_pos (sub_pos.mpr h1)]
            · intro heq
              have hnorm := congrArg (fun x ↦ ‖x - J.source‖) heq
              simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, P₁.norm_map,
                norm_eastVec, mul_one, Real.norm_eq_abs,
                abs_of_pos (div_pos J.radius_pos two_pos)] at hnorm
              linarith [div_pos J.radius_pos two_pos]
            · intro heq
              have hpos : 0 < J.radius / 2 + J.speed₁ * (J.dist₂ / J.speed₂ -
                  (dist J.pos₁ J.source / J.speed₁ + J.radius / J.speed₁ +
                    J.radius / J.speed₁)) := by
                have : dist J.pos₁ J.source / J.speed₁ + J.radius / J.speed₁ +
                    J.radius / J.speed₁ < J.dist₂ / J.speed₂ := lt_of_not_ge hm2
                nlinarith [J.radius_pos, J.speed₁_pos]
              have hnorm := congrArg (fun x ↦ ‖x - J.source‖) heq
              simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, P₁.norm_map,
                norm_eastVec, mul_one, Real.norm_eq_abs, abs_of_pos hpos] at hnorm
              linarith
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hnoJ
            have hpre := mkRelaySchedule_eq_before_hit hnoJ (J.dist₂ / J.speed₂)
              ⟨div_nonneg J.dist₂_nonneg J.speed₂_pos.le, ht0'.le⟩
            rw [DeliverySchedule.swap_bomb, hpre.2.2]
            simp [div_nonneg J.radius_pos.le J.speed₂_pos.le]
      have hbI := hbomb_at I O₁ O₂ (by rw [ht₂_eq]; exact ht₂_mem.2) hnoI
      have hbI' := hbomb_at I' O₁' O₂' ht₂_mem.2 hnoI'
      have ho := hobs (I'.dist₂ / I'.speed₂) ht₂_mem (Or.inl htraj₂_at)
      rw [ht₂_eq] at hbI
      have hiff : (I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I'.dist₂ / I'.speed₂) ↔
          (I'.dist₁ / I'.speed₁ + I'.radius / I'.speed₁ < I'.dist₂ / I'.speed₂) := by tauto
      rw [hD] at hiff
      rw [hd₂]
      by_cases hw : I.dist₁ / I.speed₁ + I'.radius / I.speed₁ < I'.dist₂ / I'.speed₂
      · simp only [hw, hiff.mp hw, ↓reduceIte]
      · simp only [hw, mt hiff.mpr hw, ↓reduceIte]

private lemma circleSolo_hit_time_le {I : Instance} {O₁ : PlaneIsometry} {t_hit : ℝ}
    (htT : t_hit ≤ I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁))
    (hpick : I.dist₁ / I.speed₁ + I.radius / I.speed₁ ≤ t_hit) :
    t_hit + max 0 (I.radius - dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit)
      I.source) / max I.speed₁ I.speed₂ ≤
      I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁) := by
  have hv_le : I.speed₁ ≤ max I.speed₁ I.speed₂ := le_max_left _ _
  have hdiv_le : max 0 (I.radius - dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit)
      I.source) / max I.speed₁ I.speed₂ ≤
      max 0 (I.radius - dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit)
      I.source) / I.speed₁ :=
    div_le_div_of_nonneg_left (le_max_left _ _) I.speed₁_pos hv_le
  suffices h1 : t_hit + max 0 (I.radius - dist (circleSoloTraj I.pos₁ I.source O₁ I.radius
      I.speed₁ t_hit) I.source) / I.speed₁ ≤ I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁) by
    linarith
  have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
  have h52 : I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁) =
      (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁) +
      I.radius / (2 * I.speed₁) := by field_simp; ring
  have hdist : dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit) I.source =
      if t_hit ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ then 0
      else if t_hit ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / (2 * I.speed₁) then
        I.speed₁ * (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁))
      else if t_hit ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁ then
        I.radius / 2
      else I.radius / 2 + I.speed₁ *
        (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁)) := by
    unfold circleSoloTraj
    dsimp only [Instance.dist₁_eq_dist] at hpick ⊢
    have hn1 : ¬ t_hit ≤ dist I.pos₁ I.source / I.speed₁ :=
      not_le.mpr (by linarith [div_pos I.radius_pos I.speed₁_pos])
    simp only [hn1, ↓reduceIte]
    by_cases hw : t_hit ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁
    · simp only [hw, ↓reduceIte, dist_self]
    · by_cases hm1 : t_hit ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ +
          I.radius / (2 * I.speed₁)
      · simp only [hw, hm1, ↓reduceIte]
        have hpos : 0 < I.speed₁ * (t_hit - (dist I.pos₁ I.source / I.speed₁ +
            I.radius / I.speed₁)) := mul_pos I.speed₁_pos (sub_pos.mpr (lt_of_not_ge hw))
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, O₁.norm_map, norm_eastVec, mul_one,
          Real.norm_eq_abs, abs_of_pos hpos]
      · by_cases hm2 : t_hit ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ +
            I.radius / I.speed₁
        · simp only [hw, hm1, hm2, ↓reduceIte]
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, O₁.norm_map, norm_eastVec, mul_one,
            Real.norm_eq_abs, abs_of_pos (div_pos I.radius_pos two_pos)]
        · simp only [hw, hm1, hm2, ↓reduceIte]
          have hpos : 0 < I.radius / 2 + I.speed₁ * (t_hit - (dist I.pos₁ I.source / I.speed₁ +
              I.radius / I.speed₁ + I.radius / I.speed₁)) := by
            nlinarith [I.radius_pos, I.speed₁_pos, lt_of_not_ge hm2]
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, O₁.norm_map, norm_eastVec, mul_one,
            Real.norm_eq_abs, abs_of_pos hpos]
  rw [hdist]
  split_ifs with hw hm1 hm2
  · have heq : t_hit = I.dist₁ / I.speed₁ + I.radius / I.speed₁ := le_antisymm hw hpick
    rw [heq, sub_zero, max_eq_right I.radius_pos.le, h52]
    linarith [div_pos I.radius_pos (by linarith [I.speed₁_pos] : 0 < 2 * I.speed₁)]
  · have hrem : 0 ≤ I.radius - I.speed₁ * (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁)) := by
      have hmul : I.speed₁ * (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁)) ≤
          I.speed₁ * (I.radius / (2 * I.speed₁)) :=
        mul_le_mul_of_nonneg_left (by linarith) I.speed₁_pos.le
      have hsimp : I.speed₁ * (I.radius / (2 * I.speed₁)) = I.radius / 2 := by field_simp
      linarith [I.radius_pos]
    rw [max_eq_right hrem]
    have hcalc : t_hit + (I.radius - I.speed₁ *
        (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁))) / I.speed₁ =
        I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁ := by field_simp; ring
    rw [hcalc, h52]
    linarith [div_pos I.radius_pos (by linarith [I.speed₁_pos] : 0 < 2 * I.speed₁)]
  · have hrem : max 0 (I.radius - I.radius / 2) = I.radius / 2 := by
      have : I.radius - I.radius / 2 = I.radius / 2 := by ring
      rw [this, max_eq_right (by linarith [I.radius_pos])]
    rw [hrem, h52]
    have hdiv : I.radius / 2 / I.speed₁ = I.radius / (2 * I.speed₁) := by field_simp
    linarith
  · rcases le_total (I.radius - (I.radius / 2 + I.speed₁ *
        (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁)))) 0 with
      hnp | hnn
    · rw [max_eq_left hnp, zero_div, add_zero]; exact htT
    · rw [max_eq_right hnn, h52]
      have hcalc : t_hit + (I.radius - (I.radius / 2 + I.speed₁ *
          (t_hit - (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁)))) / I.speed₁ =
          I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁ +
            I.radius / (2 * I.speed₁) := by field_simp; ring
      linarith

private lemma circleSolo_pre_hit_time_le {I : Instance} {O₁ : PlaneIsometry} {t_hit : ℝ}
    (ht0 : 0 ≤ t_hit) (hbefore : t_hit < I.dist₁ / I.speed₁ + I.radius / I.speed₁) :
    t_hit + (dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit) I.source + I.radius) /
      max I.speed₁ I.speed₂ ≤ I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁) := by
  have hv_le : I.speed₁ ≤ max I.speed₁ I.speed₂ := le_max_left _ _
  have hnn : 0 ≤ dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit) I.source +
      I.radius := add_nonneg dist_nonneg I.radius_pos.le
  have hdiv_le : (dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit) I.source +
      I.radius) / max I.speed₁ I.speed₂ ≤
      (dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit) I.source + I.radius) /
      I.speed₁ :=
    div_le_div_of_nonneg_left hnn I.speed₁_pos hv_le
  have h1 : t_hit + (dist (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit) I.source +
      I.radius) / I.speed₁ ≤ I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁ := by
    unfold circleSoloTraj
    by_cases hta : t_hit ≤ dist I.pos₁ I.source / I.speed₁
    · simp only [hta, ↓reduceIte]
      rw [dist_segTraj_to_source I.speed₁_pos ht0 hta]
      have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
      have hcalc : t_hit + (I.dist₁ - I.speed₁ * t_hit + I.radius) / I.speed₁ =
          I.dist₁ / I.speed₁ + I.radius / I.speed₁ := by field_simp; ring
      have : 0 < I.radius / I.speed₁ := div_pos I.radius_pos I.speed₁_pos
      have h2 : I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁ =
          I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁ := by ring
      dsimp only [Instance.dist₁_eq_dist] at hcalc h2 ⊢
      linarith
    · have hbef' : t_hit ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ := hbefore.le
      simp only [hta, hbef', ↓reduceIte, dist_self, zero_add]
      have h2 : I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁ =
          I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁ := by ring
      linarith
  have h52 : I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁ ≤
      I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁) := by
    have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
    have hdiff : (I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁)) -
        (I.dist₁ / I.speed₁ + 2 * I.radius / I.speed₁) = I.radius / (2 * I.speed₁) := by
      field_simp; ring
    linarith [div_pos I.radius_pos (by linarith [I.speed₁_pos] : 0 < 2 * I.speed₁)]
  linarith

/-- `circleRendezvousAlg` has constant competitive ratio `(5 / 4) * (1 + √2)` across ALL
instances and ALL pairs of local frames `O₁, O₂ : O(2)`. -/
public theorem circleRendezvousAlg_competitive :
    circleRendezvousAlg.HasCompetitiveRatio ((5 / 4) * (1 + Real.sqrt 2)) := by
  intro I O₁ O₂
  have hvb := lemma_vb_upper I O₁ O₂
  suffices hle : (circleRendezvousAlg.run I O₁ O₂).time ≤
      (5 / 4) * (visibleBoundaryAlg.run I O₁ O₂).time by
    linarith
  rw [visibleBoundaryAlg_run]
  change (circleRendezvousSchedule I O₁ O₂).time ≤ (5 / 4) * (visibleBoundarySchedule I O₁ O₂).time
  rw [visibleBoundarySchedule_time]
  unfold circleRendezvousSchedule
  dsimp only
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte]
    rw [visibleBoundarySchedule_time]
    dsimp only; simp only [hmeet, and_self, ↓reduceIte]
    have hpos : 0 < max (I.dist₁ / I.speed₁) (I.dist₂ / I.speed₂) +
        I.radius / max I.speed₁ I.speed₂ := by
      have : 0 ≤ max (I.dist₁ / I.speed₁) (I.dist₂ / I.speed₂) :=
        (div_nonneg I.dist₁_nonneg I.speed₁_pos.le).trans (le_max_left _ _)
      have : 0 < I.radius / max I.speed₁ I.speed₂ :=
        div_pos I.radius_pos (lt_of_lt_of_le I.speed₁_pos (le_max_left _ _))
      linarith
    linarith
  · simp only [hmeet, ↓reduceIte]
    by_cases h1 : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂
    · simp only [h1, ↓reduceIte]
      have hcases := mkRelaySchedule_time_cases (I := I) (O₁ := O₁) (O₂ := O₂)
        (T_solo := I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁))
        (t_pick := I.dist₁ / I.speed₁ + I.radius / I.speed₁)
        (htp_nn := by
          linarith [div_nonneg I.dist₁_nonneg I.speed₁_pos.le, div_pos I.radius_pos I.speed₁_pos])
        (htp_le := circle_solo_le_end I.radius_pos I.speed₁_pos)
        (f₁ := circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
        (f₂ := circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
        (hf₁_zero := circleSoloTraj_zero I.speed₁_pos)
        (hf₂_zero := circleSearchTraj_zero I.speed₂_pos)
        (hf₁_lip := circleSoloTraj_lip I.radius_pos I.speed₁_pos)
        (hf₂_lip := circleSearchTraj_lip I.radius_pos I.speed₂_pos)
        (hf₁_pick := circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
        (hf₁_deliv := circleSoloTraj_at_end I.radius_pos I.speed₁_pos)
      have h54 : I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁) ≤
          5 / 4 * (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁) := by
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hdiff : 5 / 4 * (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁) -
            (I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁)) =
            I.dist₁ / (4 * I.speed₁) := by field_simp; ring
        have : 0 ≤ I.dist₁ / (4 * I.speed₁) :=
          div_nonneg I.dist₁_nonneg (by linarith [I.speed₁_pos])
        linarith
      refine le_trans ?_ h54
      rcases hcases with ⟨_, heq⟩ | ⟨t_hit, hmem, _, _, _, _, _, hbr⟩
      · exact heq.le
      · rcases hbr with ⟨hge, heq⟩ | ⟨hlt, heq⟩
        · rw [heq]; exact circleSolo_hit_time_le hmem.2 hge
        · rw [heq]; exact circleSolo_pre_hit_time_le hmem.1 hlt
    · simp only [h1, ↓reduceIte, DeliverySchedule.swap_time]
      have hcases := mkRelaySchedule_time_cases (I := I.swap) (O₁ := O₂) (O₂ := O₁)
        (T_solo := I.dist₂ / I.speed₂ + 5 * I.radius / (2 * I.speed₂))
        (t_pick := I.dist₂ / I.speed₂ + I.radius / I.speed₂)
        (htp_nn := by
          linarith [div_nonneg I.dist₂_nonneg I.speed₂_pos.le, div_pos I.radius_pos I.speed₂_pos])
        (htp_le := circle_solo_le_end I.radius_pos I.speed₂_pos)
        (f₁ := circleSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂)
        (f₂ := circleSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁)
        (hf₁_zero := circleSoloTraj_zero I.speed₂_pos)
        (hf₂_zero := circleSearchTraj_zero I.speed₁_pos)
        (hf₁_lip := circleSoloTraj_lip I.radius_pos I.speed₂_pos)
        (hf₂_lip := circleSearchTraj_lip I.radius_pos I.speed₁_pos)
        (hf₁_pick := circleSoloTraj_at_w I.radius_pos I.speed₂_pos)
        (hf₁_deliv := circleSoloTraj_at_end I.radius_pos I.speed₂_pos)
      have h54 : I.dist₂ / I.speed₂ + 5 * I.radius / (2 * I.speed₂) ≤
          5 / 4 * (I.dist₂ / I.speed₂ + I.radius / I.speed₂ + I.radius / I.speed₂) := by
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hdiff : 5 / 4 * (I.dist₂ / I.speed₂ + I.radius / I.speed₂ + I.radius / I.speed₂) -
            (I.dist₂ / I.speed₂ + 5 * I.radius / (2 * I.speed₂)) =
            I.dist₂ / (4 * I.speed₂) := by field_simp; ring
        have : 0 ≤ I.dist₂ / (4 * I.speed₂) :=
          div_nonneg I.dist₂_nonneg (by linarith [I.speed₂_pos])
        linarith
      refine le_trans ?_ h54
      rcases hcases with ⟨_, heq⟩ | ⟨t_hit, hmem, _, _, _, _, _, hbr⟩
      · exact heq.le
      · rcases hbr with ⟨hge, heq⟩ | ⟨hlt, heq⟩
        · rw [heq]; exact circleSolo_hit_time_le (I := I.swap) hmem.2 hge
        · rw [heq]; exact circleSolo_pre_hit_time_le (I := I.swap) hmem.1 hlt

/-- **Refutation of Lemma 4.1 (`lm:meet_at_source`, `main.tex:392-417`)**:
There exists a valid `NoAxisVisibleAlg` (`circleRendezvousAlg`) with constant competitive ratio
`c = (5 / 4) * (1 + √2)` and an instance `I` with the slow robot starting at `S`
(`I.speed₁ < I.speed₂`, `I.pos₁ = I.source`) such that, for EVERY pair of disoriented local
frames `O₁, O₂ : O(2)`, the two robots meet at a point strictly different from `S` (and never
meet at `S`). -/
public theorem refute_lemma_meet_at_source :
    ∃ (A : NoAxisVisibleAlg) (c : ℝ),
      A.HasCompetitiveRatio c ∧
      ∃ I : Instance,
        I.speed₁ < I.speed₂ ∧ I.pos₁ = I.source ∧
        ∀ (O₁ O₂ : PlaneIsometry),
          (∃ t ∈ Set.Icc 0 (A.run I O₁ O₂).time,
            (A.run I O₁ O₂).traj₁ t = (A.run I O₁ O₂).traj₂ t ∧
            (A.run I O₁ O₂).traj₁ t ≠ I.source) ∧
          (∀ t ∈ Set.Icc 0 (A.run I O₁ O₂).time,
            (A.run I O₁ O₂).traj₁ t = (A.run I O₁ O₂).traj₂ t →
            (A.run I O₁ O₂).traj₁ t ≠ I.source) := by
  let I : Instance :=
    { source := 0
      radius := 1
      radius_pos := zero_lt_one
      pos₁ := 0
      pos₂ := (155 : ℝ) • eastVec
      speed₁ := 1
      speed₂ := 100
      speed₁_pos := zero_lt_one
      speed₂_pos := by norm_num }
  refine ⟨circleRendezvousAlg, (5 / 4) * (1 + Real.sqrt 2), circleRendezvousAlg_competitive,
    I, by norm_num, rfl, fun O₁ O₂ ↦ ?_⟩
  have hd₁ : I.dist₁ = 0 := by simp [I, Instance.dist₁_eq_dist]
  have hd₂ : I.dist₂ = 155 := by simp [I, Instance.dist₂_eq_dist, norm_smul]
  have hw₁_lt : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂ := by
    rw [hd₁, hd₂]; dsimp only [I]; norm_num
  have hnot_meet : ¬ (I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂) :=
    fun h ↦ by linarith [h.1]
  obtain ⟨t_c, htc_mem, htc_eq⟩ :=
    exists_circle_collision (R := 1 / 2) (v := 100) (t₀ := 1555 / 1000) (φ₀ := 0)
      (by norm_num) (by norm_num) O₁ O₂
  have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d4]
  have htc_ge : (1555 / 1000 : ℝ) ≤ t_c := htc_mem.1
  have htc_le : t_c ≤ 1555 / 1000 + 2 * Real.pi * (1 / 2) / 100 := htc_mem.2
  have htc_lt2 : t_c < 2 := by linarith
  have htc_in_solo : t_c ∈ Set.Icc 0 (I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁)) := by
    rw [hd₁]; dsimp only [I]; constructor <;> linarith
  have hcol_tc : circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_c =
      circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_c := by
    have h1 : circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_c =
        (1 / 2 : ℝ) • O₁ eastVec := by
      unfold circleSoloTraj
      have hd1 : dist I.pos₁ I.source = 0 := hd₁
      rw [hd1]; dsimp only [I]
      have hn1 : ¬ t_c ≤ 0 / 1 := by linarith
      have hn2 : ¬ t_c ≤ 0 / 1 + 1 / 1 := by linarith
      have hn3 : ¬ t_c ≤ 0 / 1 + 1 / 1 + 1 / (2 * 1) := by linarith
      have h4 : t_c ≤ 0 / 1 + 1 / 1 + 1 / 1 := by linarith
      simp only [hn1, hn2, hn3, h4, ↓reduceIte, zero_add]
    have h2 : circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_c =
        O₂ (circleTraj (1 / 2) 100 (1555 / 1000) 0 t_c) := by
      unfold circleSearchTraj
      have hd2 : dist I.pos₂ I.source = 155 := hd₂
      rw [hd2]; dsimp only [I]
      have hnum : (155 : ℝ) / 100 + 1 / (2 * 100) = 1555 / 1000 := by norm_num
      have hn1 : ¬ t_c ≤ 155 / 100 := by linarith
      simp only [hn1, ↓reduceIte]
      by_cases hr : t_c ≤ 155 / 100 + 1 / (2 * 100)
      · have heq : t_c = 1555 / 1000 := by linarith
        simp only [hr, ↓reduceIte, zero_add]
        rw [heq]
        have hcoef : (100 : ℝ) * (1555 / 1000 - 155 / 100) = 1 / 2 := by norm_num
        rw [hcoef, circleTraj_start, map_smul]
      · have hcir : t_c ≤ 155 / 100 + 1 / (2 * 100) + Real.pi * 1 / 100 := by linarith
        simp only [hr, hcir, ↓reduceIte, zero_add]
        rw [hnum]
    rw [h1, h2, ← map_smul, htc_eq]
  have hrun_eq : circleRendezvousAlg.run I O₁ O₂ =
      mkRelaySchedule I O₁ O₂ (I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁))
        (I.dist₁ / I.speed₁ + I.radius / I.speed₁)
        (by linarith [div_nonneg I.dist₁_nonneg I.speed₁_pos.le, div_pos I.radius_pos I.speed₁_pos])
        (circle_solo_le_end I.radius_pos I.speed₁_pos)
        (circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
        (circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
        (circleSoloTraj_zero I.speed₁_pos)
        (circleSearchTraj_zero I.speed₂_pos)
        (circleSoloTraj_lip I.radius_pos I.speed₁_pos)
        (circleSearchTraj_lip I.radius_pos I.speed₂_pos)
        (circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
        (circleSoloTraj_at_end I.radius_pos I.speed₁_pos) := by
    change circleRendezvousSchedule I O₁ O₂ = _
    unfold circleRendezvousSchedule
    dsimp only
    simp only [hnot_meet, hw₁_lt, ↓reduceIte]
  rw [hrun_eq]
  have hcases := mkRelaySchedule_time_cases (I := I) (O₁ := O₁) (O₂ := O₂)
    (T_solo := I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁))
    (t_pick := I.dist₁ / I.speed₁ + I.radius / I.speed₁)
    (htp_nn := by
      linarith [div_nonneg I.dist₁_nonneg I.speed₁_pos.le, div_pos I.radius_pos I.speed₁_pos])
    (htp_le := circle_solo_le_end I.radius_pos I.speed₁_pos)
    (f₁ := circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
    (f₂ := circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
    (hf₁_zero := circleSoloTraj_zero I.speed₁_pos)
    (hf₂_zero := circleSearchTraj_zero I.speed₂_pos)
    (hf₁_lip := circleSoloTraj_lip I.radius_pos I.speed₁_pos)
    (hf₂_lip := circleSearchTraj_lip I.radius_pos I.speed₂_pos)
    (hf₁_pick := circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
    (hf₁_deliv := circleSoloTraj_at_end I.radius_pos I.speed₁_pos)
  rcases hcases with ⟨hno, _⟩ | ⟨t_hit, hmem, hcol, hmin, hth_leT, htr1, htr2, _⟩
  · exact absurd hcol_tc (hno t_c htc_in_solo)
  · have hno_at_zero : ∀ t ∈ Set.Icc 0 (1 : ℝ),
        circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t ≠
        circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t := by
      intro t ht heq
      have h1 : circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t = 0 := by
        unfold circleSoloTraj
        have hd1 : dist I.pos₁ I.source = 0 := hd₁
        rw [hd1]; dsimp only [I]
        by_cases h0 : t ≤ 0 / 1
        · simp only [h0, ↓reduceIte, segTraj_self]
        · have hle1 : t ≤ 0 / 1 + 1 / 1 := by linarith [ht.2]
          simp only [h0, hle1, ↓reduceIte]
      have h2 : dist (circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t) 0 =
          155 - 100 * t := by
        unfold circleSearchTraj
        have hd2 : dist I.pos₂ I.source = 155 := hd₂
        rw [hd2]; dsimp only [I]
        have hle : t ≤ 155 / 100 := by linarith [ht.2]
        simp only [hle, ↓reduceIte]
        have := dist_segTraj_to_source (p := I.pos₂) (S := 0) (v := 100) (t := t)
          (by norm_num) ht.1 (by rw [hd2]; linarith [ht.2])
        rw [hd2] at this; exact this
      rw [← heq, h1, dist_self] at h2
      linarith [ht.2]
    have hth_gt1 : 1 < t_hit := by
      by_contra hle; exact hno_at_zero t_hit ⟨hmem.1, le_of_not_gt hle⟩ hcol
    have hsolo_ne0 : ∀ t, 1 < t →
        circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t ≠ I.source := by
      intro t ht heq
      unfold circleSoloTraj at heq
      have hd1 : dist I.pos₁ I.source = 0 := hd₁
      rw [hd1] at heq; dsimp only [I] at heq
      have hn1 : ¬ t ≤ 0 / 1 := by linarith
      have hn2 : ¬ t ≤ 0 / 1 + 1 / 1 := by linarith
      simp only [hn1, hn2, ↓reduceIte, zero_add] at heq
      have hnorm := congrArg norm heq
      split_ifs at hnorm with hm1 hm2
      · rw [norm_smul, O₁.norm_map, norm_eastVec, mul_one, norm_zero, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 1 * (t - (0 / 1 + 1 / 1)))] at hnorm
        linarith
      · rw [norm_smul, O₁.norm_map, norm_eastVec, mul_one, norm_zero, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hnorm
        linarith
      · have hpos : 0 < 1 / 2 + 1 * (t - (0 / 1 + 1 / 1 + 1 / 1)) := by
          have : 0 / 1 + 1 / 1 + 1 / 1 < t := lt_of_not_ge hm2; linarith
        rw [norm_smul, O₁.norm_map, norm_eastVec, mul_one, norm_zero, Real.norm_eq_abs,
          abs_of_pos hpos] at hnorm
        linarith
    have hth_ne0 : circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit ≠ I.source :=
      hsolo_ne0 t_hit hth_gt1
    have hextra := mkRelaySchedule_hit_traj_props (I := I) (O₁ := O₁) (O₂ := O₂)
      (T_solo := I.dist₁ / I.speed₁ + 5 * I.radius / (2 * I.speed₁))
      (t_pick := I.dist₁ / I.speed₁ + I.radius / I.speed₁)
      (htp_nn := by
        linarith [div_nonneg I.dist₁_nonneg I.speed₁_pos.le, div_pos I.radius_pos I.speed₁_pos])
      (htp_le := circle_solo_le_end I.radius_pos I.speed₁_pos)
      (f₁ := circleSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
      (f₂ := circleSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
      (hf₁_zero := circleSoloTraj_zero I.speed₁_pos)
      (hf₂_zero := circleSearchTraj_zero I.speed₂_pos)
      (hf₁_lip := circleSoloTraj_lip I.radius_pos I.speed₁_pos)
      (hf₂_lip := circleSearchTraj_lip I.radius_pos I.speed₂_pos)
      (hf₁_pick := circleSoloTraj_at_w I.radius_pos I.speed₁_pos)
      (hf₁_deliv := circleSoloTraj_at_end I.radius_pos I.speed₁_pos)
      hmem hcol hmin
    refine ⟨⟨t_hit, ⟨hmem.1, hth_leT⟩, by rw [htr1, htr2, hcol], by rw [htr1]; exact hth_ne0⟩,
      fun t ht heq ↦ ?_⟩
    rcases lt_trichotomy t t_hit with hlt | rfl | hgt
    · exact absurd heq (hextra.1 t ⟨ht.1, hlt⟩)
    · rw [htr1]; exact hth_ne0
    · have hpick : I.dist₁ / I.speed₁ + I.radius / I.speed₁ ≤ t_hit := by
        rw [hd₁]; dsimp only [I]; linarith
      rw [hextra.2 hpick (by dsimp only [I]; norm_num) t hgt]
      exact hth_ne0

end Papers.arxiv_2210_04080
end
