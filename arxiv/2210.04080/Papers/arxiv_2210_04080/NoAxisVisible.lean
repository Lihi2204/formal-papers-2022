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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# `NoAxis / VisibleBoundary` Model: Algorithm 3 and Lemma 4.3 (`lm:vb_upper`)

This module formalizes Algorithm 3 (`alg:online_noaxis_visibleboundary`, `main.tex:480-490`),
Lemma 4.3 (`lm:vb_upper`, `main.tex:493-557`), and its exact tightness (`lemma_vb_upper_tight`)
from Coleman, Kranakis, Krizanc, and Morales-Ponce (`arXiv:2210.04080`).

## Main definitions

- `visibleBoundarySchedule`, `visibleBoundaryAlg`: Algorithm 3 packaged as a genuine
  `NoAxisVisibleAlg` with `O(2)` frame equivariance and local F2F causality.

## Main results

- `lemma_vb_upper`: Algorithm 3 has competitive ratio at most `1 + √2`.
- `lemma_vb_upper_tight`: Algorithm 3's competitive ratio approaches `1 + √2` arbitrarily closely.
-/

public section

namespace Papers.arxiv_2210_04080

/-- Swapped helper: robot 2 carries the bomb via `waitThenRay` while robot 1 follows `f₁`. -/
public noncomputable def mkSingleCarrier₂Schedule (I : Instance) (u : Plane) (hu : ‖u‖ = 1)
    (t_rel : ℝ) (ht_rel : I.dist₂ / I.speed₂ ≤ t_rel) (f₁ : ℝ → Plane)
    (hf₁_zero : f₁ 0 = I.pos₁)
    (hf₁_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
        dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|) : DeliverySchedule I :=
  (mkSingleCarrier₁Schedule I.swap u hu t_rel ht_rel f₁ hf₁_zero hf₁_lip).swap

/-- Delivery time of `mkSingleCarrier₂Schedule`. -/
public lemma mkSingleCarrier₂Schedule_time {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₂ / I.speed₂ ≤ t_rel} {f₁ : ℝ → Plane} {hf₁_zero : f₁ 0 = I.pos₁}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
        dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|} :
    (mkSingleCarrier₂Schedule I u hu t_rel ht_rel f₁ hf₁_zero hf₁_lip).time =
      t_rel + I.radius / I.speed₂ := by
  exact (DeliverySchedule.swap_time _).trans mkSingleCarrier₁Schedule_time

/-- Robot 1 trajectory of `mkSingleCarrier₂Schedule`. -/
public lemma mkSingleCarrier₂Schedule_traj₁ {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₂ / I.speed₂ ≤ t_rel} {f₁ : ℝ → Plane} {hf₁_zero : f₁ 0 = I.pos₁}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
        dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|} :
    (mkSingleCarrier₂Schedule I u hu t_rel ht_rel f₁ hf₁_zero hf₁_lip).traj₁ = f₁ := by
  exact (DeliverySchedule.swap_traj₁ _).trans mkSingleCarrier₁Schedule_traj₂

/-- Robot 2 trajectory of `mkSingleCarrier₂Schedule`. -/
public lemma mkSingleCarrier₂Schedule_traj₂ {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₂ / I.speed₂ ≤ t_rel} {f₁ : ℝ → Plane} {hf₁_zero : f₁ 0 = I.pos₁}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
        dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|} :
    (mkSingleCarrier₂Schedule I u hu t_rel ht_rel f₁ hf₁_zero hf₁_lip).traj₂ =
      waitThenRay I.pos₂ I.source u I.speed₂ t_rel := by
  exact (DeliverySchedule.swap_traj₂ _).trans mkSingleCarrier₁Schedule_traj₁

/-- Bomb trajectory of `mkSingleCarrier₂Schedule`. -/
public lemma mkSingleCarrier₂Schedule_bomb {I : Instance} {u : Plane} {hu : ‖u‖ = 1} {t_rel : ℝ}
    {ht_rel : I.dist₂ / I.speed₂ ≤ t_rel} {f₁ : ℝ → Plane} {hf₁_zero : f₁ 0 = I.pos₁}
    {hf₁_lip : ∀ t ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
      ∀ t' ∈ Set.Icc 0 (t_rel + I.radius / I.speed₂),
        dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'|} (t : ℝ) :
    (mkSingleCarrier₂Schedule I u hu t_rel ht_rel f₁ hf₁_zero hf₁_lip).bomb t =
      if t ≤ t_rel then I.source else I.source + (I.speed₂ * (t - t_rel)) • u := by
  exact (congrFun (DeliverySchedule.swap_bomb _) t).trans (mkSingleCarrier₁Schedule_bomb t)

/-- Delivery schedule of Algorithm 3 (`main.tex:480-490`): each robot moves to `S` and waits
duration `D / v`; if the other robot arrives before its wait ends, the faster robot delivers;
otherwise the waiting robot delivers alone along its local `+eastVec`. -/
public noncomputable def visibleBoundarySchedule (I : Instance) (O₁ O₂ : PlaneIsometry) :
    DeliverySchedule I :=
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let w₁ := t₁ + I.radius / I.speed₁
  let w₂ := t₂ + I.radius / I.speed₂
  if t₂ ≤ w₁ ∧ t₁ ≤ w₂ then
    let t_m := max t₁ t₂
    if I.speed₂ ≤ I.speed₁ then
      mkSingleCarrier₁Schedule I (O₁ eastVec) (by rw [O₁.norm_map, norm_eastVec]) t_m
        (le_max_left _ _) (segTraj I.pos₂ I.source 0 t₂) (segTraj_of_le le_rfl)
        (fun t _ t' _ ↦ segTraj_lip I.speed₂_pos.le (div_nonneg I.dist₂_nonneg I.speed₂_pos.le)
          (by have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
              rw [Instance.dist₂_eq_dist, sub_zero, mul_div_cancel₀ _ hv₂])
          t t')
    else
      mkSingleCarrier₂Schedule I (O₂ eastVec) (by rw [O₂.norm_map, norm_eastVec]) t_m
        (le_max_right _ _) (segTraj I.pos₁ I.source 0 t₁) (segTraj_of_le le_rfl)
        (fun t _ t' _ ↦ segTraj_lip I.speed₁_pos.le (div_nonneg I.dist₁_nonneg I.speed₁_pos.le)
          (by have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
              rw [Instance.dist₁_eq_dist, sub_zero, mul_div_cancel₀ _ hv₁])
          t t')
  else if w₁ < t₂ then
    mkSingleCarrier₁Schedule I (O₁ eastVec) (by rw [O₁.norm_map, norm_eastVec]) w₁
      (by linarith [div_pos I.radius_pos I.speed₁_pos]) (segTraj I.pos₂ I.source 0 t₂)
      (segTraj_of_le le_rfl)
      (fun t _ t' _ ↦ segTraj_lip I.speed₂_pos.le (div_nonneg I.dist₂_nonneg I.speed₂_pos.le)
        (by have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            rw [Instance.dist₂_eq_dist, sub_zero, mul_div_cancel₀ _ hv₂])
        t t')
  else
    mkSingleCarrier₂Schedule I (O₂ eastVec) (by rw [O₂.norm_map, norm_eastVec]) w₂
      (by linarith [div_pos I.radius_pos I.speed₂_pos]) (segTraj I.pos₁ I.source 0 t₁)
      (segTraj_of_le le_rfl)
      (fun t _ t' _ ↦ segTraj_lip I.speed₁_pos.le (div_nonneg I.dist₁_nonneg I.speed₁_pos.le)
        (by have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            rw [Instance.dist₁_eq_dist, sub_zero, mul_div_cancel₀ _ hv₁])
        t t')

/-- Exact delivery time of Algorithm 3 (`visibleBoundarySchedule`). -/
public lemma visibleBoundarySchedule_time (I : Instance) (O₁ O₂ : PlaneIsometry) :
    (visibleBoundarySchedule I O₁ O₂).time =
      let t₁ := I.dist₁ / I.speed₁
      let t₂ := I.dist₂ / I.speed₂
      let w₁ := t₁ + I.radius / I.speed₁
      let w₂ := t₂ + I.radius / I.speed₂
      if t₂ ≤ w₁ ∧ t₁ ≤ w₂ then max t₁ t₂ + I.radius / max I.speed₁ I.speed₂
      else if w₁ < t₂ then w₁ + I.radius / I.speed₁
      else w₂ + I.radius / I.speed₂ := by
  unfold visibleBoundarySchedule
  dsimp only
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte]
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_time, max_eq_left h12]
    · simp only [h12, ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_time, max_eq_right (le_of_not_ge h12)]
  · simp only [hmeet, ↓reduceIte]
    by_cases h1 : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂
    · simp only [h1, ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_time]
    · simp only [h1, ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_time]

/-- In the meet-at-source branch, both robots of `visibleBoundarySchedule` are at `S` at time
`max (I.dist₁ / I.speed₁) (I.dist₂ / I.speed₂)`. -/
public lemma visibleBoundarySchedule_meet_eq (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hmeet : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂) :
    let t_m := max (I.dist₁ / I.speed₁) (I.dist₂ / I.speed₂)
    (visibleBoundarySchedule I O₁ O₂).traj₁ t_m = I.source ∧
    (visibleBoundarySchedule I O₁ O₂).traj₂ t_m = I.source := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have hseg₁ : segTraj I.pos₁ I.source 0 t₁ (max t₁ t₂) = I.source := by
    rcases eq_or_lt_of_le ht₁_nn with h0 | hpos
    · have hp : I.pos₁ = I.source :=
        dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
      rw [hp, segTraj_self]
    · exact segTraj_of_ge hpos (le_max_left _ _)
  have hseg₂ : segTraj I.pos₂ I.source 0 t₂ (max t₁ t₂) = I.source := by
    rcases eq_or_lt_of_le ht₂_nn with h0 | hpos
    · have hp : I.pos₂ = I.source :=
        dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
      rw [hp, segTraj_self]
    · exact segTraj_of_ge hpos (le_max_right _ _)
  unfold visibleBoundarySchedule
  dsimp only
  simp only [hmeet, and_self, ↓reduceIte]
  by_cases h12 : I.speed₂ ≤ I.speed₁
  · simp only [h12, ↓reduceIte, mkSingleCarrier₁Schedule_traj₁, mkSingleCarrier₁Schedule_traj₂]
    exact ⟨waitThenRay_of_arr_le_rel I.speed₁_pos (le_max_left _ _) le_rfl, hseg₂⟩
  · simp only [h12, ↓reduceIte, mkSingleCarrier₂Schedule_traj₁, mkSingleCarrier₂Schedule_traj₂]
    exact ⟨hseg₁, waitThenRay_of_arr_le_rel I.speed₂_pos (le_max_right _ _) le_rfl⟩

/-- In the meet-at-source branch, the bomb stays at `S` for all `t ≤ max t₁ t₂`. -/
public lemma visibleBoundarySchedule_bomb_of_meet (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hmeet : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂)
    {t : ℝ} (ht : t ≤ max (I.dist₁ / I.speed₁) (I.dist₂ / I.speed₂)) :
    (visibleBoundarySchedule I O₁ O₂).bomb t = I.source := by
  unfold visibleBoundarySchedule
  dsimp only
  simp only [hmeet, and_self, ↓reduceIte]
  by_cases h12 : I.speed₂ ≤ I.speed₁
  · simp only [h12, ↓reduceIte, mkSingleCarrier₁Schedule_bomb, ht]
  · simp only [h12, ↓reduceIte, mkSingleCarrier₂Schedule_bomb, ht]

public lemma visibleBoundarySchedule_local₁ (I : Instance) (O₁ O₂ : PlaneIsometry)
    {t₀ : ℝ} (hno : ∀ t ∈ Set.Ico 0 t₀,
      (visibleBoundarySchedule I O₁ O₂).traj₁ t ≠ (visibleBoundarySchedule I O₁ O₂).traj₂ t) :
    let t₁ := I.dist₁ / I.speed₁
    let w₁ := t₁ + I.radius / I.speed₁
    let w₂ := I.dist₂ / I.speed₂ + I.radius / I.speed₂
    (∀ t ∈ Set.Icc 0 t₀,
      O₁.symm ((visibleBoundarySchedule I O₁ O₂).traj₁ t - I.source) =
        if w₂ < t₁ then segTraj (O₁.symm (I.pos₁ - I.source)) 0 0 t₁ t
        else if t ≤ t₁ then segTraj (O₁.symm (I.pos₁ - I.source)) 0 0 t₁ t
        else if t ≤ w₁ then 0
        else (I.speed₁ * (t - w₁)) • eastVec) := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let w₁ := t₁ + I.radius / I.speed₁
  let w₂ := t₂ + I.radius / I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have ht₁_lt_w₁ : t₁ < w₁ := by linarith [div_pos I.radius_pos I.speed₁_pos]
  have ht₂_lt_w₂ : t₂ < w₂ := by linarith [div_pos I.radius_pos I.speed₂_pos]
  unfold visibleBoundarySchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hmeet : t₂ ≤ w₁ ∧ t₁ ≤ w₂
  · simp only [show I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂ from hmeet,
      and_self, ↓reduceIte] at hno ⊢
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ w₂ < t₁ := not_lt.mpr hmeet.2
      have ht₀_le : t₀ ≤ max t₁ t₂ := by
        by_contra hlt
        have hm_lt : max t₁ t₂ < t₀ := lt_of_not_ge hlt
        have hm_nn : 0 ≤ max t₁ t₂ := ht₁_nn.trans (le_max_left _ _)
        have h1_at : waitThenRay I.pos₁ I.source (O₁ eastVec) I.speed₁ (max t₁ t₂) (max t₁ t₂) =
            I.source := waitThenRay_of_arr_le_rel I.speed₁_pos (le_max_left _ _) le_rfl
        have h2_at : segTraj I.pos₂ I.source 0 t₂ (max t₁ t₂) = I.source := by
          rcases eq_or_lt_of_le ht₂_nn with h0 | hpos
          · have hp : I.pos₂ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
            rw [hp, segTraj_self]
          · exact segTraj_of_ge hpos (le_max_right _ _)
        exact hno (max t₁ t₂) ⟨hm_nn, hm_lt⟩ (by
          rw [mkSingleCarrier₁Schedule_traj₁, mkSingleCarrier₁Schedule_traj₂, h1_at, h2_at])
      intro t ht
      have htle : t ≤ max t₁ t₂ := ht.2.trans ht₀_le
      have htle_w₁ : t ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ :=
        htle.trans (max_le ht₁_lt_w₁.le hmeet.1)
      simp only [show ¬ (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁) from hnot,
        ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_traj₁]
      by_cases hta : t ≤ I.dist₁ / I.speed₁
      · simp only [hta, ↓reduceIte]
        rw [waitThenRay_of_le_arr hta, symm_segTraj_to_source]; rfl
      · simp only [hta, htle_w₁, ↓reduceIte]
        rw [waitThenRay_of_arr_le_rel I.speed₁_pos (le_of_not_ge hta) htle, sub_self, map_zero]
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ w₂ < t₁ := not_lt.mpr hmeet.2
      have ht₀_le : t₀ ≤ max t₁ t₂ := by
        by_contra hlt
        have hm_lt : max t₁ t₂ < t₀ := lt_of_not_ge hlt
        have hm_nn : 0 ≤ max t₁ t₂ := ht₁_nn.trans (le_max_left _ _)
        have h2_at : waitThenRay I.pos₂ I.source (O₂ eastVec) I.speed₂ (max t₁ t₂) (max t₁ t₂) =
            I.source := waitThenRay_of_arr_le_rel I.speed₂_pos (le_max_right _ _) le_rfl
        have h1_at : segTraj I.pos₁ I.source 0 t₁ (max t₁ t₂) = I.source := by
          rcases eq_or_lt_of_le ht₁_nn with h0 | hpos
          · have hp : I.pos₁ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
            rw [hp, segTraj_self]
          · exact segTraj_of_ge hpos (le_max_left _ _)
        exact hno (max t₁ t₂) ⟨hm_nn, hm_lt⟩ (by
          rw [mkSingleCarrier₂Schedule_traj₁, mkSingleCarrier₂Schedule_traj₂]
          exact h1_at.trans h2_at.symm)
      intro t ht
      have htle_w₁ : t ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ :=
        (ht.2.trans ht₀_le).trans (max_le ht₁_lt_w₁.le hmeet.1)
      simp only [show ¬ (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁) from hnot,
        ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_traj₁, symm_segTraj_to_source]
      by_cases hta : t ≤ I.dist₁ / I.speed₁
      · simp only [hta, ↓reduceIte]
      · simp only [hta, htle_w₁, ↓reduceIte]
        rcases eq_or_lt_of_le ht₁_nn with h0 | hpos
        · have hp : I.pos₁ = I.source :=
            dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
          rw [hp, sub_self, map_zero, segTraj_self]
        · exact segTraj_of_ge hpos (le_of_not_ge hta)
  · simp only [show ¬ (I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂) from hmeet,
      ↓reduceIte] at hno ⊢
    by_cases h1 : w₁ < t₂
    · simp only [show I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂ from h1,
        ↓reduceIte] at hno ⊢
      have hnot : ¬ w₂ < t₁ := by linarith
      intro t _
      simp only [show ¬ (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁) from hnot,
        ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_traj₁]
      by_cases hta : t ≤ I.dist₁ / I.speed₁
      · simp only [hta, ↓reduceIte]
        rw [waitThenRay_of_le_arr hta, symm_segTraj_to_source]; rfl
      · by_cases htw : t ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁
        · simp only [hta, htw, ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel I.speed₁_pos (le_of_not_ge hta) htw, sub_self, map_zero]
        · simp only [hta, htw, ↓reduceIte]
          rw [waitThenRay_of_ge_rel I.speed₁_pos ht₁_lt_w₁.le (le_of_not_ge htw),
            add_sub_cancel_left, map_smul, O₁.symm_apply_apply]
    · simp only [show ¬ I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂ from h1,
        ↓reduceIte] at hno ⊢
      have h2 : w₂ < t₁ := by
        by_contra hle
        exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      intro t _
      simp only [show I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁ from h2,
        ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_traj₁]
      exact symm_segTraj_to_source O₁ I.pos₁ I.source t₁ t

private lemma visibleBoundarySchedule_swap_time (I : Instance) (O₁ O₂ : PlaneIsometry) :
    (visibleBoundarySchedule I.swap O₂ O₁).time = (visibleBoundarySchedule I O₁ O₂).time := by
  rw [visibleBoundarySchedule_time, visibleBoundarySchedule_time]
  simp only [Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_radius, Instance.swap_speed₁,
    Instance.swap_speed₂]
  simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist]
  by_cases hmeet : dist I.pos₂ I.source / I.speed₂ ≤
      dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ ∧
      dist I.pos₁ I.source / I.speed₁ ≤
      dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte]
    rw [max_comm (dist I.pos₂ I.source / I.speed₂), max_comm I.speed₂]
  · have hmeet' : ¬ (dist I.pos₁ I.source / I.speed₁ ≤
        dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ ∧
        dist I.pos₂ I.source / I.speed₂ ≤
        dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁) := fun h ↦ hmeet ⟨h.2, h.1⟩
    simp only [hmeet, hmeet', ↓reduceIte]
    by_cases h1 : dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ <
        dist I.pos₂ I.source / I.speed₂
    · have h2 : ¬ dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ <
          dist I.pos₁ I.source / I.speed₁ := by
        linarith [div_pos I.radius_pos I.speed₁_pos, div_pos I.radius_pos I.speed₂_pos]
      simp only [h1, h2, ↓reduceIte]
    · have h2 : dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ <
          dist I.pos₁ I.source / I.speed₁ := by
        by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      simp only [h1, h2, ↓reduceIte]

public lemma visibleBoundarySchedule_local₂ (I : Instance) (O₁ O₂ : PlaneIsometry)
    {t₀ : ℝ} (hno : ∀ t ∈ Set.Ico 0 t₀,
      (visibleBoundarySchedule I O₁ O₂).traj₂ t ≠ (visibleBoundarySchedule I O₁ O₂).traj₁ t) :
    let t₂ := I.dist₂ / I.speed₂
    let w₂ := t₂ + I.radius / I.speed₂
    let w₁ := I.dist₁ / I.speed₁ + I.radius / I.speed₁
    (∀ t ∈ Set.Icc 0 t₀,
      O₂.symm ((visibleBoundarySchedule I O₁ O₂).traj₂ t - I.source) =
        if w₁ < t₂ then segTraj (O₂.symm (I.pos₂ - I.source)) 0 0 t₂ t
        else if t ≤ t₂ then segTraj (O₂.symm (I.pos₂ - I.source)) 0 0 t₂ t
        else if t ≤ w₂ then 0
        else (I.speed₂ * (t - w₂)) • eastVec) := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let w₁ := t₁ + I.radius / I.speed₁
  let w₂ := t₂ + I.radius / I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have ht₁_lt_w₁ : t₁ < w₁ := by linarith [div_pos I.radius_pos I.speed₁_pos]
  have ht₂_lt_w₂ : t₂ < w₂ := by linarith [div_pos I.radius_pos I.speed₂_pos]
  unfold visibleBoundarySchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hmeet : t₂ ≤ w₁ ∧ t₁ ≤ w₂
  · simp only [show I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂ from hmeet,
      and_self, ↓reduceIte] at hno ⊢
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ w₁ < t₂ := not_lt.mpr hmeet.1
      have ht₀_le : t₀ ≤ max t₁ t₂ := by
        by_contra hlt
        have hm_lt : max t₁ t₂ < t₀ := lt_of_not_ge hlt
        have hm_nn : 0 ≤ max t₁ t₂ := ht₁_nn.trans (le_max_left _ _)
        have h1_at : waitThenRay I.pos₁ I.source (O₁ eastVec) I.speed₁ (max t₁ t₂) (max t₁ t₂) =
            I.source := waitThenRay_of_arr_le_rel I.speed₁_pos (le_max_left _ _) le_rfl
        have h2_at : segTraj I.pos₂ I.source 0 t₂ (max t₁ t₂) = I.source := by
          rcases eq_or_lt_of_le ht₂_nn with h0 | hpos
          · have hp : I.pos₂ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
            rw [hp, segTraj_self]
          · exact segTraj_of_ge hpos (le_max_right _ _)
        exact hno (max t₁ t₂) ⟨hm_nn, hm_lt⟩ (by
          rw [mkSingleCarrier₁Schedule_traj₁, mkSingleCarrier₁Schedule_traj₂, h1_at, h2_at])
      intro t ht
      have htle_w₂ : t ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂ :=
        (ht.2.trans ht₀_le).trans (max_le hmeet.2 ht₂_lt_w₂.le)
      simp only [show ¬ (I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂) from hnot,
        ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_traj₂, symm_segTraj_to_source]
      by_cases hta : t ≤ I.dist₂ / I.speed₂
      · simp only [hta, ↓reduceIte]
      · simp only [hta, htle_w₂, ↓reduceIte]
        rcases eq_or_lt_of_le ht₂_nn with h0 | hpos
        · have hp : I.pos₂ = I.source :=
            dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
          rw [hp, sub_self, map_zero, segTraj_self]
        · exact segTraj_of_ge hpos (le_of_not_ge hta)
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ w₁ < t₂ := not_lt.mpr hmeet.1
      have ht₀_le : t₀ ≤ max t₁ t₂ := by
        by_contra hlt
        have hm_lt : max t₁ t₂ < t₀ := lt_of_not_ge hlt
        have hm_nn : 0 ≤ max t₁ t₂ := ht₁_nn.trans (le_max_left _ _)
        have h2_at : waitThenRay I.pos₂ I.source (O₂ eastVec) I.speed₂ (max t₁ t₂) (max t₁ t₂) =
            I.source := waitThenRay_of_arr_le_rel I.speed₂_pos (le_max_right _ _) le_rfl
        have h1_at : segTraj I.pos₁ I.source 0 t₁ (max t₁ t₂) = I.source := by
          rcases eq_or_lt_of_le ht₁_nn with h0 | hpos
          · have hp : I.pos₁ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
            rw [hp, segTraj_self]
          · exact segTraj_of_ge hpos (le_max_left _ _)
        exact hno (max t₁ t₂) ⟨hm_nn, hm_lt⟩ (by
          rw [mkSingleCarrier₂Schedule_traj₁, mkSingleCarrier₂Schedule_traj₂]
          exact h2_at.trans h1_at.symm)
      intro t ht
      have htle : t ≤ max t₁ t₂ := ht.2.trans ht₀_le
      have htle_w₂ : t ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂ :=
        htle.trans (max_le hmeet.2 ht₂_lt_w₂.le)
      simp only [show ¬ (I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂) from hnot,
        ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_traj₂]
      by_cases hta : t ≤ I.dist₂ / I.speed₂
      · simp only [hta, ↓reduceIte]
        rw [waitThenRay_of_le_arr hta, symm_segTraj_to_source]; rfl
      · simp only [hta, htle_w₂, ↓reduceIte]
        rw [waitThenRay_of_arr_le_rel I.speed₂_pos (le_of_not_ge hta) htle, sub_self, map_zero]
  · simp only [show ¬ (I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂) from hmeet,
      ↓reduceIte] at hno ⊢
    by_cases h1 : w₁ < t₂
    · simp only [show I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂ from h1,
        ↓reduceIte] at hno ⊢
      intro t _
      rw [mkSingleCarrier₁Schedule_traj₂]
      exact symm_segTraj_to_source O₂ I.pos₂ I.source t₂ t
    · simp only [show ¬ I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂ from h1,
        ↓reduceIte] at hno ⊢
      intro t _
      rw [mkSingleCarrier₂Schedule_traj₂]
      by_cases hta : t ≤ I.dist₂ / I.speed₂
      · simp only [hta, ↓reduceIte]
        rw [waitThenRay_of_le_arr hta, symm_segTraj_to_source]; rfl
      · by_cases htw : t ≤ I.dist₂ / I.speed₂ + I.radius / I.speed₂
        · simp only [hta, htw, ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel I.speed₂_pos (le_of_not_ge hta) htw, sub_self, map_zero]
        · simp only [hta, htw, ↓reduceIte]
          rw [waitThenRay_of_ge_rel I.speed₂_pos ht₂_lt_w₂.le (le_of_not_ge htw),
            add_sub_cancel_left, map_smul, O₂.symm_apply_apply]

/-- **Algorithm 3 (`alg:online_noaxis_visibleboundary`, `main.tex:480-490`)** packaged as a genuine
`NoAxisVisibleAlg`. -/
public noncomputable def visibleBoundaryAlg : NoAxisVisibleAlg where
  run := visibleBoundarySchedule
  frame_equivariant := fun I O₁ O₂ Q S' ↦ by
    unfold visibleBoundarySchedule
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
      by_cases h12 : I.speed₂ ≤ I.speed₁
      · simp only [h12, ↓reduceIte]
        refine ⟨by rw [mkSingleCarrier₁Schedule_time, mkSingleCarrier₁Schedule_time, hd₁, hd₂,
            Instance.transform_radius, Instance.transform_speed₁],
          fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
        · rw [mkSingleCarrier₁Schedule_traj₁, mkSingleCarrier₁Schedule_traj₁, hd₁, hd₂]
          exact waitThenRay_transform Q I.pos₁ I.source (O₁ eastVec) S' I.speed₁ _ t
        · rw [mkSingleCarrier₁Schedule_traj₂, mkSingleCarrier₁Schedule_traj₂, hd₂]
          simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q I.pos₂ I.source I.source S' 0 (dist I.pos₂ I.source / I.speed₂) t
        · rw [mkSingleCarrier₁Schedule_bomb, mkSingleCarrier₁Schedule_bomb, hd₁, hd₂]
          split_ifs
          · simp
          · rw [add_sub_cancel_left, map_smul]; rfl
      · simp only [h12, ↓reduceIte]
        refine ⟨by rw [mkSingleCarrier₂Schedule_time, mkSingleCarrier₂Schedule_time, hd₁, hd₂,
            Instance.transform_radius, Instance.transform_speed₂],
          fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
        · rw [mkSingleCarrier₂Schedule_traj₁, mkSingleCarrier₂Schedule_traj₁, hd₁]
          simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q I.pos₁ I.source I.source S' 0 (dist I.pos₁ I.source / I.speed₁) t
        · rw [mkSingleCarrier₂Schedule_traj₂, mkSingleCarrier₂Schedule_traj₂, hd₁, hd₂]
          exact waitThenRay_transform Q I.pos₂ I.source (O₂ eastVec) S' I.speed₂ _ t
        · rw [mkSingleCarrier₂Schedule_bomb, mkSingleCarrier₂Schedule_bomb, hd₁, hd₂]
          split_ifs
          · simp
          · rw [add_sub_cancel_left, map_smul]; rfl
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
        refine ⟨by rw [mkSingleCarrier₁Schedule_time, mkSingleCarrier₁Schedule_time, hd₁,
            Instance.transform_radius, Instance.transform_speed₁],
          fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
        · rw [mkSingleCarrier₁Schedule_traj₁, mkSingleCarrier₁Schedule_traj₁, hd₁]
          exact waitThenRay_transform Q I.pos₁ I.source (O₁ eastVec) S' I.speed₁ _ t
        · rw [mkSingleCarrier₁Schedule_traj₂, mkSingleCarrier₁Schedule_traj₂, hd₂]
          simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q I.pos₂ I.source I.source S' 0 (dist I.pos₂ I.source / I.speed₂) t
        · rw [mkSingleCarrier₁Schedule_bomb, mkSingleCarrier₁Schedule_bomb, hd₁]
          split_ifs
          · simp
          · rw [add_sub_cancel_left, map_smul]; rfl
      · have h1' : ¬ dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ + I.radius / I.speed₁ <
            dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ := by rw [hd₁, hd₂]; exact h1
        simp only [h1, h1', ↓reduceIte]
        refine ⟨by rw [mkSingleCarrier₂Schedule_time, mkSingleCarrier₂Schedule_time, hd₂,
            Instance.transform_radius, Instance.transform_speed₂],
          fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
        · rw [mkSingleCarrier₂Schedule_traj₁, mkSingleCarrier₂Schedule_traj₁, hd₁]
          simpa only [sub_self, map_zero, add_zero] using
            segTraj_transform Q I.pos₁ I.source I.source S' 0 (dist I.pos₁ I.source / I.speed₁) t
        · rw [mkSingleCarrier₂Schedule_traj₂, mkSingleCarrier₂Schedule_traj₂, hd₂]
          exact waitThenRay_transform Q I.pos₂ I.source (O₂ eastVec) S' I.speed₂ _ t
        · rw [mkSingleCarrier₂Schedule_bomb, mkSingleCarrier₂Schedule_bomb, hd₂]
          split_ifs
          · simp
          · rw [add_sub_cancel_left, map_smul]; rfl
  local_causal₁ := fun I I' O₁ O₂ O₁' O₂' hD hv₁ hq₁ t₀ ht₀ _ _ hnoI hnoI' hobs t ht ↦ by
    have hd₁ : I.dist₁ = I'.dist₁ := by
      have h1 : ‖O₁.symm (I.pos₁ - I.source)‖ = ‖O₁'.symm (I'.pos₁ - I'.source)‖ :=
        congrArg norm hq₁
      simpa [Instance.dist₁_eq_dist, dist_eq_norm, -map_sub] using h1
    have ht₁_eq : I.dist₁ / I.speed₁ = I'.dist₁ / I'.speed₁ := by rw [hd₁, hv₁]
    have hw₁_eq : I.dist₁ / I.speed₁ + I.radius / I.speed₁ =
        I'.dist₁ / I'.speed₁ + I'.radius / I'.speed₁ := by rw [hd₁, hD, hv₁]
    have hL := visibleBoundarySchedule_local₁ I O₁ O₂ hnoI t ht
    have hR := visibleBoundarySchedule_local₁ I' O₁' O₂' hnoI' t ht
    rw [hL, hR, hq₁, hw₁_eq, ht₁_eq, hv₁]
    rcases le_or_gt t (I'.dist₁ / I'.speed₁) with hle | hgt
    · split_ifs <;> rfl
    · -- `t > t₁`: so `t₁ ∈ [0, t₀)`, hence bomb presence at `S` at time `t₁` decides `w₂ < t₁`.
      have ht₁_mem : I'.dist₁ / I'.speed₁ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg I'.dist₁_nonneg I'.speed₁_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₁_at : (visibleBoundarySchedule I O₁ O₂).traj₁ (I'.dist₁ / I'.speed₁) =
          I.source := by
        have hloc := visibleBoundarySchedule_local₁ I O₁ O₂ hnoI (I'.dist₁ / I'.speed₁)
          ⟨ht₁_mem.1, ht₁_mem.2.le⟩
        have h0 : segTraj (O₁.symm (I.pos₁ - I.source)) 0 0 (I.dist₁ / I.speed₁)
            (I.dist₁ / I.speed₁) = 0 :=
          segTraj_right (div_nonneg I.dist₁_nonneg I.speed₁_pos.le) fun h0 ↦ by
            have hp : I.pos₁ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
            simp [hp]
        rw [← ht₁_eq] at hloc
        have hzero : O₁.symm ((visibleBoundarySchedule I O₁ O₂).traj₁ (I.dist₁ / I.speed₁) -
            I.source) = 0 := by
          rw [hloc]
          by_cases hw : I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁
          · simp only [hw, ↓reduceIte]; exact h0
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
        rw [← ht₁_eq]
        exact sub_eq_zero.mp (O₁.symm.injective (by simpa using hzero))
      have hbomb_iff :
          ((visibleBoundarySchedule I O₁ O₂).bomb (I'.dist₁ / I'.speed₁) = I.source ↔
            ¬ (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I.dist₁ / I.speed₁)) ∧
          ((visibleBoundarySchedule I' O₁' O₂').bomb (I'.dist₁ / I'.speed₁) = I'.source ↔
            ¬ (I'.dist₂ / I'.speed₂ + I'.radius / I'.speed₂ < I'.dist₁ / I'.speed₁)) := by
        have haux : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry),
            (visibleBoundarySchedule J P₁ P₂).bomb (J.dist₁ / J.speed₁) = J.source ↔
              ¬ (J.dist₂ / J.speed₂ + J.radius / J.speed₂ < J.dist₁ / J.speed₁) := by
          intro J P₁ P₂
          unfold visibleBoundarySchedule
          dsimp only
          by_cases hmeet : J.dist₂ / J.speed₂ ≤ J.dist₁ / J.speed₁ + J.radius / J.speed₁ ∧
              J.dist₁ / J.speed₁ ≤ J.dist₂ / J.speed₂ + J.radius / J.speed₂
          · simp only [hmeet, and_self, ↓reduceIte]
            by_cases h12 : J.speed₂ ≤ J.speed₁
            · simp only [h12, ↓reduceIte]
              rw [mkSingleCarrier₁Schedule_bomb]
              simp [hmeet.2]
            · simp only [h12, ↓reduceIte]
              rw [mkSingleCarrier₂Schedule_bomb]
              simp [hmeet.2]
          · simp only [hmeet, ↓reduceIte]
            by_cases h1 : J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂
            · simp only [h1, ↓reduceIte]
              rw [mkSingleCarrier₁Schedule_bomb]
              have hnot : ¬ J.dist₂ / J.speed₂ + J.radius / J.speed₂ < J.dist₁ / J.speed₁ := by
                linarith [div_pos J.radius_pos J.speed₁_pos, div_pos J.radius_pos J.speed₂_pos]
              simp [hnot, div_nonneg J.radius_pos.le J.speed₁_pos.le]
            · simp only [h1, ↓reduceIte]
              rw [mkSingleCarrier₂Schedule_bomb]
              have h2 : J.dist₂ / J.speed₂ + J.radius / J.speed₂ < J.dist₁ / J.speed₁ := by
                by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
              have hnot_le : ¬ J.dist₁ / J.speed₁ ≤ J.dist₂ / J.speed₂ + J.radius / J.speed₂ :=
                not_le.mpr h2
              simp only [hnot_le, h2, ↓reduceIte, not_true_eq_false, iff_false]
              intro heq
              have h0 : (J.speed₂ * (J.dist₁ / J.speed₁ -
                  (J.dist₂ / J.speed₂ + J.radius / J.speed₂))) • P₂ eastVec = 0 := by
                simpa using congrArg (· - J.source) heq
              have hnorm := congrArg norm h0
              rw [norm_smul, P₂.norm_map, norm_eastVec, mul_one, norm_zero, Real.norm_eq_abs,
                abs_of_pos (mul_pos J.speed₂_pos (sub_pos.mpr h2))] at hnorm
              linarith [mul_pos J.speed₂_pos (sub_pos.mpr h2)]
        exact ⟨by rw [← ht₁_eq]; exact haux I O₁ O₂, haux I' O₁' O₂'⟩
      have hcase_iff :
          (I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I'.dist₁ / I'.speed₁) ↔
          (I'.dist₂ / I'.speed₂ + I'.radius / I'.speed₂ < I'.dist₁ / I'.speed₁) := by
        have ho := hobs (I'.dist₁ / I'.speed₁) ht₁_mem (Or.inl htraj₁_at)
        rw [ht₁_eq] at hbomb_iff
        tauto
      by_cases hw₂ : I.dist₂ / I.speed₂ + I.radius / I.speed₂ < I'.dist₁ / I'.speed₁
      · simp [hw₂, hcase_iff.mp hw₂]
      · simp [hw₂, mt hcase_iff.mpr hw₂]
  local_causal₂ := fun I I' O₁ O₂ O₁' O₂' hD hv₂ hq₂ t₀ ht₀ _ _ hnoI hnoI' hobs t ht ↦ by
    have hd₂ : I.dist₂ = I'.dist₂ := by
      have h1 : ‖O₂.symm (I.pos₂ - I.source)‖ = ‖O₂'.symm (I'.pos₂ - I'.source)‖ :=
        congrArg norm hq₂
      simpa [Instance.dist₂_eq_dist, dist_eq_norm, -map_sub] using h1
    have ht₂_eq : I.dist₂ / I.speed₂ = I'.dist₂ / I'.speed₂ := by rw [hd₂, hv₂]
    have hw₂_eq : I.dist₂ / I.speed₂ + I.radius / I.speed₂ =
        I'.dist₂ / I'.speed₂ + I'.radius / I'.speed₂ := by rw [hd₂, hD, hv₂]
    have hL := visibleBoundarySchedule_local₂ I O₁ O₂ hnoI t ht
    have hR := visibleBoundarySchedule_local₂ I' O₁' O₂' hnoI' t ht
    rw [hL, hR, hq₂, hw₂_eq, ht₂_eq, hv₂]
    rcases le_or_gt t (I'.dist₂ / I'.speed₂) with hle | hgt
    · split_ifs <;> rfl
    · have ht₂_mem : I'.dist₂ / I'.speed₂ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg I'.dist₂_nonneg I'.speed₂_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₂_at : (visibleBoundarySchedule I O₁ O₂).traj₂ (I'.dist₂ / I'.speed₂) =
          I.source := by
        have hloc := visibleBoundarySchedule_local₂ I O₁ O₂ hnoI (I'.dist₂ / I'.speed₂)
          ⟨ht₂_mem.1, ht₂_mem.2.le⟩
        have h0 : segTraj (O₂.symm (I.pos₂ - I.source)) 0 0 (I.dist₂ / I.speed₂)
            (I.dist₂ / I.speed₂) = 0 :=
          segTraj_right (div_nonneg I.dist₂_nonneg I.speed₂_pos.le) fun h0 ↦ by
            have hp : I.pos₂ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
            simp [hp]
        rw [← ht₂_eq] at hloc
        have hzero : O₂.symm ((visibleBoundarySchedule I O₁ O₂).traj₂ (I.dist₂ / I.speed₂) -
            I.source) = 0 := by
          rw [hloc]
          by_cases hw : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂
          · simp only [hw, ↓reduceIte]; exact h0
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
        rw [← ht₂_eq]
        exact sub_eq_zero.mp (O₂.symm.injective (by simpa using hzero))
      have hbomb_iff :
          ((visibleBoundarySchedule I O₁ O₂).bomb (I'.dist₂ / I'.speed₂) = I.source ↔
            ¬ (I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂)) ∧
          ((visibleBoundarySchedule I' O₁' O₂').bomb (I'.dist₂ / I'.speed₂) = I'.source ↔
            ¬ (I'.dist₁ / I'.speed₁ + I'.radius / I'.speed₁ < I'.dist₂ / I'.speed₂)) := by
        have haux : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry),
            (visibleBoundarySchedule J P₁ P₂).bomb (J.dist₂ / J.speed₂) = J.source ↔
              ¬ (J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂) := by
          intro J P₁ P₂
          unfold visibleBoundarySchedule
          dsimp only
          by_cases hmeet : J.dist₂ / J.speed₂ ≤ J.dist₁ / J.speed₁ + J.radius / J.speed₁ ∧
              J.dist₁ / J.speed₁ ≤ J.dist₂ / J.speed₂ + J.radius / J.speed₂
          · simp only [hmeet, and_self, ↓reduceIte]
            by_cases h12 : J.speed₂ ≤ J.speed₁
            · simp only [h12, ↓reduceIte]
              rw [mkSingleCarrier₁Schedule_bomb]
              simp [hmeet.1]
            · simp only [h12, ↓reduceIte]
              rw [mkSingleCarrier₂Schedule_bomb]
              simp [hmeet.1]
          · simp only [hmeet, ↓reduceIte]
            by_cases h1 : J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂
            · simp only [h1, ↓reduceIte]
              rw [mkSingleCarrier₁Schedule_bomb]
              have hnot_le : ¬ J.dist₂ / J.speed₂ ≤ J.dist₁ / J.speed₁ + J.radius / J.speed₁ :=
                not_le.mpr h1
              simp only [hnot_le, ↓reduceIte, not_true_eq_false, iff_false]
              intro heq
              have h0 : (J.speed₁ * (J.dist₂ / J.speed₂ -
                  (J.dist₁ / J.speed₁ + J.radius / J.speed₁))) • P₁ eastVec = 0 := by
                simpa using congrArg (· - J.source) heq
              have hnorm := congrArg norm h0
              rw [norm_smul, P₁.norm_map, norm_eastVec, mul_one, norm_zero, Real.norm_eq_abs,
                abs_of_pos (mul_pos J.speed₁_pos (sub_pos.mpr h1))] at hnorm
              linarith [mul_pos J.speed₁_pos (sub_pos.mpr h1)]
            · simp only [h1, ↓reduceIte]
              rw [mkSingleCarrier₂Schedule_bomb]
              simp [div_nonneg J.radius_pos.le J.speed₂_pos.le]
        exact ⟨by rw [← ht₂_eq]; exact haux I O₁ O₂, haux I' O₁' O₂'⟩
      have hcase_iff :
          (I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I'.dist₂ / I'.speed₂) ↔
          (I'.dist₁ / I'.speed₁ + I'.radius / I'.speed₁ < I'.dist₂ / I'.speed₂) := by
        have ho := hobs (I'.dist₂ / I'.speed₂) ht₂_mem (Or.inl htraj₂_at)
        rw [ht₂_eq] at hbomb_iff
        tauto
      by_cases hw₁ : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I'.dist₂ / I'.speed₂
      · simp [hw₁, hcase_iff.mp hw₁]
      · simp [hw₁, mt hcase_iff.mpr hw₁]

private lemma vb_upper_ordered (I : Instance) (O₁ O₂ : PlaneIsometry) (h12 : I.speed₁ ≤ I.speed₂) :
    (visibleBoundaryAlg.run I O₁ O₂).time ≤ (1 + Real.sqrt 2) * offlineOptTime I := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hc_ge2 : (2 : ℝ) ≤ 1 + Real.sqrt 2 := by linarith
  change (visibleBoundarySchedule I O₁ O₂).time ≤ (1 + Real.sqrt 2) * offlineOptTime I
  rw [visibleBoundarySchedule_time, offlineOptTime_of_le h12]
  dsimp only
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let w₁ := t₁ + I.radius / I.speed₁
  let w₂ := t₂ + I.radius / I.speed₂
  have hopt_pos : 0 < optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius :=
    optTimeOrdered_pos I.dist₁_nonneg I.dist₂_nonneg I.speed₁_pos I.speed₂_pos h12 I.radius_pos
  split_ifs with hmeet h1
  · -- Case A: Robots meet at `S` (`t₂ ≤ w₁ ∧ t₁ ≤ w₂`), delivery time `max t₁ t₂ + D / v₂`.
    rw [max_eq_right h12]
    rcases le_total t₂ t₁ with hfast | hslow
    · -- Fast arrives first (`t₂ ≤ t₁ ≤ w₂`): `T_opt = (d₂ + D) / v₂`, CR `≤ 2`.
      rw [max_eq_left hfast,
        optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfast]
      have hopt_nn : 0 ≤ (I.dist₂ + I.radius) / I.speed₂ :=
        div_nonneg (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos.le
      have hle2 : t₁ + I.radius / I.speed₂ ≤ 2 * ((I.dist₂ + I.radius) / I.speed₂) := by
        have h1' : t₁ ≤ (I.dist₂ + I.radius) / I.speed₂ := by
          have : w₂ = (I.dist₂ + I.radius) / I.speed₂ := by dsimp only [w₂, t₂]; ring
          linarith [hmeet.2]
        have h2' : I.radius / I.speed₂ ≤ (I.dist₂ + I.radius) / I.speed₂ :=
          div_le_div_of_nonneg_right (by linarith [I.dist₂_nonneg]) I.speed₂_pos.le
        linarith
      nlinarith
    · -- Slow arrives first (`t₁ ≤ t₂ ≤ w₁`): time `(d₂ + D) / v₂`, CR `≤ 2`.
      rw [max_eq_right hslow]
      by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
      · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
        have hopt_nn : 0 ≤ (I.dist₁ + I.radius) / I.speed₁ :=
          div_nonneg (by linarith [I.dist₁_nonneg, I.radius_pos]) I.speed₁_pos.le
        have hw₁_eq : w₁ = (I.dist₁ + I.radius) / I.speed₁ := by dsimp only [w₁, t₁]; ring
        have hD : I.radius / I.speed₂ ≤ (I.dist₁ + I.radius) / I.speed₁ := by
          rw [div_le_div_iff₀ I.speed₂_pos I.speed₁_pos]
          nlinarith [I.dist₁_nonneg, I.radius_pos, I.speed₂_pos, h12]
        have hle2 : t₂ + I.radius / I.speed₂ ≤ 2 * ((I.dist₁ + I.radius) / I.speed₁) := by
          linarith [hmeet.1]
        nlinarith
      · -- Cooperative optimal branch: shift by `t₁` and check `≤ 2`.
        rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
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
        have ht₂_shift : t₂ + I.radius / I.speed₂ = t₁ + (d₂' + I.radius) / I.speed₂ := by
          dsimp only [t₁, t₂, d₂']
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          field_simp; ring
        have hrx : I.speed₁ * d₂' ≤ I.speed₂ * I.radius := by
          have hle : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + I.radius / I.speed₁ := hmeet.1
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have h1' : d₂' / I.speed₂ ≤ I.radius / I.speed₁ := by
            have : d₂' / I.speed₂ = I.dist₂ / I.speed₂ - I.dist₁ / I.speed₁ := by
              dsimp only [d₂']; field_simp
            linarith
          have := (div_le_div_iff₀ I.speed₂_pos I.speed₁_pos).mp h1'
          linarith
        have hzero : (d₂' + I.radius) / I.speed₂ ≤
            2 * ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) := by
          have hv12_pos : 0 < I.speed₁ + I.speed₂ := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hden : 0 < I.speed₂ * (I.speed₁ + I.speed₂) := mul_pos I.speed₂_pos hv12_pos
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hv12 : I.speed₁ + I.speed₂ ≠ 0 := hv12_pos.ne'
          suffices hpoly : (d₂' + I.radius) * (I.speed₁ + I.speed₂) ≤
              2 * ((I.radius - d₂') * (I.speed₁ + I.speed₂) + 2 * d₂' * I.speed₂) by
            have hL : (d₂' + I.radius) / I.speed₂ * (I.speed₂ * (I.speed₁ + I.speed₂)) =
                (d₂' + I.radius) * (I.speed₁ + I.speed₂) := by field_simp
            have hR : 2 * ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) *
                (I.speed₂ * (I.speed₁ + I.speed₂)) =
                2 * ((I.radius - d₂') * (I.speed₁ + I.speed₂) + 2 * d₂' * I.speed₂) := by
              field_simp; ring
            exact le_of_mul_le_mul_right (by linarith) hden
          -- Equivalent to `0 ≤ D*(v₁ + v₂) + d₂'*(v₂ - 3*v₁)`.
          rcases le_total (3 * I.speed₁) I.speed₂ with h3 | h3
          · nlinarith [I.radius_pos, I.speed₁_pos, I.speed₂_pos, hd₂'_nn]
          · rcases le_total d₂' I.radius with hleD | hgeD
            · nlinarith [I.radius_pos, I.speed₁_pos, I.speed₂_pos, hd₂'_nn, h12]
            · -- `d₂' ≥ D` and `v₁ * d₂' ≤ v₂ * D`: multiply by `d₂' > 0`!
              have hd₂'_pos : 0 < d₂' := lt_of_lt_of_le I.radius_pos hgeD
              have hmul :
                  0 ≤ (I.radius * (I.speed₁ + I.speed₂) +
                    d₂' * (I.speed₂ - 3 * I.speed₁)) * d₂' := by
                have hsq : 0 ≤ I.speed₂ * (d₂' - I.radius) ^ 2 :=
                  mul_nonneg I.speed₂_pos.le (sq_nonneg _)
                nlinarith [I.radius_pos, I.speed₁_pos, hd₂'_pos, hrx, hsq]
              have hnn := nonneg_of_mul_nonneg_left hmul hd₂'_pos
              linarith
        have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
        have hopt_sh_pos :
            0 < (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) := by
          have := optTimeOrdered_pos le_rfl hd₂'_nn I.speed₁_pos I.speed₂_pos h12 I.radius_pos
          rwa [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
            (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet'] at this
        rw [ht₂_shift]
        nlinarith
  · -- Case B: Slow robot leaves alone (`w₁ < t₂`), delivery time `(d₁ + 2D)/v₁`.
    have hslow : t₁ ≤ t₂ := by linarith [div_pos I.radius_pos I.speed₁_pos]
    by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
    · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
      have hopt_nn : 0 ≤ (I.dist₁ + I.radius) / I.speed₁ :=
        div_nonneg (by linarith [I.dist₁_nonneg, I.radius_pos]) I.speed₁_pos.le
      have hle2 : w₁ + I.radius / I.speed₁ ≤ 2 * ((I.dist₁ + I.radius) / I.speed₁) := by
        dsimp only [w₁, t₁]
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hsub : 2 * ((I.dist₁ + I.radius) / I.speed₁) -
            (I.dist₁ / I.speed₁ + I.radius / I.speed₁ + I.radius / I.speed₁) =
            I.dist₁ / I.speed₁ := by field_simp; ring
        linarith [div_nonneg I.dist₁_nonneg I.speed₁_pos.le]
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
      have hrx : I.speed₂ * I.radius < I.speed₁ * d₂' := by
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hgt : I.radius / I.speed₁ < d₂' / I.speed₂ := by
          have : d₂' / I.speed₂ = I.dist₂ / I.speed₂ - I.dist₁ / I.speed₁ := by
            dsimp only [d₂']; field_simp
          have h1' : I.dist₁ / I.speed₁ + I.radius / I.speed₁ < I.dist₂ / I.speed₂ := h1
          linarith
        have := (div_lt_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hgt
        linarith
      -- Core SOS bound: `2D / v₁ ≤ (1 + √2) * ((D - d₂')/v₂ + 2 d₂'/(v₁ + v₂))`.
      have hzero : 2 * I.radius / I.speed₁ ≤
          (1 + Real.sqrt 2) *
            ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) := by
        let r := I.speed₁ / I.speed₂
        let x := d₂' / I.radius
        have hr0 : 0 < r := div_pos I.speed₁_pos I.speed₂_pos
        have hr1 : r ≤ 1 := (div_le_one I.speed₂_pos).mpr h12
        have hrx1 : 1 < r * x := by
          dsimp only [r, x]
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hD : I.radius ≠ 0 := I.radius_pos.ne'
          have hmul : I.speed₁ / I.speed₂ * (d₂' / I.radius) =
              (I.speed₁ * d₂') / (I.speed₂ * I.radius) := by ring
          rw [hmul, one_lt_div (mul_pos I.speed₂_pos I.radius_pos)]
          exact hrx
        have h1r : 0 < 1 + r := by linarith
        have hcore : 2 / r ≤ (1 + Real.sqrt 2) * (1 + x * (1 - r) / (1 + r)) := by
          have hden : 0 < r * (1 + r) := mul_pos hr0 h1r
          suffices hpoly : 2 * (1 + r) ≤ (1 + Real.sqrt 2) * r * (1 + r + x * (1 - r)) by
            have hr' : r ≠ 0 := hr0.ne'
            have h1r' : 1 + r ≠ 0 := h1r.ne'
            have hL : 2 / r * (r * (1 + r)) = 2 * (1 + r) := by field_simp
            have hR : (1 + Real.sqrt 2) * (1 + x * (1 - r) / (1 + r)) * (r * (1 + r)) =
                (1 + Real.sqrt 2) * r * (1 + r + x * (1 - r)) := by field_simp
            exact le_of_mul_le_mul_right (by linarith) hden
          have hrx_term : 1 - r ≤ r * x * (1 - r) := by nlinarith
          have hsos : (1 + Real.sqrt 2) * (r ^ 2 + 1) - 2 * (1 + r) =
              (1 + Real.sqrt 2) * (r - (Real.sqrt 2 - 1)) ^ 2 := by nlinarith [hs2]
          nlinarith [sq_nonneg (r - (Real.sqrt 2 - 1))]
        have hscale : 0 < I.radius / I.speed₂ := div_pos I.radius_pos I.speed₂_pos
        have hmul := mul_le_mul_of_nonneg_left hcore hscale.le
        have hL : (I.radius / I.speed₂) * (2 / r) = 2 * I.radius / I.speed₁ := by
          dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp
        have hR : (I.radius / I.speed₂) * (1 + x * (1 - r) / (1 + r)) =
            (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) := by
          dsimp only [r, x]
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hv21 : I.speed₂ + I.speed₁ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hD : I.radius ≠ 0 := I.radius_pos.ne'
          have h1r' : 1 + I.speed₁ / I.speed₂ ≠ 0 := by positivity
          field_simp; ring
        rw [hL, mul_left_comm, hR] at hmul
        exact hmul
      have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
      have hw_eq : w₁ + I.radius / I.speed₁ = t₁ + 2 * I.radius / I.speed₁ := by
        dsimp only [w₁, t₁]; ring
      rw [hw_eq]
      nlinarith
  · -- Case C: Fast robot leaves alone (`w₂ < t₁`), delivery time `(d₂ + 2D)/v₂ ≤ 2 T_opt`.
    have h2 : w₂ < t₁ := by
      by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
    have hfast : t₂ ≤ t₁ := by linarith [div_pos I.radius_pos I.speed₂_pos]
    rw [optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfast]
    have hopt_nn : 0 ≤ (I.dist₂ + I.radius) / I.speed₂ :=
      div_nonneg (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos.le
    have hle2 : w₂ + I.radius / I.speed₂ ≤ 2 * ((I.dist₂ + I.radius) / I.speed₂) := by
      dsimp only [w₂, t₂]
      have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
      have hsub : 2 * ((I.dist₂ + I.radius) / I.speed₂) -
          (I.dist₂ / I.speed₂ + I.radius / I.speed₂ + I.radius / I.speed₂) =
          I.dist₂ / I.speed₂ := by field_simp; ring
      linarith [div_nonneg I.dist₂_nonneg I.speed₂_pos.le]
    nlinarith

/-- **Lemma 4.3 (`lm:vb_upper`, `main.tex:493-557`)**:
Algorithm 3 (`visibleBoundaryAlg`) has competitive ratio at most `1 + √2`. -/
public theorem lemma_vb_upper :
    visibleBoundaryAlg.HasCompetitiveRatio (1 + Real.sqrt 2) := by
  intro I O₁ O₂
  by_cases h12 : I.speed₁ ≤ I.speed₂
  · exact vb_upper_ordered I O₁ O₂ h12
  · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h12
    have htime : (visibleBoundaryAlg.run I O₁ O₂).time =
        (visibleBoundaryAlg.run I.swap O₂ O₁).time :=
      (visibleBoundarySchedule_swap_time I O₁ O₂).symm
    rw [htime, ← offlineOptTime_swap I]
    exact vb_upper_ordered I.swap O₂ O₁ h21

/-- **Sharpness of Lemma 4.3**: Algorithm 3's competitive ratio approaches `1 + √2` arbitrarily
closely (witnessed by `D = 1, d₁ = 0, v₁ = 1, v₂ = 1 + √2, d₂ = (1 + √2) + ε` as `ε → 0⁺`). -/
public theorem lemma_vb_upper_tight :
    ∀ ε > 0, ∃ (I : Instance) (O₁ O₂ : PlaneIsometry),
      (1 + Real.sqrt 2 - ε) * offlineOptTime I < (visibleBoundaryAlg.run I O₁ O₂).time := by
  intro ε hε
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  let v₂ : ℝ := 1 + Real.sqrt 2
  have hv₂_pos : 0 < v₂ := by dsimp only [v₂]; linarith
  let δ : ℝ := min 1 (ε / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le : δ ≤ ε / 2 := min_le_right _ _
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let d₂ : ℝ := v₂ + δ
  let I : Instance :=
    { source := 0
      radius := 1
      radius_pos := zero_lt_one
      pos₁ := 0
      pos₂ := d₂ • eastVec
      speed₁ := 1
      speed₂ := v₂
      speed₁_pos := zero_lt_one
      speed₂_pos := hv₂_pos }
  refine ⟨I, LinearIsometryEquiv.refl ℝ Plane, LinearIsometryEquiv.refl ℝ Plane, ?_⟩
  have hd₁ : I.dist₁ = 0 := by simp [I, Instance.dist₁_eq_dist]
  have hd₂ : I.dist₂ = d₂ := by
    simp [I, Instance.dist₂_eq_dist, norm_smul, abs_of_pos (by linarith : 0 < d₂)]
  have htime : (visibleBoundaryAlg.run I (LinearIsometryEquiv.refl ℝ Plane)
      (LinearIsometryEquiv.refl ℝ Plane)).time = 2 := by
    change (visibleBoundarySchedule I _ _).time = 2
    rw [visibleBoundarySchedule_time]
    dsimp only
    rw [hd₁, hd₂]
    dsimp only [I]
    have hgt : (0 : ℝ) / 1 + 1 / 1 < d₂ / v₂ := by
      rw [zero_div, zero_add, div_one, one_lt_div hv₂_pos]
      dsimp only [d₂]; linarith
    have hnot : ¬ (d₂ / v₂ ≤ 0 / 1 + 1 / 1 ∧ 0 / 1 ≤ d₂ / v₂ + 1 / v₂) := fun h ↦ by linarith [h.1]
    simp only [hnot, hgt, ↓reduceIte]
    norm_num
  have hopt_le : offlineOptTime I ≤ (1 - d₂) / v₂ + 2 * d₂ / (1 + v₂) := by
    rw [offlineOptTime_of_le (by dsimp only [I, v₂]; linarith), hd₁, hd₂]
    simpa [I] using optTimeOrdered_le_third 0 d₂ 1 v₂ 1
  have hopt_at0 : (1 - v₂) / v₂ + 2 * v₂ / (1 + v₂) = 2 / (1 + Real.sqrt 2) := by
    dsimp only [v₂]
    have hv' : 1 + Real.sqrt 2 ≠ 0 := by linarith
    have hv1 : 1 + (1 + Real.sqrt 2) ≠ 0 := by linarith
    field_simp
    nlinarith [hs2]
  have hdiff : ((1 - d₂) / v₂ + 2 * d₂ / (1 + v₂)) - ((1 - v₂) / v₂ + 2 * v₂ / (1 + v₂)) =
      δ * (v₂ - 1) / (v₂ * (1 + v₂)) := by
    dsimp only [d₂]
    have hv' : v₂ ≠ 0 := hv₂_pos.ne'
    have hv1 : 1 + v₂ ≠ 0 := by linarith
    field_simp; ring
  have hslope_lt : (v₂ - 1) / (v₂ * (1 + v₂)) < 2 / (1 + Real.sqrt 2) ^ 2 := by
    have hden1 : 0 < v₂ * (1 + v₂) := by positivity
    have hden2 : 0 < (1 + Real.sqrt 2) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    dsimp only [v₂]; nlinarith [hs2]
  have hopt_lt : offlineOptTime I < 2 / (1 + Real.sqrt 2) + δ * (2 / (1 + Real.sqrt 2) ^ 2) := by
    have h1 : δ * (v₂ - 1) / (v₂ * (1 + v₂)) = δ * ((v₂ - 1) / (v₂ * (1 + v₂))) := by ring
    have h2 : δ * ((v₂ - 1) / (v₂ * (1 + v₂))) < δ * (2 / (1 + Real.sqrt 2) ^ 2) :=
      mul_lt_mul_of_pos_left hslope_lt hδ_pos
    linarith
  rw [htime]
  have hopt_pos := offlineOptTime_pos I
  rcases le_or_gt (1 + Real.sqrt 2 - ε) 0 with hnp | hpos
  · nlinarith
  · have hstep1 : (1 + Real.sqrt 2 - ε) * offlineOptTime I <
        (1 + Real.sqrt 2 - ε) * (2 / (1 + Real.sqrt 2) + δ * (2 / (1 + Real.sqrt 2) ^ 2)) :=
      mul_lt_mul_of_pos_left hopt_lt hpos
    have hstep2 : (1 + Real.sqrt 2 - ε) *
        (2 / (1 + Real.sqrt 2) + δ * (2 / (1 + Real.sqrt 2) ^ 2)) ≤ 2 := by
      have hden : 0 < (1 + Real.sqrt 2) ^ 2 := by positivity
      have hv' : 1 + Real.sqrt 2 ≠ 0 := by linarith
      have hident : 2 - (1 + Real.sqrt 2 - ε) *
          (2 / (1 + Real.sqrt 2) + δ * (2 / (1 + Real.sqrt 2) ^ 2)) =
          2 * (ε * (1 + Real.sqrt 2) - δ * (1 + Real.sqrt 2 - ε)) / (1 + Real.sqrt 2) ^ 2 := by
        field_simp; ring
      have hnum : 0 ≤ ε * (1 + Real.sqrt 2) - δ * (1 + Real.sqrt 2 - ε) := by
        nlinarith [hδ_le, hδ_pos, hε, hs2_gt1]
      have hdiv_nn : 0 ≤ 2 * (ε * (1 + Real.sqrt 2) - δ * (1 + Real.sqrt 2 - ε)) /
          (1 + Real.sqrt 2) ^ 2 := div_nonneg (by linarith) hden.le
      linarith
    linarith

/-- `visibleBoundaryAlg.run` equals `visibleBoundarySchedule`. -/
public lemma visibleBoundaryAlg_run (I : Instance) (O₁ O₂ : PlaneIsometry) :
    visibleBoundaryAlg.run I O₁ O₂ = visibleBoundarySchedule I O₁ O₂ := by rfl

end Papers.arxiv_2210_04080
end
