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

public import Papers.arxiv_2210_04080.SpiralTraj

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Spiral-Interception Algorithm in `NoAxis / VisibleBoundary`

This module constructs `spiralVisibleBoundaryAlg : NoAxisVisibleAlg`, a valid online algorithm
in the `NoAxis / VisibleBoundary` model (piecewise smooth with at most one logarithmic spiral
segment) built from the quantized-speed and spiral-search trajectories in
`Papers.arxiv_2210_04080.SpiralTraj`.

Its competitive-ratio analysis (`≤ 2412 / 1000 < 1 + √2`) and the resulting refutations of
Lemma 4.2 (`lm:vb_lower`) and Theorem 4.1 (`main.tex:430-437`) of `arXiv:2210.04080` are proved
in `Papers.arxiv_2210_04080.NoAxisVisibleRefute`.

## Main definitions

- `spiralVisibleBoundarySchedule`, `spiralVisibleBoundaryAlg`: valid `NoAxisVisibleAlg`.

## Main results

- `spiralSchedule_time_of_meet`, `spiralSchedule_time_le_solo₁`,
  `spiralSchedule_time_of_spiral_catch`, `spiralSchedule_time_le_twice_of_fast_leaves`,
  `spiralSchedule_swap`: delivery-time characterizations and symmetry.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### `spiralVisibleBoundarySchedule` and `spiralVisibleBoundaryAlg : NoAxisVisibleAlg` -/

/-- Delivery schedule of `spiralVisibleBoundaryAlg`. -/
public noncomputable def spiralVisibleBoundarySchedule (I : Instance) (O₁ O₂ : PlaneIsometry) :
    DeliverySchedule I :=
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let d₁ := spiralDepTime I.pos₁ I.source I.radius I.speed₁
  let d₂ := spiralDepTime I.pos₂ I.source I.radius I.speed₂
  if t₂ ≤ d₁ ∧ t₁ ≤ d₂ then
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
  else if d₁ < t₂ then
    mkRelaySchedule I O₁ O₂ (spiralSoloEnd I.pos₁ I.source I.radius I.speed₁) d₁
      (spiralDepTime_pos I.radius_pos I.speed₁_pos).le
      (spiralDepTime_le_soloEnd I.radius_pos I.speed₁_pos)
      (spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
      (spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
      (spiralSoloTraj_zero I.speed₁_pos)
      (spiralSearchTraj_zero I.speed₂_pos)
      (spiralSoloTraj_lip I.radius_pos I.speed₁_pos)
      (spiralSearchTraj_lip I.radius_pos I.speed₂_pos)
      (spiralSoloTraj_at_dep I.radius_pos I.speed₁_pos)
      (spiralSoloTraj_at_end I.radius_pos I.speed₁_pos)
  else
    (mkRelaySchedule I.swap O₂ O₁ (spiralSoloEnd I.pos₂ I.source I.radius I.speed₂) d₂
      (spiralDepTime_pos I.radius_pos I.speed₂_pos).le
      (spiralDepTime_le_soloEnd I.radius_pos I.speed₂_pos)
      (spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂)
      (spiralSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁)
      (spiralSoloTraj_zero I.speed₂_pos)
      (spiralSearchTraj_zero I.speed₁_pos)
      (spiralSoloTraj_lip I.radius_pos I.speed₂_pos)
      (spiralSearchTraj_lip I.radius_pos I.speed₁_pos)
      (spiralSoloTraj_at_dep I.radius_pos I.speed₂_pos)
      (spiralSoloTraj_at_end I.radius_pos I.speed₂_pos)).swap

private lemma spiralSchedule_pre_local₁ (I : Instance) (O₁ O₂ : PlaneIsometry)
    {t₀ : ℝ} (hno : ∀ t ∈ Set.Ico 0 t₀,
      (spiralVisibleBoundarySchedule I O₁ O₂).traj₁ t ≠
      (spiralVisibleBoundarySchedule I O₁ O₂).traj₂ t) :
    let t₁ := I.dist₁ / I.speed₁
    let d₂ := spiralDepTime I.pos₂ I.source I.radius I.speed₂
    ∀ t ∈ Set.Icc 0 t₀,
      O₁.symm ((spiralVisibleBoundarySchedule I O₁ O₂).traj₁ t - I.source) =
        if d₂ < t₁ then
          O₁.symm (spiralSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁ t - I.source)
        else
          O₁.symm (spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t - I.source) := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let d₁ := spiralDepTime I.pos₁ I.source I.radius I.speed₁
  let d₂ := spiralDepTime I.pos₂ I.source I.radius I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have hle₁ : t₁ ≤ d₁ := arr_le_spiralDepTime I.radius_pos I.speed₁_pos
  have hle₂ : t₂ ≤ d₂ := arr_le_spiralDepTime I.radius_pos I.speed₂_pos
  unfold spiralVisibleBoundarySchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte] at hno ⊢
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ (spiralDepTime I.pos₂ I.source I.radius I.speed₂ < I.dist₁ / I.speed₁) :=
        not_lt.mpr hmeet.2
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
      have htle_d₁ : t ≤ d₁ := htle.trans (max_le hle₁ hmeet.1)
      simp only [hnot, ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_traj₁, spiral_local_solo O₁ _ _ I.radius_pos I.speed₁_pos]
      by_cases he : dist I.pos₁ I.source / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁
      · have hd' : t ≤ spiralWait * I.radius / qSpeed I.speed₁ := by
          rwa [show d₁ = spiralWait * I.radius / qSpeed I.speed₁ from spiralDepTime_of_le he] at
            htle_d₁
        by_cases ha : t ≤ dist I.pos₁ I.source / I.speed₁
        · simp only [he, ha, ↓reduceIte]
          rw [waitThenRay_of_le_arr ha, symm_segTraj_to_source]
        · simp only [he, ha, hd', ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel I.speed₁_pos (le_of_not_ge ha) htle, sub_self, map_zero]
      · have hd' : t ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ := by
          rwa [show d₁ = dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ from
            spiralDepTime_of_gt (lt_of_not_ge he)] at htle_d₁
        by_cases ha : t ≤ dist I.pos₁ I.source / I.speed₁
        · simp only [he, ha, ↓reduceIte]
          rw [waitThenRay_of_le_arr ha, symm_segTraj_to_source]
        · simp only [he, ha, hd', ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel I.speed₁_pos (le_of_not_ge ha) htle, sub_self, map_zero]
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ (spiralDepTime I.pos₂ I.source I.radius I.speed₂ < I.dist₁ / I.speed₁) :=
        not_lt.mpr hmeet.2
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
      have htle_d₁ : t ≤ d₁ := (ht.2.trans ht₀_le).trans (max_le hle₁ hmeet.1)
      simp only [hnot, ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_traj₁, spiral_local_solo O₁ _ _ I.radius_pos I.speed₁_pos,
        symm_segTraj_to_source]
      have hseg0 : ∀ s, t₁ < s → segTraj (O₁.symm (I.pos₁ - I.source)) 0 0 t₁ s = 0 := by
        intro s hs
        rcases eq_or_lt_of_le ht₁_nn with h0 | hpos
        · have hp : I.pos₁ = I.source :=
            dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
          rw [hp, sub_self, map_zero, segTraj_self]
        · exact segTraj_of_ge hpos hs.le
      by_cases he : dist I.pos₁ I.source / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁
      · have hd' : t ≤ spiralWait * I.radius / qSpeed I.speed₁ := by
          rwa [show d₁ = spiralWait * I.radius / qSpeed I.speed₁ from spiralDepTime_of_le he] at
            htle_d₁
        by_cases ha : t ≤ dist I.pos₁ I.source / I.speed₁
        · simp only [he, ha, ↓reduceIte]; rfl
        · simp only [he, ha, hd', ↓reduceIte]
          exact hseg0 t (lt_of_not_ge ha)
      · have hd' : t ≤ dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ := by
          rwa [show d₁ = dist I.pos₁ I.source / I.speed₁ + I.radius / I.speed₁ from
            spiralDepTime_of_gt (lt_of_not_ge he)] at htle_d₁
        by_cases ha : t ≤ dist I.pos₁ I.source / I.speed₁
        · simp only [he, ha, ↓reduceIte]; rfl
        · simp only [he, ha, hd', ↓reduceIte]
          exact hseg0 t (lt_of_not_ge ha)
  · simp only [hmeet, ↓reduceIte] at hno ⊢
    by_cases h1 : spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂
    · simp only [h1, ↓reduceIte] at hno ⊢
      have hnot : ¬ (spiralDepTime I.pos₂ I.source I.radius I.speed₂ < I.dist₁ / I.speed₁) := by
        linarith
      intro t ht
      simp only [hnot, ↓reduceIte]
      have hpre := mkRelaySchedule_eq_before_hit hno t ht
      rw [hpre.1]
    · simp only [h1, ↓reduceIte] at hno ⊢
      have h2 : spiralDepTime I.pos₂ I.source I.radius I.speed₂ < I.dist₁ / I.speed₁ := by
        by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      intro t ht
      simp only [h2, ↓reduceIte]
      rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hno
      have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hno s hs h.symm) t ht
      rw [DeliverySchedule.swap_traj₁, hpre.2.1]

private lemma spiralSchedule_pre_local₂ (I : Instance) (O₁ O₂ : PlaneIsometry)
    {t₀ : ℝ} (hno : ∀ t ∈ Set.Ico 0 t₀,
      (spiralVisibleBoundarySchedule I O₁ O₂).traj₂ t ≠
      (spiralVisibleBoundarySchedule I O₁ O₂).traj₁ t) :
    let t₂ := I.dist₂ / I.speed₂
    let d₁ := spiralDepTime I.pos₁ I.source I.radius I.speed₁
    ∀ t ∈ Set.Icc 0 t₀,
      O₂.symm ((spiralVisibleBoundarySchedule I O₁ O₂).traj₂ t - I.source) =
        if d₁ < t₂ then
          O₂.symm (spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t - I.source)
        else
          O₂.symm (spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂ t - I.source) := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let d₁ := spiralDepTime I.pos₁ I.source I.radius I.speed₁
  let d₂ := spiralDepTime I.pos₂ I.source I.radius I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have hle₁ : t₁ ≤ d₁ := arr_le_spiralDepTime I.radius_pos I.speed₁_pos
  have hle₂ : t₂ ≤ d₂ := arr_le_spiralDepTime I.radius_pos I.speed₂_pos
  unfold spiralVisibleBoundarySchedule at hno ⊢
  dsimp only at hno ⊢
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂
  · simp only [hmeet, and_self, ↓reduceIte] at hno ⊢
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ (spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂) :=
        not_lt.mpr hmeet.1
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
      have htle_d₂ : t ≤ d₂ := (ht.2.trans ht₀_le).trans (max_le hmeet.2 hle₂)
      simp only [hnot, ↓reduceIte]
      rw [mkSingleCarrier₁Schedule_traj₂, spiral_local_solo O₂ _ _ I.radius_pos I.speed₂_pos,
        symm_segTraj_to_source]
      have hseg0 : ∀ s, t₂ < s → segTraj (O₂.symm (I.pos₂ - I.source)) 0 0 t₂ s = 0 := by
        intro s hs
        rcases eq_or_lt_of_le ht₂_nn with h0 | hpos
        · have hp : I.pos₂ = I.source :=
            dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
          rw [hp, sub_self, map_zero, segTraj_self]
        · exact segTraj_of_ge hpos hs.le
      by_cases he : dist I.pos₂ I.source / I.speed₂ ≤ spiralWait * I.radius / qSpeed I.speed₂
      · have hd' : t ≤ spiralWait * I.radius / qSpeed I.speed₂ := by
          rwa [show d₂ = spiralWait * I.radius / qSpeed I.speed₂ from spiralDepTime_of_le he] at
            htle_d₂
        by_cases ha : t ≤ dist I.pos₂ I.source / I.speed₂
        · simp only [he, ha, ↓reduceIte]; rfl
        · simp only [he, ha, hd', ↓reduceIte]
          exact hseg0 t (lt_of_not_ge ha)
      · have hd' : t ≤ dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ := by
          rwa [show d₂ = dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ from
            spiralDepTime_of_gt (lt_of_not_ge he)] at htle_d₂
        by_cases ha : t ≤ dist I.pos₂ I.source / I.speed₂
        · simp only [he, ha, ↓reduceIte]; rfl
        · simp only [he, ha, hd', ↓reduceIte]
          exact hseg0 t (lt_of_not_ge ha)
    · simp only [h12, ↓reduceIte] at hno ⊢
      have hnot : ¬ (spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂) :=
        not_lt.mpr hmeet.1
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
      have htle_d₂ : t ≤ d₂ := htle.trans (max_le hmeet.2 hle₂)
      simp only [hnot, ↓reduceIte]
      rw [mkSingleCarrier₂Schedule_traj₂, spiral_local_solo O₂ _ _ I.radius_pos I.speed₂_pos]
      by_cases he : dist I.pos₂ I.source / I.speed₂ ≤ spiralWait * I.radius / qSpeed I.speed₂
      · have hd' : t ≤ spiralWait * I.radius / qSpeed I.speed₂ := by
          rwa [show d₂ = spiralWait * I.radius / qSpeed I.speed₂ from spiralDepTime_of_le he] at
            htle_d₂
        by_cases ha : t ≤ dist I.pos₂ I.source / I.speed₂
        · simp only [he, ha, ↓reduceIte]
          rw [waitThenRay_of_le_arr ha, symm_segTraj_to_source]
        · simp only [he, ha, hd', ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel I.speed₂_pos (le_of_not_ge ha) htle, sub_self, map_zero]
      · have hd' : t ≤ dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ := by
          rwa [show d₂ = dist I.pos₂ I.source / I.speed₂ + I.radius / I.speed₂ from
            spiralDepTime_of_gt (lt_of_not_ge he)] at htle_d₂
        by_cases ha : t ≤ dist I.pos₂ I.source / I.speed₂
        · simp only [he, ha, ↓reduceIte]
          rw [waitThenRay_of_le_arr ha, symm_segTraj_to_source]
        · simp only [he, ha, hd', ↓reduceIte]
          rw [waitThenRay_of_arr_le_rel I.speed₂_pos (le_of_not_ge ha) htle, sub_self, map_zero]
  · simp only [hmeet, ↓reduceIte] at hno ⊢
    by_cases h1 : spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂
    · simp only [h1, ↓reduceIte] at hno ⊢
      intro t ht
      have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hno s hs h.symm) t ht
      rw [hpre.2.1]
    · simp only [h1, ↓reduceIte] at hno ⊢
      intro t ht
      rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hno
      have hpre := mkRelaySchedule_eq_before_hit hno t ht
      rw [DeliverySchedule.swap_traj₂, hpre.1]

/-- `spiralVisibleBoundaryAlg` packaged as a genuine `NoAxisVisibleAlg`. -/
public noncomputable def spiralVisibleBoundaryAlg : NoAxisVisibleAlg where
  run := spiralVisibleBoundarySchedule
  frame_equivariant := fun I O₁ O₂ Q S' ↦ by
    unfold spiralVisibleBoundarySchedule
    have hd₁ : dist (S' + Q (I.pos₁ - I.source)) S' = dist I.pos₁ I.source := by
      simp [dist_eq_norm, -map_sub]
    have hd₂ : dist (S' + Q (I.pos₂ - I.source)) S' = dist I.pos₂ I.source := by
      simp [dist_eq_norm, -map_sub]
    have hdep₁ : spiralDepTime (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ =
        spiralDepTime I.pos₁ I.source I.radius I.speed₁ := by
      by_cases h : dist I.pos₁ I.source / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁
      · rw [spiralDepTime_of_le (by rwa [hd₁]), spiralDepTime_of_le h]
      · rw [spiralDepTime_of_gt (by rw [hd₁]; exact lt_of_not_ge h),
          spiralDepTime_of_gt (lt_of_not_ge h), hd₁]
    have hdep₂ : spiralDepTime (S' + Q (I.pos₂ - I.source)) S' I.radius I.speed₂ =
        spiralDepTime I.pos₂ I.source I.radius I.speed₂ := by
      by_cases h : dist I.pos₂ I.source / I.speed₂ ≤ spiralWait * I.radius / qSpeed I.speed₂
      · rw [spiralDepTime_of_le (by rwa [hd₂]), spiralDepTime_of_le h]
      · rw [spiralDepTime_of_gt (by rw [hd₂]; exact lt_of_not_ge h),
          spiralDepTime_of_gt (lt_of_not_ge h), hd₂]
    have hend₁ : spiralSoloEnd (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ =
        spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ := by
      by_cases h : dist I.pos₁ I.source / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁
      · rw [spiralSoloEnd_of_le (by rwa [hd₁]), spiralSoloEnd_of_le h]
      · rw [spiralSoloEnd_of_gt (by rw [hd₁]; exact lt_of_not_ge h),
          spiralSoloEnd_of_gt (lt_of_not_ge h), hd₁]
    have hend₂ : spiralSoloEnd (S' + Q (I.pos₂ - I.source)) S' I.radius I.speed₂ =
        spiralSoloEnd I.pos₂ I.source I.radius I.speed₂ := by
      by_cases h : dist I.pos₂ I.source / I.speed₂ ≤ spiralWait * I.radius / qSpeed I.speed₂
      · rw [spiralSoloEnd_of_le (by rwa [hd₂]), spiralSoloEnd_of_le h]
      · rw [spiralSoloEnd_of_gt (by rw [hd₂]; exact lt_of_not_ge h),
          spiralSoloEnd_of_gt (lt_of_not_ge h), hd₂]
    simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist, Instance.transform_source,
      Instance.transform_radius, Instance.transform_pos₁, Instance.transform_pos₂,
      Instance.transform_speed₁, Instance.transform_speed₂]
    by_cases hmeet : dist I.pos₂ I.source / I.speed₂ ≤
        spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
        dist I.pos₁ I.source / I.speed₁ ≤
        spiralDepTime I.pos₂ I.source I.radius I.speed₂
    · have hmeet' : dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ ≤
          spiralDepTime (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ ∧
          dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ ≤
          spiralDepTime (S' + Q (I.pos₂ - I.source)) S' I.radius I.speed₂ := by
        rw [hd₁, hd₂, hdep₁, hdep₂]; exact hmeet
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
          spiralDepTime (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ ∧
          dist (S' + Q (I.pos₁ - I.source)) S' / I.speed₁ ≤
          spiralDepTime (S' + Q (I.pos₂ - I.source)) S' I.radius I.speed₂) := by
        rw [hd₁, hd₂, hdep₁, hdep₂]; exact hmeet
      simp only [hmeet, hmeet', ↓reduceIte]
      by_cases h1 : spiralDepTime I.pos₁ I.source I.radius I.speed₁ <
          dist I.pos₂ I.source / I.speed₂
      · have h1' : spiralDepTime (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ <
            dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ := by rw [hd₂, hdep₁]; exact h1
        simp only [h1, h1', ↓reduceIte]
        have htr := mkRelaySchedule_transform (I := I) (O₁ := O₁) (O₂ := O₂) (Q := Q) (S' := S')
          (T_solo := spiralSoloEnd I.pos₁ I.source I.radius I.speed₁)
          (t_pick := spiralDepTime I.pos₁ I.source I.radius I.speed₁)
          (htp_nn := (spiralDepTime_pos I.radius_pos I.speed₁_pos).le)
          (htp_le := spiralDepTime_le_soloEnd I.radius_pos I.speed₁_pos)
          (f₁ := spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
          (f₂ := spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
          (f₁' := spiralSoloTraj (S' + Q (I.pos₁ - I.source)) S' (O₁.trans Q) I.radius I.speed₁)
          (f₂' := spiralSearchTraj (S' + Q (I.pos₂ - I.source)) S' (O₂.trans Q) I.radius I.speed₂)
          (hf₁_zero := spiralSoloTraj_zero I.speed₁_pos)
          (hf₂_zero := spiralSearchTraj_zero I.speed₂_pos)
          (hf₁_lip := spiralSoloTraj_lip I.radius_pos I.speed₁_pos)
          (hf₂_lip := spiralSearchTraj_lip I.radius_pos I.speed₂_pos)
          (hf₁_pick := spiralSoloTraj_at_dep I.radius_pos I.speed₁_pos)
          (hf₁_deliv := spiralSoloTraj_at_end I.radius_pos I.speed₁_pos)
          (hf₁'_zero := spiralSoloTraj_zero I.speed₁_pos)
          (hf₂'_zero := spiralSearchTraj_zero I.speed₂_pos)
          (hf₁'_lip := by rw [← hend₁]; exact spiralSoloTraj_lip I.radius_pos I.speed₁_pos)
          (hf₂'_lip := spiralSearchTraj_lip I.radius_pos I.speed₂_pos)
          (hf₁'_pick := by rw [← hdep₁]; exact spiralSoloTraj_at_dep I.radius_pos I.speed₁_pos)
          (hf₁'_deliv := by rw [← hend₁]; exact spiralSoloTraj_at_end I.radius_pos I.speed₁_pos)
          (hf₁_eq := fun t ↦ spiralSoloTraj_transform Q O₁ I.pos₁ I.source S' I.radius I.speed₁ t)
          (hf₂_eq := fun t ↦ spiralSearchTraj_transform Q O₂ I.pos₂ I.source S' I.radius I.speed₂ t)
        simp only [hend₁, hdep₁]
        exact ⟨htr.1, fun t _ ↦ htr.2 t⟩
      · have h1' : ¬ spiralDepTime (S' + Q (I.pos₁ - I.source)) S' I.radius I.speed₁ <
            dist (S' + Q (I.pos₂ - I.source)) S' / I.speed₂ := by rw [hd₂, hdep₁]; exact h1
        simp only [h1, h1', ↓reduceIte]
        have htr := mkRelaySchedule_transform (I := I.swap) (O₁ := O₂) (O₂ := O₁) (Q := Q)
          (S' := S') (T_solo := spiralSoloEnd I.pos₂ I.source I.radius I.speed₂)
          (t_pick := spiralDepTime I.pos₂ I.source I.radius I.speed₂)
          (htp_nn := (spiralDepTime_pos I.radius_pos I.speed₂_pos).le)
          (htp_le := spiralDepTime_le_soloEnd I.radius_pos I.speed₂_pos)
          (f₁ := spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂)
          (f₂ := spiralSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁)
          (f₁' := spiralSoloTraj (S' + Q (I.pos₂ - I.source)) S' (O₂.trans Q) I.radius I.speed₂)
          (f₂' := spiralSearchTraj (S' + Q (I.pos₁ - I.source)) S' (O₁.trans Q) I.radius I.speed₁)
          (hf₁_zero := spiralSoloTraj_zero I.speed₂_pos)
          (hf₂_zero := spiralSearchTraj_zero I.speed₁_pos)
          (hf₁_lip := spiralSoloTraj_lip I.radius_pos I.speed₂_pos)
          (hf₂_lip := spiralSearchTraj_lip I.radius_pos I.speed₁_pos)
          (hf₁_pick := spiralSoloTraj_at_dep I.radius_pos I.speed₂_pos)
          (hf₁_deliv := spiralSoloTraj_at_end I.radius_pos I.speed₂_pos)
          (hf₁'_zero := spiralSoloTraj_zero I.speed₂_pos)
          (hf₂'_zero := spiralSearchTraj_zero I.speed₁_pos)
          (hf₁'_lip := by rw [← hend₂]; exact spiralSoloTraj_lip I.radius_pos I.speed₂_pos)
          (hf₂'_lip := spiralSearchTraj_lip I.radius_pos I.speed₁_pos)
          (hf₁'_pick := by rw [← hdep₂]; exact spiralSoloTraj_at_dep I.radius_pos I.speed₂_pos)
          (hf₁'_deliv := by rw [← hend₂]; exact spiralSoloTraj_at_end I.radius_pos I.speed₂_pos)
          (hf₁_eq := fun t ↦ spiralSoloTraj_transform Q O₂ I.pos₂ I.source S' I.radius I.speed₂ t)
          (hf₂_eq := fun t ↦ spiralSearchTraj_transform Q O₁ I.pos₁ I.source S' I.radius I.speed₁ t)
        simp only [hend₂, hdep₂]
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
    have hL := spiralSchedule_pre_local₁ I O₁ O₂ hnoI t ht
    have hR := spiralSchedule_pre_local₁ I' O₁' O₂' hnoI' t ht
    rw [hL, hR, spiral_local_search, spiral_local_solo O₁ _ _ I.radius_pos I.speed₁_pos,
      spiral_local_search, spiral_local_solo O₁' _ _ I'.radius_pos I'.speed₁_pos]
    dsimp only
    have hd₁' : dist I.pos₁ I.source = dist I'.pos₁ I'.source := hd₁
    rw [hq₁, hd₁', hD, hv₁]
    rcases le_or_gt t (dist I'.pos₁ I'.source / I'.speed₁) with hle | hgt
    · split_ifs <;> rfl
    · have ht₁_mem : I'.dist₁ / I'.speed₁ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg I'.dist₁_nonneg I'.speed₁_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₁_at : (spiralVisibleBoundarySchedule I O₁ O₂).traj₁ (I'.dist₁ / I'.speed₁) =
          I.source := by
        have hloc := spiralSchedule_pre_local₁ I O₁ O₂ hnoI (I'.dist₁ / I'.speed₁)
          ⟨ht₁_mem.1, ht₁_mem.2.le⟩
        rw [spiral_local_search, spiral_local_solo O₁ _ _ I.radius_pos I.speed₁_pos] at hloc
        have h0 : segTraj (O₁.symm (I.pos₁ - I.source)) 0 0 (I.dist₁ / I.speed₁)
            (I.dist₁ / I.speed₁) = 0 :=
          segTraj_right (div_nonneg I.dist₁_nonneg I.speed₁_pos.le) fun h0 ↦ by
            have hp : I.pos₁ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₁_pos.ne')
            simp [hp]
        rw [← ht₁_eq] at hloc ⊢
        have hzero : O₁.symm ((spiralVisibleBoundarySchedule I O₁ O₂).traj₁ (I.dist₁ / I.speed₁) -
            I.source) = 0 := by
          rw [hloc]; simp only [Instance.dist₁_eq_dist] at h0 ⊢
          by_cases hw : spiralDepTime I.pos₂ I.source I.radius I.speed₂ <
              dist I.pos₁ I.source / I.speed₁
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
          · by_cases he : dist I.pos₁ I.source / I.speed₁ ≤
                spiralWait * I.radius / qSpeed I.speed₁
            · simp only [hw, he, le_refl, ↓reduceIte]; exact h0
            · simp only [hw, he, le_refl, ↓reduceIte]; exact h0
        exact sub_eq_zero.mp (O₁.symm.injective (by simpa using hzero))
      have hbomb_at : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry) (ht0' : J.dist₁ / J.speed₁ < t₀)
          (hnoJ : ∀ s ∈ Set.Ico 0 t₀,
            (spiralVisibleBoundarySchedule J P₁ P₂).traj₁ s ≠
            (spiralVisibleBoundarySchedule J P₁ P₂).traj₂ s),
          (spiralVisibleBoundarySchedule J P₁ P₂).bomb (J.dist₁ / J.speed₁) = J.source ↔
            ¬ (spiralDepTime J.pos₂ J.source J.radius J.speed₂ < J.dist₁ / J.speed₁) := by
        intro J P₁ P₂ ht0' hnoJ
        unfold spiralVisibleBoundarySchedule at hnoJ ⊢
        dsimp only at hnoJ ⊢
        by_cases hmeet : J.dist₂ / J.speed₂ ≤ spiralDepTime J.pos₁ J.source J.radius J.speed₁ ∧
            J.dist₁ / J.speed₁ ≤ spiralDepTime J.pos₂ J.source J.radius J.speed₂
        · simp only [hmeet, and_self, ↓reduceIte] at hnoJ ⊢
          by_cases h12 : J.speed₂ ≤ J.speed₁
          · simp only [h12, ↓reduceIte]; rw [mkSingleCarrier₁Schedule_bomb]; simp [hmeet.2]
          · simp only [h12, ↓reduceIte]; rw [mkSingleCarrier₂Schedule_bomb]; simp [hmeet.2]
        · simp only [hmeet, ↓reduceIte] at hnoJ ⊢
          by_cases h1 : spiralDepTime J.pos₁ J.source J.radius J.speed₁ < J.dist₂ / J.speed₂
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            have hpre := mkRelaySchedule_eq_before_hit hnoJ (J.dist₁ / J.speed₁)
              ⟨div_nonneg J.dist₁_nonneg J.speed₁_pos.le, ht0'.le⟩
            rw [hpre.2.2]
            have hle₁ : J.dist₁ / J.speed₁ ≤ spiralDepTime J.pos₁ J.source J.radius J.speed₁ :=
              arr_le_spiralDepTime (p := J.pos₁) (S := J.source) J.radius_pos J.speed₁_pos
            have hle₂ : J.dist₂ / J.speed₂ ≤ spiralDepTime J.pos₂ J.source J.radius J.speed₂ :=
              arr_le_spiralDepTime (p := J.pos₂) (S := J.source) J.radius_pos J.speed₂_pos
            have hnot : ¬ spiralDepTime J.pos₂ J.source J.radius J.speed₂ < J.dist₁ / J.speed₁ := by
              linarith
            simp only [hle₁, hnot, ↓reduceIte, not_false_eq_true]
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            have h2 : spiralDepTime J.pos₂ J.source J.radius J.speed₂ < J.dist₁ / J.speed₁ := by
              by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
            rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hnoJ
            have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hnoJ s hs h.symm)
              (J.dist₁ / J.speed₁) ⟨div_nonneg J.dist₁_nonneg J.speed₁_pos.le, ht0'.le⟩
            rw [DeliverySchedule.swap_bomb, hpre.2.2]
            simp only [not_le.mpr h2, h2, ↓reduceIte, not_true_eq_false, iff_false]
            exact spiralSoloTraj_ne_source_of_gt_dep J.radius_pos J.speed₂_pos h2
      have hbI := hbomb_at I O₁ O₂ (by rw [ht₁_eq]; exact ht₁_mem.2) hnoI
      have hbI' := hbomb_at I' O₁' O₂' ht₁_mem.2 hnoI'
      have ho := hobs (I'.dist₁ / I'.speed₁) ht₁_mem (Or.inl htraj₁_at)
      rw [ht₁_eq] at hbI
      have hiff : (spiralDepTime I.pos₂ I.source I.radius I.speed₂ < I'.dist₁ / I'.speed₁) ↔
          (spiralDepTime I'.pos₂ I'.source I'.radius I'.speed₂ < I'.dist₁ / I'.speed₁) := by tauto
      rw [hD] at hiff
      rw [hd₁]
      by_cases hw : spiralDepTime I.pos₂ I.source I'.radius I.speed₂ < I'.dist₁ / I'.speed₁
      · simp only [hw, hiff.mp hw, ↓reduceIte]
      · simp only [hw, mt hiff.mpr hw, ↓reduceIte]
  local_causal₂ := fun I I' O₁ O₂ O₁' O₂' hD hv₂ hq₂ t₀ ht₀ _ _ hnoI hnoI' hobs t ht ↦ by
    have hd₂ : I.dist₂ = I'.dist₂ := by
      have h := congrArg norm hq₂; simpa [Instance.dist₂_eq_dist, dist_eq_norm, -map_sub] using h
    have ht₂_eq : I.dist₂ / I.speed₂ = I'.dist₂ / I'.speed₂ := by rw [hd₂, hv₂]
    have hL := spiralSchedule_pre_local₂ I O₁ O₂ hnoI t ht
    have hR := spiralSchedule_pre_local₂ I' O₁' O₂' hnoI' t ht
    rw [hL, hR, spiral_local_search, spiral_local_solo O₂ _ _ I.radius_pos I.speed₂_pos,
      spiral_local_search, spiral_local_solo O₂' _ _ I'.radius_pos I'.speed₂_pos]
    dsimp only
    have hd₂' : dist I.pos₂ I.source = dist I'.pos₂ I'.source := hd₂
    rw [hq₂, hd₂', hD, hv₂]
    rcases le_or_gt t (dist I'.pos₂ I'.source / I'.speed₂) with hle | hgt
    · split_ifs <;> rfl
    · have ht₂_mem : I'.dist₂ / I'.speed₂ ∈ Set.Ico 0 t₀ :=
        ⟨div_nonneg I'.dist₂_nonneg I'.speed₂_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₂_at : (spiralVisibleBoundarySchedule I O₁ O₂).traj₂ (I'.dist₂ / I'.speed₂) =
          I.source := by
        have hloc := spiralSchedule_pre_local₂ I O₁ O₂ hnoI (I'.dist₂ / I'.speed₂)
          ⟨ht₂_mem.1, ht₂_mem.2.le⟩
        rw [spiral_local_search, spiral_local_solo O₂ _ _ I.radius_pos I.speed₂_pos] at hloc
        have h0 : segTraj (O₂.symm (I.pos₂ - I.source)) 0 0 (I.dist₂ / I.speed₂)
            (I.dist₂ / I.speed₂) = 0 :=
          segTraj_right (div_nonneg I.dist₂_nonneg I.speed₂_pos.le) fun h0 ↦ by
            have hp : I.pos₂ = I.source :=
              dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne')
            simp [hp]
        rw [← ht₂_eq] at hloc ⊢
        have hzero : O₂.symm ((spiralVisibleBoundarySchedule I O₁ O₂).traj₂ (I.dist₂ / I.speed₂) -
            I.source) = 0 := by
          rw [hloc]; simp only [Instance.dist₂_eq_dist] at h0 ⊢
          by_cases hw : spiralDepTime I.pos₁ I.source I.radius I.speed₁ <
              dist I.pos₂ I.source / I.speed₂
          · simp only [hw, le_refl, ↓reduceIte]; exact h0
          · by_cases he : dist I.pos₂ I.source / I.speed₂ ≤
                spiralWait * I.radius / qSpeed I.speed₂
            · simp only [hw, he, le_refl, ↓reduceIte]; exact h0
            · simp only [hw, he, le_refl, ↓reduceIte]; exact h0
        exact sub_eq_zero.mp (O₂.symm.injective (by simpa using hzero))
      have hbomb_at : ∀ (J : Instance) (P₁ P₂ : PlaneIsometry) (ht0' : J.dist₂ / J.speed₂ < t₀)
          (hnoJ : ∀ s ∈ Set.Ico 0 t₀,
            (spiralVisibleBoundarySchedule J P₁ P₂).traj₂ s ≠
            (spiralVisibleBoundarySchedule J P₁ P₂).traj₁ s),
          (spiralVisibleBoundarySchedule J P₁ P₂).bomb (J.dist₂ / J.speed₂) = J.source ↔
            ¬ (spiralDepTime J.pos₁ J.source J.radius J.speed₁ < J.dist₂ / J.speed₂) := by
        intro J P₁ P₂ ht0' hnoJ
        unfold spiralVisibleBoundarySchedule at hnoJ ⊢
        dsimp only at hnoJ ⊢
        by_cases hmeet : J.dist₂ / J.speed₂ ≤ spiralDepTime J.pos₁ J.source J.radius J.speed₁ ∧
            J.dist₁ / J.speed₁ ≤ spiralDepTime J.pos₂ J.source J.radius J.speed₂
        · simp only [hmeet, and_self, ↓reduceIte] at hnoJ ⊢
          by_cases h12 : J.speed₂ ≤ J.speed₁
          · simp only [h12, ↓reduceIte]; rw [mkSingleCarrier₁Schedule_bomb]; simp [hmeet.1]
          · simp only [h12, ↓reduceIte]; rw [mkSingleCarrier₂Schedule_bomb]; simp [hmeet.1]
        · simp only [hmeet, ↓reduceIte] at hnoJ ⊢
          by_cases h1 : spiralDepTime J.pos₁ J.source J.radius J.speed₁ < J.dist₂ / J.speed₂
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            have hpre := mkRelaySchedule_eq_before_hit (fun s hs h ↦ hnoJ s hs h.symm)
              (J.dist₂ / J.speed₂) ⟨div_nonneg J.dist₂_nonneg J.speed₂_pos.le, ht0'.le⟩
            rw [hpre.2.2]
            simp only [not_le.mpr h1, ↓reduceIte, not_true_eq_false, iff_false]
            exact spiralSoloTraj_ne_source_of_gt_dep J.radius_pos J.speed₁_pos h1
          · simp only [h1, ↓reduceIte] at hnoJ ⊢
            rw [DeliverySchedule.swap_traj₁, DeliverySchedule.swap_traj₂] at hnoJ
            have hpre := mkRelaySchedule_eq_before_hit hnoJ (J.dist₂ / J.speed₂)
              ⟨div_nonneg J.dist₂_nonneg J.speed₂_pos.le, ht0'.le⟩
            rw [DeliverySchedule.swap_bomb, hpre.2.2]
            have hle₂ : J.dist₂ / J.speed₂ ≤ spiralDepTime J.pos₂ J.source J.radius J.speed₂ :=
              arr_le_spiralDepTime (p := J.pos₂) (S := J.source) J.radius_pos J.speed₂_pos
            simp only [hle₂, ↓reduceIte, not_false_eq_true, Instance.swap_source]
      have hbI := hbomb_at I O₁ O₂ (by rw [ht₂_eq]; exact ht₂_mem.2) hnoI
      have hbI' := hbomb_at I' O₁' O₂' ht₂_mem.2 hnoI'
      have ho := hobs (I'.dist₂ / I'.speed₂) ht₂_mem (Or.inl htraj₂_at)
      rw [ht₂_eq] at hbI
      have hiff : (spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I'.dist₂ / I'.speed₂) ↔
          (spiralDepTime I'.pos₁ I'.source I'.radius I'.speed₁ < I'.dist₂ / I'.speed₂) := by tauto
      rw [hD] at hiff
      rw [hd₂]
      by_cases hw : spiralDepTime I.pos₁ I.source I'.radius I.speed₁ < I'.dist₂ / I'.speed₂
      · simp only [hw, hiff.mp hw, ↓reduceIte]
      · simp only [hw, mt hiff.mpr hw, ↓reduceIte]

/-! ### Delivery-time characterizations and symmetry -/

/-- `spiralVisibleBoundaryAlg.run` equals `spiralVisibleBoundarySchedule`. -/
public lemma spiralVisibleBoundaryAlg_run (I : Instance) (O₁ O₂ : PlaneIsometry) :
    spiralVisibleBoundaryAlg.run I O₁ O₂ = spiralVisibleBoundarySchedule I O₁ O₂ := by rfl

/-- Delivery time in the meet-at-source branch. -/
public lemma spiralSchedule_time_of_meet (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hmeet : I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂) :
    (spiralVisibleBoundarySchedule I O₁ O₂).time =
      max (I.dist₁ / I.speed₁) (I.dist₂ / I.speed₂) + I.radius / max I.speed₁ I.speed₂ := by
  unfold spiralVisibleBoundarySchedule
  dsimp only
  simp only [hmeet, and_self, ↓reduceIte]
  by_cases h12 : I.speed₂ ≤ I.speed₁
  · simp only [h12, ↓reduceIte, max_eq_left h12, mkSingleCarrier₁Schedule_time]
  · simp only [h12, ↓reduceIte, max_eq_right (le_of_not_ge h12), mkSingleCarrier₂Schedule_time]

private lemma spiral_no_pre_collision {I : Instance} {O₁ O₂ : PlaneIsometry} {t_hit : ℝ}
    (h12 : I.speed₁ ≤ I.speed₂) (ht0 : 0 ≤ t_hit)
    (hdep_lt : spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂)
    (hbefore : t_hit < spiralDepTime I.pos₁ I.source I.radius I.speed₁)
    (hcol : spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit =
      spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_hit) : False := by
  have ht_lt_t₂ : t_hit < I.dist₂ / I.speed₂ := lt_trans hbefore hdep_lt
  have hd₂ : dist (spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_hit) I.source =
      I.dist₂ - I.speed₂ * t_hit :=
    dist_spiralSearchTraj_of_le I.speed₂_pos ht0 ht_lt_t₂.le
  have hd₁ := dist_spiralSoloTraj_of_le_dep (O := O₁) (D := I.radius) I.speed₁_pos ht0 hbefore.le
  rw [hcol, hd₂] at hd₁
  by_cases ha : t_hit ≤ dist I.pos₁ I.source / I.speed₁
  · simp only [ha, ↓reduceIte] at hd₁
    have ht₁_le_dep : I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ :=
      arr_le_spiralDepTime I.radius_pos I.speed₁_pos
    have ht₁_lt_t₂ : I.dist₁ / I.speed₁ < I.dist₂ / I.speed₂ := lt_of_le_of_lt ht₁_le_dep hdep_lt
    have hvd : I.speed₂ * I.dist₁ < I.speed₁ * I.dist₂ := by
      have := (div_lt_div_iff₀ I.speed₁_pos I.speed₂_pos).mp ht₁_lt_t₂; linarith
    have hprod : I.speed₁ * t_hit ≤ dist I.pos₁ I.source := by
      linarith [(le_div_iff₀ I.speed₁_pos).mp ha]
    simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist] at hvd hd₁ ⊢
    nlinarith [I.speed₁_pos, I.speed₂_pos, h12]
  · simp only [ha, ↓reduceIte] at hd₁
    have hpos : 0 < I.dist₂ - I.speed₂ * t_hit := by
      have := (lt_div_iff₀ I.speed₂_pos).mp ht_lt_t₂; linarith
    linarith

private lemma spiral_solo_hit_time_le {I : Instance} {O₁ : PlaneIsometry} {t_hit : ℝ}
    (htT : t_hit ≤ spiralSoloEnd I.pos₁ I.source I.radius I.speed₁)
    (hpick : spiralDepTime I.pos₁ I.source I.radius I.speed₁ ≤ t_hit) :
    t_hit + max 0 (I.radius - dist (spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit)
      I.source) / max I.speed₁ I.speed₂ ≤ spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ := by
  have hv_le : I.speed₁ ≤ max I.speed₁ I.speed₂ := le_max_left _ _
  have hdiv_le : max 0 (I.radius - dist (spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit)
      I.source) / max I.speed₁ I.speed₂ ≤
      max 0 (I.radius - dist (spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_hit)
      I.source) / I.speed₁ :=
    div_le_div_of_nonneg_left (le_max_left _ _) I.speed₁_pos hv_le
  suffices h1 : t_hit + max 0 (I.radius - dist (spiralSoloTraj I.pos₁ I.source O₁ I.radius
      I.speed₁ t_hit) I.source) / I.speed₁ ≤ spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ by
    linarith
  rw [dist_spiralSoloTraj_of_ge_dep I.radius_pos I.speed₁_pos hpick]
  by_cases he : dist I.pos₁ I.source / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁
  · rw [spiralDepTime_of_le he] at hpick
    rw [spiralSoloEnd_of_le he] at htT ⊢
    simp only [he, ↓reduceIte]
    let u := qSpeed I.speed₁
    have hu : 0 < u := qSpeed_pos I.speed₁
    have huv : u ≤ I.speed₁ := qSpeed_le I.speed₁_pos
    have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
    have hu' : u ≠ 0 := hu.ne'
    by_cases hm : t_hit ≤ spiralWait * I.radius / qSpeed I.speed₁ +
        spiralRadius * I.radius / qSpeed I.speed₁
    · simp only [hm, ↓reduceIte]
      have hrem : 0 ≤ I.radius - u * (t_hit - spiralWait * I.radius / u) := by
        have h1 : u * (t_hit - spiralWait * I.radius / u) ≤ spiralRadius * I.radius := by
          have h2 := mul_le_mul_of_nonneg_left (show t_hit - spiralWait * I.radius / u ≤
            spiralRadius * I.radius / u by dsimp only [u]; linarith) hu.le
          have h3 : u * (spiralRadius * I.radius / u) = spiralRadius * I.radius := by field_simp
          linarith
        nlinarith [I.radius_pos,
          (by rw [spiralRadius_val]; norm_num : spiralRadius < (1 : ℝ))]
      rw [max_eq_right hrem]
      have hdiff : ((spiralWait + spiralRadius) * I.radius / u + (1 - spiralRadius) * I.radius /
          I.speed₁) - (t_hit + (I.radius - u * (t_hit - spiralWait * I.radius / u)) / I.speed₁) =
          (spiralWait * I.radius / u + spiralRadius * I.radius / u - t_hit) *
          (I.speed₁ - u) / I.speed₁ := by field_simp; ring
      have hnn : 0 ≤ (spiralWait * I.radius / u + spiralRadius * I.radius / u - t_hit) *
          (I.speed₁ - u) / I.speed₁ :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr huv)) I.speed₁_pos.le
      linarith
    · simp only [hm, ↓reduceIte]
      rcases le_total (I.radius - (spiralRadius * I.radius + I.speed₁ *
          (t_hit - (spiralWait * I.radius / u + spiralRadius * I.radius / u)))) 0 with hnp | hnn
      · rw [max_eq_left hnp, zero_div, add_zero]; exact htT
      · rw [max_eq_right hnn]
        have heq : t_hit + (I.radius - (spiralRadius * I.radius + I.speed₁ *
            (t_hit - (spiralWait * I.radius / u + spiralRadius * I.radius / u)))) / I.speed₁ =
            (spiralWait + spiralRadius) * I.radius / u +
              (1 - spiralRadius) * I.radius / I.speed₁ := by field_simp; ring
        linarith
  · rw [spiralDepTime_of_gt (lt_of_not_ge he)] at hpick
    rw [spiralSoloEnd_of_gt (lt_of_not_ge he)] at htT ⊢
    simp only [he, ↓reduceIte]
    rcases le_total (I.radius - I.speed₁ * (t_hit - (dist I.pos₁ I.source / I.speed₁ +
        I.radius / I.speed₁))) 0 with hnp | hnn2
    · rw [max_eq_left hnp, zero_div, add_zero]; exact htT
    · rw [max_eq_right hnn2]
      have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
      have heq : t_hit + (I.radius - I.speed₁ * (t_hit - (dist I.pos₁ I.source / I.speed₁ +
          I.radius / I.speed₁))) / I.speed₁ =
          dist I.pos₁ I.source / I.speed₁ + 2 * I.radius / I.speed₁ := by field_simp; ring
      linarith

/-- When robot 1 (`v₁ ≤ v₂`) leaves alone (`d₁ < t₂`), the delivery time never exceeds
`spiralSoloEnd`. -/
public lemma spiralSchedule_time_le_solo₁ (I : Instance) (O₁ O₂ : PlaneIsometry)
    (h12 : I.speed₁ ≤ I.speed₂)
    (h1 : spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂) :
    (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
      spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ := by
  have hnot : ¬ (I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂) :=
    fun h ↦ not_le.mpr h1 h.1
  unfold spiralVisibleBoundarySchedule
  dsimp only
  simp only [hnot, h1, ↓reduceIte]
  have hcases := mkRelaySchedule_time_cases (I := I) (O₁ := O₁) (O₂ := O₂)
    (T_solo := spiralSoloEnd I.pos₁ I.source I.radius I.speed₁)
    (t_pick := spiralDepTime I.pos₁ I.source I.radius I.speed₁)
    (htp_nn := (spiralDepTime_pos I.radius_pos I.speed₁_pos).le)
    (htp_le := spiralDepTime_le_soloEnd I.radius_pos I.speed₁_pos)
    (f₁ := spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
    (f₂ := spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
    (hf₁_zero := spiralSoloTraj_zero I.speed₁_pos)
    (hf₂_zero := spiralSearchTraj_zero I.speed₂_pos)
    (hf₁_lip := spiralSoloTraj_lip I.radius_pos I.speed₁_pos)
    (hf₂_lip := spiralSearchTraj_lip I.radius_pos I.speed₂_pos)
    (hf₁_pick := spiralSoloTraj_at_dep I.radius_pos I.speed₁_pos)
    (hf₁_deliv := spiralSoloTraj_at_end I.radius_pos I.speed₁_pos)
  rcases hcases with ⟨_, heq⟩ | ⟨t_hit, hmem, hcol, _, _, _, _, hbr⟩
  · exact heq.le
  · rcases hbr with ⟨hge, heq⟩ | ⟨hlt, _⟩
    · rw [heq]; exact spiral_solo_hit_time_le hmem.2 hge
    · exact absurd hcol (fun hc ↦ spiral_no_pre_collision h12 hmem.1 h1 hlt hc)

/-- Guaranteed spiral interception bound: whenever robot 1 departs in the early regime,
`t₂ ∈ (t_base, α * t_base]`, `u₁ < v₂`, and the full `2π` spiral finishes by `t_cap`, robot 2
catches robot 1 before `t_cap` and finishes delivery by
`t_cap + (D - u₁ * (t_cap - t_base)) / v₂`. -/
public lemma spiralSchedule_time_of_spiral_catch (I : Instance) (O₁ O₂ : PlaneIsometry)
    (h12 : I.speed₁ ≤ I.speed₂)
    (hearly : I.dist₁ / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁)
    (h1 : spiralWait * I.radius / qSpeed I.speed₁ < I.dist₂ / I.speed₂)
    (ht₂_hi : I.dist₂ / I.speed₂ ≤ spiralAlpha * (spiralWait * I.radius / qSpeed I.speed₁))
    (hu₁_lt_v₂ : qSpeed I.speed₁ < I.speed₂)
    (hend_le_cap :
      let u₁ := qSpeed I.speed₁
      let t_base := spiralWait * I.radius / u₁
      let t_cone := (I.speed₂ * (I.dist₂ / I.speed₂) - u₁ * t_base) / (I.speed₂ - u₁)
      let t_cap := t_base + spiralRadius * I.radius / u₁
      spiralEndTime u₁ I.speed₂ t_base t_cone ≤ t_cap) :
    let u₁ := qSpeed I.speed₁
    let t_base := spiralWait * I.radius / u₁
    let t_cap := t_base + spiralRadius * I.radius / u₁
    (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
      t_cap + (I.radius - u₁ * (t_cap - t_base)) / I.speed₂ := by
  let u₁ := qSpeed I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let t_base := spiralWait * I.radius / u₁
  let t_cone := (I.speed₂ * t₂ - u₁ * t_base) / (I.speed₂ - u₁)
  let t_cap := t_base + spiralRadius * I.radius / u₁
  have hu₁ : 0 < u₁ := qSpeed_pos I.speed₁
  have hd₁_eq : spiralDepTime I.pos₁ I.source I.radius I.speed₁ = t_base :=
    spiralDepTime_of_le hearly
  have h1' : spiralDepTime I.pos₁ I.source I.radius I.speed₁ < t₂ := hd₁_eq.symm ▸ h1
  have hnot : ¬ (t₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂) :=
    fun h ↦ not_le.mpr h1' h.1
  unfold spiralVisibleBoundarySchedule
  dsimp only
  simp only [show ¬ (I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂) from hnot,
    show spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂ from h1', ↓reduceIte]
  have hcases := mkRelaySchedule_time_cases (I := I) (O₁ := O₁) (O₂ := O₂)
    (T_solo := spiralSoloEnd I.pos₁ I.source I.radius I.speed₁)
    (t_pick := spiralDepTime I.pos₁ I.source I.radius I.speed₁)
    (htp_nn := (spiralDepTime_pos I.radius_pos I.speed₁_pos).le)
    (htp_le := spiralDepTime_le_soloEnd I.radius_pos I.speed₁_pos)
    (f₁ := spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁)
    (f₂ := spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂)
    (hf₁_zero := spiralSoloTraj_zero I.speed₁_pos)
    (hf₂_zero := spiralSearchTraj_zero I.speed₂_pos)
    (hf₁_lip := spiralSoloTraj_lip I.radius_pos I.speed₁_pos)
    (hf₂_lip := spiralSearchTraj_lip I.radius_pos I.speed₂_pos)
    (hf₁_pick := spiralSoloTraj_at_dep I.radius_pos I.speed₁_pos)
    (hf₁_deliv := spiralSoloTraj_at_end I.radius_pos I.speed₁_pos)
  have hu₀_eq : inferSpeed I.radius t₂ = u₁ :=
    inferSpeed_eq_qSpeed I.radius_pos h1 ht₂_hi
  have ht₂_lt_cone : t₂ < t_cone := by
    dsimp only [t_cone]; rw [lt_div_iff₀ (sub_pos.mpr hu₁_lt_v₂)]; nlinarith
  have htb_lt_cone : t_base < t_cone := lt_trans h1 ht₂_lt_cone
  obtain ⟨t_s, hts_mem, hts_eq⟩ :=
    exists_spiral_collision (φ₀ := 0) hu₁ hu₁_lt_v₂ htb_lt_cone O₁ O₂
  have hts_le_cap : t_s ≤ t_cap := hts_mem.2.trans hend_le_cap
  have hsolo_eq : spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ =
      (spiralWait + spiralRadius) * I.radius / u₁ + (1 - spiralRadius) * I.radius / I.speed₁ :=
    spiralSoloEnd_of_le hearly
  have hts_in_solo : t_s ∈ Set.Icc 0 (spiralSoloEnd I.pos₁ I.source I.radius I.speed₁) := by
    refine ⟨(spiralDepTime_pos I.radius_pos I.speed₁_pos).le.trans
      (by rw [hd₁_eq]; exact htb_lt_cone.le.trans hts_mem.1), ?_⟩
    rw [hsolo_eq]
    have hcap_eq : t_cap = (spiralWait + spiralRadius) * I.radius / u₁ := by
      dsimp only [t_cap, t_base]; ring
    linarith [div_pos (mul_pos (by rw [spiralRadius_val]; norm_num : (0 : ℝ) < 1 - spiralRadius)
      I.radius_pos) I.speed₁_pos]
  have hcol_ts : spiralSoloTraj I.pos₁ I.source O₁ I.radius I.speed₁ t_s =
      spiralSearchTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_s := by
    have h1s := spiralSoloTraj_on_cone (O := O₁) hearly
      (lt_of_lt_of_le htb_lt_cone hts_mem.1) hts_le_cap
    have ht₂_pos : 0 < dist I.pos₂ I.source / I.speed₂ :=
      lt_trans (div_pos (mul_pos (by rw [spiralWait_val]; norm_num) I.radius_pos) hu₁) h1
    have h2s := spiralSearchTraj_on_spiral (O := O₂) I.radius_pos ht₂_pos hu₀_eq hu₁_lt_v₂
      hts_mem.1 hend_le_cap hts_mem.2
    rw [h1s, h2s]; congr 1
    dsimp only [t_cone, t_base, t₂, u₁] at hts_eq
    rw [Instance.dist₂_eq_dist] at hts_eq
    exact hts_eq.symm
  rcases hcases with ⟨hno, _⟩ | ⟨t_hit, hmem, hcol, hmin, _, _, _, hbr⟩
  · exact absurd hcol_ts (hno t_s hts_in_solo)
  · rcases hbr with ⟨hge, heq⟩ | ⟨hlt, _⟩
    · have hth_le_cap : t_hit ≤ t_cap := (hmin t_s hts_in_solo hcol_ts).trans hts_le_cap
      rw [heq, max_eq_right h12, dist_spiralSoloTraj_of_ge_dep I.radius_pos I.speed₁_pos hge]
      simp only [show dist I.pos₁ I.source / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁
        from hearly, show t_hit ≤ spiralWait * I.radius / qSpeed I.speed₁ +
        spiralRadius * I.radius / qSpeed I.speed₁ from hth_le_cap, ↓reduceIte]
      have hrem_nn : 0 ≤ I.radius - u₁ * (t_hit - t_base) := by
        have h1'' : u₁ * (t_hit - t_base) ≤ spiralRadius * I.radius := by
          have h2 := mul_le_mul_of_nonneg_left (show t_hit - t_base ≤
              spiralRadius * I.radius / u₁ by dsimp only [t_cap] at hth_le_cap; linarith) hu₁.le
          have h3 : u₁ * (spiralRadius * I.radius / u₁) = spiralRadius * I.radius := by
            have hu₁' : u₁ ≠ 0 := hu₁.ne'; field_simp
          linarith
        nlinarith [I.radius_pos,
          (by rw [spiralRadius_val]; norm_num : spiralRadius < (1 : ℝ))]
      rw [max_eq_right hrem_nn]
      have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
      have hdiff : (t_cap + (I.radius - u₁ * (t_cap - t_base)) / I.speed₂) -
          (t_hit + (I.radius - u₁ * (t_hit - t_base)) / I.speed₂) =
          (t_cap - t_hit) * (I.speed₂ - u₁) / I.speed₂ := by field_simp; ring
      have hnn : 0 ≤ (t_cap - t_hit) * (I.speed₂ - u₁) / I.speed₂ :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hth_le_cap) (sub_nonneg.mpr hu₁_lt_v₂.le))
          I.speed₂_pos.le
      linarith
    · exact absurd hcol (fun hc ↦ spiral_no_pre_collision h12 hmem.1 h1' hlt hc)

/-- When the faster robot (`v₂ ≥ v₁`) leaves alone (`d₂ < t₁`), the delivery time is at most
`2 * ((d₂ + D) / v₂)`. -/
public lemma spiralSchedule_time_le_twice_of_fast_leaves (I : Instance) (O₁ O₂ : PlaneIsometry)
    (h12 : I.speed₁ ≤ I.speed₂)
    (hnot : ¬ (I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂))
    (h1 : ¬ spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂) :
    (spiralVisibleBoundarySchedule I O₁ O₂).time ≤ 2 * ((I.dist₂ + I.radius) / I.speed₂) := by
  unfold spiralVisibleBoundarySchedule
  dsimp only
  simp only [hnot, h1, ↓reduceIte, DeliverySchedule.swap_time]
  have hcases := mkRelaySchedule_time_cases (I := I.swap) (O₁ := O₂) (O₂ := O₁)
    (T_solo := spiralSoloEnd I.pos₂ I.source I.radius I.speed₂)
    (t_pick := spiralDepTime I.pos₂ I.source I.radius I.speed₂)
    (htp_nn := (spiralDepTime_pos I.radius_pos I.speed₂_pos).le)
    (htp_le := spiralDepTime_le_soloEnd I.radius_pos I.speed₂_pos)
    (f₁ := spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂)
    (f₂ := spiralSearchTraj I.pos₁ I.source O₁ I.radius I.speed₁)
    (hf₁_zero := spiralSoloTraj_zero I.speed₂_pos)
    (hf₂_zero := spiralSearchTraj_zero I.speed₁_pos)
    (hf₁_lip := spiralSoloTraj_lip I.radius_pos I.speed₂_pos)
    (hf₂_lip := spiralSearchTraj_lip I.radius_pos I.speed₁_pos)
    (hf₁_pick := spiralSoloTraj_at_dep I.radius_pos I.speed₂_pos)
    (hf₁_deliv := spiralSoloTraj_at_end I.radius_pos I.speed₂_pos)
  have hsolo_le2 : spiralSoloEnd I.pos₂ I.source I.radius I.speed₂ ≤
      2 * ((I.dist₂ + I.radius) / I.speed₂) := by
    by_cases he : dist I.pos₂ I.source / I.speed₂ ≤ spiralWait * I.radius / qSpeed I.speed₂
    · rw [spiralSoloEnd_of_le he]
      have hlt := lt_mul_qSpeed I.speed₂_pos
      have hu := qSpeed_pos I.speed₂
      have h1' : (spiralWait + spiralRadius) * I.radius / qSpeed I.speed₂ +
          (1 - spiralRadius) * I.radius / I.speed₂ ≤ 2 * (I.radius / I.speed₂) := by
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hu' : qSpeed I.speed₂ ≠ 0 := hu.ne'
        have hden : 0 < qSpeed I.speed₂ * I.speed₂ := mul_pos hu I.speed₂_pos
        have hL : ((spiralWait + spiralRadius) * I.radius / qSpeed I.speed₂ +
            (1 - spiralRadius) * I.radius / I.speed₂) * (qSpeed I.speed₂ * I.speed₂) =
            I.radius * ((spiralWait + spiralRadius) * I.speed₂ +
              (1 - spiralRadius) * qSpeed I.speed₂) := by field_simp
        have hR : 2 * (I.radius / I.speed₂) * (qSpeed I.speed₂ * I.speed₂) =
            I.radius * (2 * qSpeed I.speed₂) := by field_simp
        have hpoly : (spiralWait + spiralRadius) * I.speed₂ +
            (1 - spiralRadius) * qSpeed I.speed₂ ≤ 2 * qSpeed I.speed₂ := by
          rw [spiralAlpha_val] at hlt
          rw [spiralWait_val, spiralRadius_val]
          nlinarith
        exact le_of_mul_le_mul_right (by nlinarith [I.radius_pos]) hden
      have h2' : 2 * (I.radius / I.speed₂) ≤ 2 * ((I.dist₂ + I.radius) / I.speed₂) := by
        have := div_le_div_of_nonneg_right
          (show I.radius ≤ I.dist₂ + I.radius by linarith [I.dist₂_nonneg]) I.speed₂_pos.le
        linarith
      linarith
    · rw [spiralSoloEnd_of_gt (lt_of_not_ge he)]
      have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
      have hsub : 2 * ((I.dist₂ + I.radius) / I.speed₂) -
          (I.dist₂ / I.speed₂ + 2 * I.radius / I.speed₂) = I.dist₂ / I.speed₂ := by
        field_simp; ring
      simp only [Instance.dist₂_eq_dist] at hsub ⊢
      have hnn : 0 ≤ dist I.pos₂ I.source / I.speed₂ := div_nonneg dist_nonneg I.speed₂_pos.le
      linarith
  rcases hcases with ⟨_, heq⟩ | ⟨t_hit, hmem, _, _, _, _, _, hbr⟩
  · exact heq.le.trans hsolo_le2
  · rcases hbr with ⟨hge, heq⟩ | ⟨hlt, heq⟩
    · rw [heq]; exact (spiral_solo_hit_time_le (I := I.swap) hmem.2 hge).trans hsolo_le2
    · simp only [Instance.swap_source, Instance.swap_radius,
        Instance.swap_speed₁, Instance.swap_speed₂] at heq ⊢
      rw [heq, max_eq_left h12]
      have hd_eq := dist_spiralSoloTraj_of_le_dep (O := O₂) (D := I.radius) I.speed₂_pos
        hmem.1 hlt.le
      have hd_le : dist (spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_hit) I.source ≤
          max 0 (I.dist₂ - I.speed₂ * t_hit) := by
        rw [hd_eq]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
      rcases le_total (I.dist₂ - I.speed₂ * t_hit) 0 with hnp | hnn
      · rw [max_eq_left hnp] at hd_le
        have hd0 : dist (spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_hit) I.source = 0 :=
          le_antisymm hd_le dist_nonneg
        rw [hd0, zero_add]
        have hle_d : spiralDepTime I.pos₂ I.source I.radius I.speed₂ ≤
            I.dist₂ / I.speed₂ + I.radius / I.speed₂ :=
          spiralDepTime_le_arr_add I.radius_pos I.speed₂_pos
        have h2' : I.dist₂ / I.speed₂ + I.radius / I.speed₂ + I.radius / I.speed₂ ≤
            2 * ((I.dist₂ + I.radius) / I.speed₂) := by
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hsub : 2 * ((I.dist₂ + I.radius) / I.speed₂) -
              (I.dist₂ / I.speed₂ + I.radius / I.speed₂ + I.radius / I.speed₂) =
              I.dist₂ / I.speed₂ := by field_simp; ring
          linarith [div_nonneg I.dist₂_nonneg I.speed₂_pos.le]
        linarith
      · rw [max_eq_right hnn] at hd_le
        have hdiv : (dist (spiralSoloTraj I.pos₂ I.source O₂ I.radius I.speed₂ t_hit) I.source +
            I.radius) / I.speed₂ ≤ (I.dist₂ - I.speed₂ * t_hit + I.radius) / I.speed₂ :=
          div_le_div_of_nonneg_right (by linarith) I.speed₂_pos.le
        have hsimp : t_hit + (I.dist₂ - I.speed₂ * t_hit + I.radius) / I.speed₂ =
            (I.dist₂ + I.radius) / I.speed₂ := by
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp; ring
        have hpos : 0 < (I.dist₂ + I.radius) / I.speed₂ :=
          div_pos (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos
        linarith

/-- Swapping robots preserves the delivery time of `spiralVisibleBoundarySchedule`. -/
public lemma spiralSchedule_swap (I : Instance) (O₁ O₂ : PlaneIsometry) :
    (spiralVisibleBoundarySchedule I O₁ O₂).time =
      (spiralVisibleBoundarySchedule I.swap O₂ O₁).time := by
  by_cases hmeet : I.dist₂ / I.speed₂ ≤ spiralDepTime I.pos₁ I.source I.radius I.speed₁ ∧
      I.dist₁ / I.speed₁ ≤ spiralDepTime I.pos₂ I.source I.radius I.speed₂
  · have hmeet' : I.swap.dist₂ / I.swap.speed₂ ≤
        spiralDepTime I.swap.pos₁ I.swap.source I.swap.radius I.swap.speed₁ ∧
        I.swap.dist₁ / I.swap.speed₁ ≤
        spiralDepTime I.swap.pos₂ I.swap.source I.swap.radius I.swap.speed₂ := ⟨hmeet.2, hmeet.1⟩
    rw [spiralSchedule_time_of_meet I O₁ O₂ hmeet,
      spiralSchedule_time_of_meet I.swap O₂ O₁ hmeet']
    simp only [Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_radius,
      Instance.swap_speed₁, Instance.swap_speed₂]
    simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist]
    rw [max_comm (dist I.pos₁ I.source / I.speed₁), max_comm I.speed₁]
  · unfold spiralVisibleBoundarySchedule
    simp only [Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_source, Instance.swap_radius,
      Instance.swap_pos₁, Instance.swap_pos₂, Instance.swap_speed₁, Instance.swap_speed₂,
      Instance.swap_swap] at hmeet ⊢
    simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist] at hmeet ⊢
    have hmeet' : ¬ (dist I.pos₁ I.source / I.speed₁ ≤
        spiralDepTime I.pos₂ I.source I.radius I.speed₂ ∧
        dist I.pos₂ I.source / I.speed₂ ≤
        spiralDepTime I.pos₁ I.source I.radius I.speed₁) := fun h ↦ hmeet ⟨h.2, h.1⟩
    simp only [hmeet, hmeet', ↓reduceIte]
    by_cases h1 : spiralDepTime I.pos₁ I.source I.radius I.speed₁ <
        dist I.pos₂ I.source / I.speed₂
    · have h2 : ¬ spiralDepTime I.pos₂ I.source I.radius I.speed₂ <
          dist I.pos₁ I.source / I.speed₁ := by
        have hle₁ := arr_le_spiralDepTime (p := I.pos₁) (S := I.source) I.radius_pos I.speed₁_pos
        have hle₂ := arr_le_spiralDepTime (p := I.pos₂) (S := I.source) I.radius_pos I.speed₂_pos
        linarith
      simp only [h1, h2, ↓reduceIte, DeliverySchedule.swap_time]
    · have h2 : spiralDepTime I.pos₂ I.source I.radius I.speed₂ <
          dist I.pos₁ I.source / I.speed₁ := by
        by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      simp only [h1, h2, ↓reduceIte, DeliverySchedule.swap_time]

end Papers.arxiv_2210_04080
end
