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

public import Papers.arxiv_2210_04080.DyadicSpiralTraj

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Refutation of Lemma 4.4 (`lm:need_lower_bound_D`, `main.tex:720-739`)

Lemma 4.4 of Coleman, Kranakis, Krizanc, and Morales-Ponce (`arXiv:2210.04080`,
`main.tex:720-739`) claims that under the `NoAxis / InvisibleBoundary` model, no online algorithm
can achieve a constant competitive ratio on instances where one robot starts at `S` without a
known lower bound on the critical distance `D`. Its proof relies at `main.tex:735` on Lemma 4.1
(`lm:meet_at_source`), which is itself refuted in `Lemma41Refute`.

Building on the infinite dyadic spiral trajectory `dsSearchTraj` from `DyadicSpiralTraj`, this
module constructs `discretizedSpiralInvisibleAlg : NoAxisInvisibleAlg
(fun I ↦ I.pos₁ = I.source ∨ I.pos₂ = I.source)` — strictly independent of `D`, with no lower
bound on `D` — and proves that it achieves constant competitive ratio `32` across all `D > 0`
and all disoriented local frames `O₁, O₂ : O(2)`.

## Main definitions

- `discretizedSpiralInvisibleAlg`: `D`-independent `NoAxis / InvisibleBoundary` algorithm on
  `fun I ↦ I.pos₁ = I.source ∨ I.pos₂ = I.source` using an infinite dyadic sequence of `2π`
  logarithmic spirals converging in time `< 4 * d₂ / v₂`.

## Main results

- `discretizedSpiralInvisibleAlg_competitive`: competitive ratio `32` of
  `discretizedSpiralInvisibleAlg` for all `D > 0` with one robot starting at `S`.
- `refute_lemma_need_lower_bound_D`: constructive disproof of Lemma 4.4 (`lm:need_lower_bound_D`).

## References

- Jared Coleman, Evangelos Kranakis, Danny Krizanc, and Oscar Morales-Ponce,
  *Delivery to Safety with Two Cooperating Robots*, `arXiv:2210.04080`, Section 4.3, Lemma 4.4.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Infinite-horizon first-collision splicing (`dsRelayTrajs`) -/

private def invSwap (C : InvisibleConfig) : InvisibleConfig where
  source := C.source
  pos₁ := C.pos₂
  pos₂ := C.pos₁
  speed₁ := C.speed₂
  speed₂ := C.speed₁
  speed₁_pos := C.speed₂_pos
  speed₂_pos := C.speed₁_pos

/-- Radius-independent first-collision set `{ t ≥ 0 | f₁ t = f₂ t }` for the case `pos₁ = S`,
`pos₂ ≠ S`. -/
private noncomputable def dsHitSet (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) : Set ℝ :=
  { t : ℝ | 0 ≤ t ∧ C.source + (dyadicSpeed C.speed₁ * t) • O₁ eastVec =
      dsSearchTraj C.pos₂ C.source O₂ C.speed₂ t }

private lemma dsHitSet_closed (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry)
    (hp₂ : C.pos₂ ≠ C.source) :
    IsClosed (dsHitSet C O₁ O₂) := by
  let g₁ : ℝ → Plane := fun t ↦ C.source + (dyadicSpeed C.speed₁ * max 0 t) • O₁ eastVec
  let g₂ : ℝ → Plane := fun t ↦ dsSearchTraj C.pos₂ C.source O₂ C.speed₂ (max 0 t)
  have hsub : dsHitSet C O₁ O₂ = Set.Ici (0 : ℝ) ∩ { t : ℝ | g₁ t = g₂ t } := by
    ext t
    simp only [dsHitSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, g₁, g₂]
    constructor
    · rintro ⟨ht, heq⟩; exact ⟨ht, by rw [max_eq_right ht]; exact heq⟩
    · rintro ⟨ht, heq⟩; exact ⟨ht, by rwa [max_eq_right ht] at heq⟩
  rw [hsub]
  have hcont₁ : Continuous g₁ := by
    have hmax : Continuous (fun t : ℝ ↦ max (0 : ℝ) t) := continuous_const.max continuous_id
    exact continuous_const.add ((continuous_const.mul hmax).smul continuous_const)
  have hcont₂ : Continuous g₂ := by
    have hlip : LipschitzWith ⟨C.speed₂, C.speed₂_pos.le⟩ g₂ :=
      LipschitzWith.of_dist_le_mul fun t t' ↦ by
        have h1 := dsSearchTraj_lip (O := O₂) C.speed₂_pos hp₂ (max 0 t) (le_max_left _ _)
          (max 0 t') (le_max_left _ _)
        have h2 : |max (0 : ℝ) t - max 0 t'| ≤ |t - t'| := by
          simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs t t' 0
        change dist (g₂ t) (g₂ t') ≤ C.speed₂ * dist t t'
        rw [Real.dist_eq]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 C.speed₂_pos.le)
    exact hlip.continuous
  exact isClosed_Ici.inter (isClosed_eq hcont₁ hcont₂)

private lemma dsHitSet_bddBelow (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    BddBelow (dsHitSet C O₁ O₂) :=
  ⟨0, fun _ ht ↦ ht.1⟩

/-- Radius-independent spliced trajectories `(traj₁, traj₂, bomb)` when `r₁` starts at `S` and `r₂`
starts away from `S`. -/
private noncomputable def dsRelayTrajs (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    (ℝ → Plane) × (ℝ → Plane) × (ℝ → Plane) := by
  classical
  exact
    let f₁ : ℝ → Plane := fun t ↦ C.source + (dyadicSpeed C.speed₁ * t) • O₁ eastVec
    let f₂ : ℝ → Plane := fun t ↦ dsSearchTraj C.pos₂ C.source O₂ C.speed₂ t
    if (dsHitSet C O₁ O₂).Nonempty then
      let t_hit := sInf (dsHitSet C O₁ O₂)
      let p_hit := f₁ t_hit
      let u_dir := radialOutDir (if C.speed₂ ≤ C.speed₁ then O₁ else O₂) p_hit C.source
      if C.speed₂ ≤ C.speed₁ then
        (fun t ↦ if t ≤ t_hit then f₁ t else p_hit + (C.speed₁ * (t - t_hit)) • u_dir,
         fun t ↦ if t ≤ t_hit then f₂ t else p_hit,
         fun t ↦ if t ≤ t_hit then f₁ t else p_hit + (C.speed₁ * (t - t_hit)) • u_dir)
      else
        (fun t ↦ if t ≤ t_hit then f₁ t else p_hit,
         fun t ↦ if t ≤ t_hit then f₂ t else p_hit + (C.speed₂ * (t - t_hit)) • u_dir,
         fun t ↦ if t ≤ t_hit then f₁ t else p_hit + (C.speed₂ * (t - t_hit)) • u_dir)
    else
      (f₁, f₂, f₁)

/-- Exact delivery time of `dsRelayTrajs` on an instance `I` with `I.pos₁ = I.source`,
`I.pos₂ ≠ I.source`. -/
private noncomputable def dsRelayTime (I : Instance) (O₁ O₂ : PlaneIsometry) : ℝ := by
  classical
  exact
    let C := I.toInvisible
    if (dsHitSet C O₁ O₂).Nonempty then
      let t_hit := sInf (dsHitSet C O₁ O₂)
      let r_hit := dyadicSpeed I.speed₁ * t_hit
      if I.radius ≤ r_hit then I.radius / dyadicSpeed I.speed₁
      else t_hit + (I.radius - r_hit) / max I.speed₁ I.speed₂
    else
      I.radius / dyadicSpeed I.speed₁

private lemma dsRelayTrajs_valid (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hp₁ : I.pos₁ = I.source) (hp₂ : I.pos₂ ≠ I.source) :
    ∃ S : DeliverySchedule I,
      S.time = dsRelayTime I O₁ O₂ ∧
      S.traj₁ = (dsRelayTrajs I.toInvisible O₁ O₂).1 ∧
      S.traj₂ = (dsRelayTrajs I.toInvisible O₁ O₂).2.1 ∧
      S.bomb = (dsRelayTrajs I.toInvisible O₁ O₂).2.2 := by
  classical
  set C := I.toInvisible
  let f₁ : ℝ → Plane := fun t ↦ I.source + (dyadicSpeed I.speed₁ * t) • O₁ eastVec
  let f₂ : ℝ → Plane := fun t ↦ dsSearchTraj I.pos₂ I.source O₂ I.speed₂ t
  have hu₁ : 0 < dyadicSpeed I.speed₁ := dyadicSpeed_pos I.speed₁
  have hu₁_le : dyadicSpeed I.speed₁ ≤ I.speed₁ := dyadicSpeed_le I.speed₁_pos
  have hu_norm : ‖O₁ eastVec‖ = 1 := by rw [O₁.norm_map, norm_eastVec]
  have hf₁_zero : f₁ 0 = I.pos₁ := by simp [f₁, hp₁]
  have hf₂_zero : f₂ 0 = I.pos₂ := dsSearchTraj_zero I.speed₂_pos
  have hf₁_lip : ∀ t t' : ℝ, dist (f₁ t) (f₁ t') ≤ I.speed₁ * |t - t'| := fun t t' ↦ by
    dsimp only [f₁]
    rw [dist_ray_points I.source (O₁ eastVec) hu_norm]
    have : dyadicSpeed I.speed₁ * t - dyadicSpeed I.speed₁ * t' =
        dyadicSpeed I.speed₁ * (t - t') := by ring
    rw [this, abs_mul, abs_of_pos hu₁]
    exact mul_le_mul_of_nonneg_right hu₁_le (abs_nonneg _)
  have hf₂_lip : ∀ t ≥ 0, ∀ t' ≥ 0, dist (f₂ t) (f₂ t') ≤ I.speed₂ * |t - t'| :=
    dsSearchTraj_lip I.speed₂_pos hp₂
  have hf₁_dist : ∀ t ≥ 0, dist (f₁ t) I.source = dyadicSpeed I.speed₁ * t := fun t ht ↦ by
    dsimp only [f₁]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hu₁.le ht)]
  unfold dsRelayTrajs dsRelayTime
  dsimp only [C]
  by_cases hE : (dsHitSet I.toInvisible O₁ O₂).Nonempty
  · simp only [hE, ↓reduceIte]
    simp only [Instance.toInvisible_source, Instance.toInvisible_pos₂,
      Instance.toInvisible_speed₁, Instance.toInvisible_speed₂]
    set t_hit := sInf (dsHitSet I.toInvisible O₁ O₂)
    have hmem : t_hit ∈ dsHitSet I.toInvisible O₁ O₂ :=
      (dsHitSet_closed I.toInvisible O₁ O₂ hp₂).csInf_mem hE
        (dsHitSet_bddBelow I.toInvisible O₁ O₂)
    have ht_hit_nn : 0 ≤ t_hit := hmem.1
    have hhit_eq : f₁ t_hit = f₂ t_hit := hmem.2
    have hdist_hit : dist (f₁ t_hit) I.source = dyadicSpeed I.speed₁ * t_hit :=
      hf₁_dist t_hit ht_hit_nn
    set T := if I.radius ≤ dyadicSpeed I.speed₁ * t_hit then I.radius / dyadicSpeed I.speed₁
      else t_hit + (I.radius - dyadicSpeed I.speed₁ * t_hit) / max I.speed₁ I.speed₂
    have hT_nn : 0 ≤ T := by
      dsimp only [T]; split_ifs with hD
      · exact div_nonneg I.radius_pos.le hu₁.le
      · have : 0 < I.radius - dyadicSpeed I.speed₁ * t_hit := sub_pos.mpr (lt_of_not_ge hD)
        have hvm : 0 < max I.speed₁ I.speed₂ := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
        linarith [div_pos this hvm]
    by_cases h12 : I.speed₂ ≤ I.speed₁
    · simp only [h12, ↓reduceIte]
      set u_dir := radialOutDir O₁ (f₁ t_hit) I.source
      have hud_norm : ‖u_dir‖ = 1 := norm_radialOutDir _ _ _
      have hmax : max I.speed₁ I.speed₂ = I.speed₁ := max_eq_left h12
      let tr₁ : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₁ t else f₁ t_hit + (I.speed₁ * (t - t_hit)) • u_dir
      let tr₂ : ℝ → Plane := fun t ↦ if t ≤ t_hit then f₂ t else f₁ t_hit
      have htr₁_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (tr₁ t) (tr₁ t') ≤ I.speed₁ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [tr₁, ht.2, ht'.2, ↓reduceIte]; exact hf₁_lip t t'
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_hit T,
              tr₁ s = f₁ t_hit + (I.speed₁ * (s - t_hit)) • u_dir := fun s hs ↦ by
            dsimp only [tr₁]; split_ifs with hle
            · rw [le_antisymm hle hs.1]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_ray_points (f₁ t_hit) u_dir hud_norm]
          have : I.speed₁ * (t - t_hit) - I.speed₁ * (t' - t_hit) = I.speed₁ * (t - t') := by ring
          rw [this, abs_mul, abs_of_pos I.speed₁_pos]
      have htr₂_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (tr₂ t) (tr₂ t') ≤ I.speed₂ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [tr₂, ht.2, ht'.2, ↓reduceIte]; exact hf₂_lip t ht.1 t' ht'.1
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_hit T, tr₂ s = f₁ t_hit := fun s hs ↦ by
            dsimp only [tr₂]; split_ifs with hle
            · rw [le_antisymm hle hs.1, hhit_eq]
            · rfl
          rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg I.speed₂_pos.le (abs_nonneg _)
      have hdeliv : I.radius ≤ dist (tr₁ T) I.source := by
        dsimp only [T]
        split_ifs with hD
        · have hle_hit : I.radius / dyadicSpeed I.speed₁ ≤ t_hit :=
            (div_le_iff₀ hu₁).mpr (by linarith)
          simp only [tr₁, hle_hit, ↓reduceIte]
          rw [hf₁_dist _ (div_nonneg I.radius_pos.le hu₁.le), mul_div_cancel₀ _ hu₁.ne']
        · have hlt_hit : t_hit < t_hit + (I.radius - dyadicSpeed I.speed₁ * t_hit) /
              max I.speed₁ I.speed₂ := by
            have : 0 < I.radius - dyadicSpeed I.speed₁ * t_hit := sub_pos.mpr (lt_of_not_ge hD)
            have hvm : 0 < max I.speed₁ I.speed₂ := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
            linarith [div_pos this hvm]
          rw [hmax] at hlt_hit ⊢
          simp only [tr₁, not_le.mpr hlt_hit, ↓reduceIte, add_sub_cancel_left,
            mul_div_cancel₀ _ I.speed₁_pos.ne']
          rw [dist_add_smul_radialOutDir _ _ _ (sub_nonneg.mpr (le_of_not_ge hD)), hdist_hit]
          linarith
      refine ⟨{
        time := T
        time_nonneg := hT_nn
        traj₁ := tr₁
        traj₂ := tr₂
        bomb := tr₁
        traj₁_zero := by simp only [tr₁, ht_hit_nn, ↓reduceIte]; exact hf₁_zero
        traj₂_zero := by simp only [tr₂, ht_hit_nn, ↓reduceIte]; exact hf₂_zero
        bomb_zero := by simp only [tr₁, ht_hit_nn, ↓reduceIte, f₁, mul_zero, zero_smul, add_zero]
        delivered := hdeliv
        traj₁_lip := htr₁_lip
        traj₂_lip := htr₂_lip
        bomb_lip_max := fun t ht t' ht' ↦
          (htr₁_lip t ht t' ht').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        bomb_lip₁_of_no_r₂ := fun a b ha hab hb _ ↦ by
          simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using
            htr₁_lip a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩
        bomb_lip₂_of_no_r₁ := fun a b _ hab _ hno ↦ by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · exact absurd rfl (hno ((a + b) / 2) ⟨by linarith, by linarith⟩)
        bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt
          · rfl
          · exact absurd rfl (hno ((a + c) / 2) ⟨by linarith, by linarith⟩).1 },
        rfl, rfl, rfl, rfl⟩
    · simp only [h12, ↓reduceIte]
      set u_dir := radialOutDir O₂ (f₁ t_hit) I.source
      have hud_norm : ‖u_dir‖ = 1 := norm_radialOutDir _ _ _
      have hmax : max I.speed₁ I.speed₂ = I.speed₂ := max_eq_right (le_of_not_ge h12)
      let tr₁ : ℝ → Plane := fun t ↦ if t ≤ t_hit then f₁ t else f₁ t_hit
      let tr₂ : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₂ t else f₁ t_hit + (I.speed₂ * (t - t_hit)) • u_dir
      let bm : ℝ → Plane := fun t ↦
        if t ≤ t_hit then f₁ t else f₁ t_hit + (I.speed₂ * (t - t_hit)) • u_dir
      have htr₁_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (tr₁ t) (tr₁ t') ≤ I.speed₁ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [tr₁, ht.2, ht'.2, ↓reduceIte]; exact hf₁_lip t t'
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_hit T, tr₁ s = f₁ t_hit := fun s hs ↦ by
            dsimp only [tr₁]; split_ifs with hle
            · rw [le_antisymm hle hs.1]
            · rfl
          rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg I.speed₁_pos.le (abs_nonneg _)
      have htr₂_lip : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (tr₂ t) (tr₂ t') ≤ I.speed₂ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [tr₂, ht.2, ht'.2, ↓reduceIte]; exact hf₂_lip t ht.1 t' ht'.1
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_hit T,
              tr₂ s = f₁ t_hit + (I.speed₂ * (s - t_hit)) • u_dir := fun s hs ↦ by
            dsimp only [tr₂]; split_ifs with hle
            · rw [le_antisymm hle hs.1, hhit_eq]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_ray_points (f₁ t_hit) u_dir hud_norm]
          have : I.speed₂ * (t - t_hit) - I.speed₂ * (t' - t_hit) = I.speed₂ * (t - t') := by ring
          rw [this, abs_mul, abs_of_pos I.speed₂_pos]
      have hbm_lip_max : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          dist (bm t) (bm t') ≤ max I.speed₁ I.speed₂ * |t - t'| := by
        refine dist_le_of_split (c := t_hit) ?_ ?_
        · intro t ht t' ht'
          simp only [bm, ht.2, ht'.2, ↓reduceIte]
          exact (hf₁_lip t t').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_hit T,
              bm s = f₁ t_hit + (I.speed₂ * (s - t_hit)) • u_dir := fun s hs ↦ by
            dsimp only [bm]; split_ifs with hle
            · rw [le_antisymm hle hs.1]; simp
            · rfl
          rw [heq t ht, heq t' ht', dist_ray_points (f₁ t_hit) u_dir hud_norm]
          have : I.speed₂ * (t - t_hit) - I.speed₂ * (t' - t_hit) = I.speed₂ * (t - t') := by ring
          rw [this, abs_mul, abs_of_pos I.speed₂_pos, hmax]
      have hdeliv : I.radius ≤ dist (bm T) I.source := by
        dsimp only [T]
        split_ifs with hD
        · have hle_hit : I.radius / dyadicSpeed I.speed₁ ≤ t_hit :=
            (div_le_iff₀ hu₁).mpr (by linarith)
          simp only [bm, hle_hit, ↓reduceIte]
          rw [hf₁_dist _ (div_nonneg I.radius_pos.le hu₁.le), mul_div_cancel₀ _ hu₁.ne']
        · have hlt_hit : t_hit < t_hit + (I.radius - dyadicSpeed I.speed₁ * t_hit) /
              max I.speed₁ I.speed₂ := by
            have : 0 < I.radius - dyadicSpeed I.speed₁ * t_hit := sub_pos.mpr (lt_of_not_ge hD)
            have hvm : 0 < max I.speed₁ I.speed₂ := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
            linarith [div_pos this hvm]
          rw [hmax] at hlt_hit ⊢
          simp only [bm, not_le.mpr hlt_hit, ↓reduceIte, add_sub_cancel_left,
            mul_div_cancel₀ _ I.speed₂_pos.ne']
          rw [dist_add_smul_radialOutDir _ _ _ (sub_nonneg.mpr (le_of_not_ge hD)), hdist_hit]
          linarith
      refine ⟨{
        time := T
        time_nonneg := hT_nn
        traj₁ := tr₁
        traj₂ := tr₂
        bomb := bm
        traj₁_zero := by simp only [tr₁, ht_hit_nn, ↓reduceIte]; exact hf₁_zero
        traj₂_zero := by simp only [tr₂, ht_hit_nn, ↓reduceIte]; exact hf₂_zero
        bomb_zero := by simp only [bm, ht_hit_nn, ↓reduceIte, f₁, mul_zero, zero_smul, add_zero]
        delivered := hdeliv
        traj₁_lip := htr₁_lip
        traj₂_lip := htr₂_lip
        bomb_lip_max := hbm_lip_max
        bomb_lip₁_of_no_r₂ := fun a b _ hab _ hno ↦ by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · have hb_le : b ≤ t_hit := by
              by_contra hgt
              let m₀ := (max a t_hit + b) / 2
              have hm : m₀ ∈ Set.Ioo a b :=
                ⟨by dsimp only [m₀]; linarith [le_max_left a t_hit, lt_of_not_ge hgt],
                 by dsimp only [m₀]; linarith [max_lt hlt (lt_of_not_ge hgt)]⟩
              have hmt : ¬ m₀ ≤ t_hit := not_le.mpr (by
                dsimp only [m₀]; linarith [le_max_right a t_hit, lt_of_not_ge hgt])
              exact hno m₀ hm (by simp only [tr₂, bm, hmt, ↓reduceIte])
            simp only [bm, hab.trans hb_le, hb_le, ↓reduceIte]
            simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hf₁_lip a b
        bomb_lip₂_of_no_r₁ := fun a b ha hab hb hno ↦ by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · have ha_ge : t_hit ≤ a := by
              by_contra hlt'
              let m₀ := (a + min b t_hit) / 2
              have hm : m₀ ∈ Set.Ioo a b :=
                ⟨by dsimp only [m₀]; linarith [lt_min hlt (lt_of_not_ge hlt')],
                 by dsimp only [m₀]; linarith [min_le_left b t_hit, lt_of_not_ge hlt']⟩
              have hmt : m₀ ≤ t_hit := by
                dsimp only [m₀]; linarith [min_le_right b t_hit, lt_of_not_ge hlt']
              exact hno m₀ hm (by simp only [tr₁, bm, hmt, ↓reduceIte])
            have heq : ∀ s, t_hit ≤ s → bm s = tr₂ s := fun s hs ↦ by
              dsimp only [bm, tr₂]; split_ifs with hle
              · rw [le_antisymm hle hs, hhit_eq]
              · rfl
            rw [heq a ha_ge, heq b (ha_ge.trans hab)]
            simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using
              htr₂_lip a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩
        bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
          rcases eq_or_lt_of_le hac with rfl | hlt
          · rfl
          · exfalso
            let m₀ := (a + c) / 2
            have hm : m₀ ∈ Set.Ioo a c :=
              ⟨by dsimp only [m₀]; linarith, by dsimp only [m₀]; linarith⟩
            have hfree := hno m₀ hm
            dsimp only [tr₁, tr₂, bm] at hfree
            by_cases hle : m₀ ≤ t_hit
            · simp only [hle, ↓reduceIte] at hfree; exact hfree.1 rfl
            · simp only [hle, ↓reduceIte] at hfree; exact hfree.2 rfl },
        rfl, rfl, rfl, rfl⟩
  · simp only [hE, ↓reduceIte]
    refine ⟨{
      time := I.radius / dyadicSpeed I.speed₁
      time_nonneg := div_nonneg I.radius_pos.le hu₁.le
      traj₁ := f₁
      traj₂ := f₂
      bomb := f₁
      traj₁_zero := hf₁_zero
      traj₂_zero := hf₂_zero
      bomb_zero := by simp [f₁]
      delivered := by
        rw [hf₁_dist _ (div_nonneg I.radius_pos.le hu₁.le), mul_div_cancel₀ _ hu₁.ne']
      traj₁_lip := fun t _ t' _ ↦ hf₁_lip t t'
      traj₂_lip := fun t ht t' ht' ↦ hf₂_lip t ht.1 t' ht'.1
      bomb_lip_max := fun t _ t' _ ↦
        (hf₁_lip t t').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      bomb_lip₁_of_no_r₂ := fun a b _ hab _ _ ↦ by
        simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hf₁_lip a b
      bomb_lip₂_of_no_r₁ := fun a b _ hab _ hno ↦ by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · exact absurd rfl (hno ((a + b) / 2) ⟨by linarith, by linarith⟩)
      bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
        rcases eq_or_lt_of_le hac with rfl | hlt
        · rfl
        · exact absurd rfl (hno ((a + c) / 2) ⟨by linarith, by linarith⟩).1 },
      rfl, rfl, rfl, rfl⟩

private lemma dsRelayTrajs_transform (C : InvisibleConfig) (O₁ O₂ Q : PlaneIsometry)
    (S' : Plane) (t : ℝ) :
    let C' := C.transform S' Q
    (dsRelayTrajs C' (O₁.trans Q) (O₂.trans Q)).1 t =
      S' + Q ((dsRelayTrajs C O₁ O₂).1 t - C.source) ∧
    (dsRelayTrajs C' (O₁.trans Q) (O₂.trans Q)).2.1 t =
      S' + Q ((dsRelayTrajs C O₁ O₂).2.1 t - C.source) ∧
    (dsRelayTrajs C' (O₁.trans Q) (O₂.trans Q)).2.2 t =
      S' + Q ((dsRelayTrajs C O₁ O₂).2.2 t - C.source) := by
  classical
  have hset : dsHitSet (C.transform S' Q) (O₁.trans Q) (O₂.trans Q) = dsHitSet C O₁ O₂ := by
    ext s
    simp only [dsHitSet, InvisibleConfig.transform_source, InvisibleConfig.transform_pos₂,
      InvisibleConfig.transform_speed₁, InvisibleConfig.transform_speed₂, Set.mem_ofPred_eq,
      dsSearchTraj_transform Q O₂ C.pos₂ C.source S' C.speed₂ s]
    have h1 : S' + (dyadicSpeed C.speed₁ * s) • (O₁.trans Q) eastVec =
        S' + Q ((C.source + (dyadicSpeed C.speed₁ * s) • O₁ eastVec) - C.source) := by
      simp [map_smul]
    rw [h1]
    constructor <;> rintro ⟨hs, heq⟩ <;> refine ⟨hs, ?_⟩
    · have h2 := congrArg (fun x ↦ Q.symm (x - S')) heq
      simp only [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply] at h2
      exact (eq_sub_iff_add_eq'.mp h2)
    · rw [heq]
  dsimp only
  unfold dsRelayTrajs
  rw [hset]
  simp only [InvisibleConfig.transform_source, InvisibleConfig.transform_pos₂,
    InvisibleConfig.transform_speed₁, InvisibleConfig.transform_speed₂]
  have hf₁_tr : ∀ s : ℝ,
      S' + (dyadicSpeed C.speed₁ * s) • (O₁.trans Q) eastVec =
        S' + Q ((C.source + (dyadicSpeed C.speed₁ * s) • O₁ eastVec) - C.source) := fun s ↦ by
    simp [map_smul]
  have hf₂_tr : ∀ s : ℝ,
      dsSearchTraj (S' + Q (C.pos₂ - C.source)) S' (O₂.trans Q) C.speed₂ s =
        S' + Q (dsSearchTraj C.pos₂ C.source O₂ C.speed₂ s - C.source) :=
    dsSearchTraj_transform Q O₂ C.pos₂ C.source S' C.speed₂
  by_cases hE : (dsHitSet C O₁ O₂).Nonempty
  · simp only [hE, ↓reduceIte]
    set t_hit := sInf (dsHitSet C O₁ O₂)
    set p_hit := C.source + (dyadicSpeed C.speed₁ * t_hit) • O₁ eastVec
    have hp_eq : S' + (dyadicSpeed C.speed₁ * t_hit) • (O₁.trans Q) eastVec =
        S' + Q (p_hit - C.source) := hf₁_tr t_hit
    by_cases h12 : C.speed₂ ≤ C.speed₁
    · simp only [h12, ↓reduceIte]
      have hud : radialOutDir (O₁.trans Q) (S' + (dyadicSpeed C.speed₁ * t_hit) •
            (O₁.trans Q) eastVec) S' = Q (radialOutDir O₁ p_hit C.source) := by
        rw [hp_eq]; exact radialOutDir_transform O₁ Q p_hit C.source S'
      split_ifs with hle
      · exact ⟨hf₁_tr t, hf₂_tr t, hf₁_tr t⟩
      · have hray : S' + (dyadicSpeed C.speed₁ * t_hit) • (O₁.trans Q) eastVec +
            (C.speed₁ * (t - t_hit)) • radialOutDir (O₁.trans Q)
              (S' + (dyadicSpeed C.speed₁ * t_hit) • (O₁.trans Q) eastVec) S' =
            S' + Q (p_hit + (C.speed₁ * (t - t_hit)) • radialOutDir O₁ p_hit C.source -
              C.source) := by
          rw [hud, hp_eq, add_assoc, ← map_smul, ← map_add]; congr 2; abel
        exact ⟨hray, hp_eq, hray⟩
    · simp only [h12, ↓reduceIte]
      have hud : radialOutDir (O₂.trans Q) (S' + (dyadicSpeed C.speed₁ * t_hit) •
            (O₁.trans Q) eastVec) S' = Q (radialOutDir O₂ p_hit C.source) := by
        rw [hp_eq]; exact radialOutDir_transform O₂ Q p_hit C.source S'
      split_ifs with hle
      · exact ⟨hf₁_tr t, hf₂_tr t, hf₁_tr t⟩
      · have hray : S' + (dyadicSpeed C.speed₁ * t_hit) • (O₁.trans Q) eastVec +
            (C.speed₂ * (t - t_hit)) • radialOutDir (O₂.trans Q)
              (S' + (dyadicSpeed C.speed₁ * t_hit) • (O₁.trans Q) eastVec) S' =
            S' + Q (p_hit + (C.speed₂ * (t - t_hit)) • radialOutDir O₂ p_hit C.source -
              C.source) := by
          rw [hud, hp_eq, add_assoc, ← map_smul, ← map_add]; congr 2; abel
        exact ⟨hp_eq, hray, hray⟩
  · simp only [hE, ↓reduceIte]
    exact ⟨hf₁_tr t, hf₂_tr t, hf₁_tr t⟩

private lemma dsRelayTrajs_eq_before_hit (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry)
    (hp₂ : C.pos₂ ≠ C.source) {t₀ : ℝ}
    (hno : ∀ t ∈ Set.Ico 0 t₀, (dsRelayTrajs C O₁ O₂).1 t ≠ (dsRelayTrajs C O₁ O₂).2.1 t) :
    ∀ t ∈ Set.Icc 0 t₀,
      (dsRelayTrajs C O₁ O₂).1 t = C.source + (dyadicSpeed C.speed₁ * t) • O₁ eastVec ∧
      (dsRelayTrajs C O₁ O₂).2.1 t = dsSearchTraj C.pos₂ C.source O₂ C.speed₂ t ∧
      (dsRelayTrajs C O₁ O₂).2.2 t = C.source + (dyadicSpeed C.speed₁ * t) • O₁ eastVec := by
  classical
  unfold dsRelayTrajs at hno ⊢
  dsimp only at hno ⊢
  by_cases hE : (dsHitSet C O₁ O₂).Nonempty
  · simp only [hE, ↓reduceIte] at hno ⊢
    set t_hit := sInf (dsHitSet C O₁ O₂)
    have hmem : t_hit ∈ dsHitSet C O₁ O₂ :=
      (dsHitSet_closed C O₁ O₂ hp₂).csInf_mem hE (dsHitSet_bddBelow C O₁ O₂)
    have ht₀_le : t₀ ≤ t_hit := by
      by_contra hlt
      have h1 : t_hit ∈ Set.Ico 0 t₀ := ⟨hmem.1, lt_of_not_ge hlt⟩
      have hne := hno t_hit h1
      split_ifs at hne <;> simp only [le_refl, ↓reduceIte] at hne <;> exact hne hmem.2
    intro t ht
    have hle : t ≤ t_hit := ht.2.trans ht₀_le
    split_ifs <;> simp only [hle, ↓reduceIte, and_self]
  · simp only [hE, ↓reduceIte]
    intro t _; simp only [and_self]

private lemma dsRelayTime_le_solo (I : Instance) (O₁ O₂ : PlaneIsometry) :
    dsRelayTime I O₁ O₂ ≤ I.radius / dyadicSpeed I.speed₁ := by
  classical
  have hu₁ : 0 < dyadicSpeed I.speed₁ := dyadicSpeed_pos I.speed₁
  have hu₁_le : dyadicSpeed I.speed₁ ≤ max I.speed₁ I.speed₂ :=
    (dyadicSpeed_le I.speed₁_pos).trans (le_max_left _ _)
  unfold dsRelayTime
  dsimp only
  split_ifs with hE hD
  · exact le_rfl
  · have hrem_pos : 0 < I.radius - dyadicSpeed I.speed₁ * sInf (dsHitSet I.toInvisible O₁ O₂) :=
      sub_pos.mpr (lt_of_not_ge hD)
    have hdiv : (I.radius - dyadicSpeed I.speed₁ * sInf (dsHitSet I.toInvisible O₁ O₂)) /
        max I.speed₁ I.speed₂ ≤
        (I.radius - dyadicSpeed I.speed₁ * sInf (dsHitSet I.toInvisible O₁ O₂)) /
        dyadicSpeed I.speed₁ :=
      div_le_div_of_nonneg_left hrem_pos.le hu₁ hu₁_le
    have hcalc : sInf (dsHitSet I.toInvisible O₁ O₂) +
        (I.radius - dyadicSpeed I.speed₁ * sInf (dsHitSet I.toInvisible O₁ O₂)) /
        dyadicSpeed I.speed₁ = I.radius / dyadicSpeed I.speed₁ := by
      have hu₁' : dyadicSpeed I.speed₁ ≠ 0 := hu₁.ne'; field_simp; ring
    linarith
  · exact le_rfl

private lemma dsRelayTime_le_of_hit (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hp₂ : I.pos₂ ≠ I.source) {t_c : ℝ} (htc : 0 ≤ t_c)
    (heq : I.source + (dyadicSpeed I.speed₁ * t_c) • O₁ eastVec =
      dsSearchTraj I.pos₂ I.source O₂ I.speed₂ t_c) :
    dsRelayTime I O₁ O₂ ≤ t_c + I.radius / max I.speed₁ I.speed₂ := by
  classical
  have hE : (dsHitSet I.toInvisible O₁ O₂).Nonempty := ⟨t_c, htc, heq⟩
  have hmem := (dsHitSet_closed I.toInvisible O₁ O₂ hp₂).csInf_mem hE
    (dsHitSet_bddBelow I.toInvisible O₁ O₂)
  have hle_tc : sInf (dsHitSet I.toInvisible O₁ O₂) ≤ t_c :=
    csInf_le (dsHitSet_bddBelow I.toInvisible O₁ O₂) ⟨htc, heq⟩
  have hu₁ : 0 < dyadicSpeed I.speed₁ := dyadicSpeed_pos I.speed₁
  have hvm : 0 < max I.speed₁ I.speed₂ := lt_of_lt_of_le I.speed₁_pos (le_max_left _ _)
  unfold dsRelayTime
  dsimp only
  simp only [hE, ↓reduceIte]
  split_ifs with hD
  · have h1 : I.radius / dyadicSpeed I.speed₁ ≤ sInf (dsHitSet I.toInvisible O₁ O₂) :=
      (div_le_iff₀ hu₁).mpr (by linarith)
    linarith [div_pos I.radius_pos hvm]
  · have hnn : 0 ≤ dyadicSpeed I.speed₁ * sInf (dsHitSet I.toInvisible O₁ O₂) :=
      mul_nonneg hu₁.le hmem.1
    have hdiv : (I.radius - dyadicSpeed I.speed₁ * sInf (dsHitSet I.toInvisible O₁ O₂)) /
        max I.speed₁ I.speed₂ ≤ I.radius / max I.speed₁ I.speed₂ :=
      div_le_div_of_nonneg_right (by linarith) hvm.le
    linarith

/-! ### Full `NoAxis / InvisibleBoundary` algorithm `discretizedSpiralInvisibleAlg` -/

private noncomputable def dsTrajs (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    (ℝ → Plane) × (ℝ → Plane) × (ℝ → Plane) := by
  classical
  exact
    if C.pos₁ = C.source then
      if C.pos₂ = C.source then
        if C.speed₂ ≤ C.speed₁ then
          (fun t ↦ C.source + (C.speed₁ * t) • O₁ eastVec,
           fun _ ↦ C.source,
           fun t ↦ C.source + (C.speed₁ * t) • O₁ eastVec)
        else
          (fun _ ↦ C.source,
           fun t ↦ C.source + (C.speed₂ * t) • O₂ eastVec,
           fun t ↦ C.source + (C.speed₂ * t) • O₂ eastVec)
      else
        dsRelayTrajs C O₁ O₂
    else
      if C.pos₂ = C.source then
        let res := dsRelayTrajs (invSwap C) O₂ O₁
        (res.2.1, res.1, res.2.2)
      else
        (fun t ↦ segTraj C.pos₁ C.source 0 (dist C.pos₁ C.source / C.speed₁) t,
         fun t ↦ segTraj C.pos₂ C.source 0 (dist C.pos₂ C.source / C.speed₂) t,
         fun _ ↦ C.source)

private noncomputable def dsDeliveryTime (I : Instance) (O₁ O₂ : PlaneIsometry) : ℝ := by
  classical
  exact
    if I.pos₁ = I.source then
      if I.pos₂ = I.source then
        I.radius / max I.speed₁ I.speed₂
      else
        dsRelayTime I O₁ O₂
    else
      if I.pos₂ = I.source then
        dsRelayTime I.swap O₂ O₁
      else
        0

private lemma dsTrajs_zero (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry) :
    (dsTrajs C O₁ O₂).1 0 = C.pos₁ ∧ (dsTrajs C O₁ O₂).2.1 0 = C.pos₂ := by
  classical
  unfold dsTrajs
  by_cases h1 : C.pos₁ = C.source
  · by_cases h2 : C.pos₂ = C.source
    · simp only [h1, h2, ↓reduceIte]
      split_ifs <;> simp
    · simp only [h1, h2, ↓reduceIte]
      unfold dsRelayTrajs
      dsimp only
      by_cases hE : (dsHitSet C O₁ O₂).Nonempty
      · have hmem := (dsHitSet_closed C O₁ O₂ h2).csInf_mem hE (dsHitSet_bddBelow C O₁ O₂)
        simp only [hE, ↓reduceIte]
        split_ifs <;> simp only [hmem.1, ↓reduceIte, mul_zero, zero_smul, add_zero,
          dsSearchTraj_zero C.speed₂_pos, and_self]
      · simp only [hE, ↓reduceIte, mul_zero, zero_smul, add_zero,
          dsSearchTraj_zero C.speed₂_pos, and_self]
  · by_cases h2 : C.pos₂ = C.source
    · simp only [h1, h2, ↓reduceIte]
      unfold dsRelayTrajs
      by_cases hE : (dsHitSet (invSwap C) O₂ O₁).Nonempty
      · have hmem := (dsHitSet_closed (invSwap C) O₂ O₁ h1).csInf_mem hE
          (dsHitSet_bddBelow (invSwap C) O₂ O₁)
        simp only [hE, ↓reduceIte]
        split_ifs <;>
        · simp only [hmem.1, ↓reduceIte]
          simp only [invSwap, mul_zero, zero_smul, add_zero,
            dsSearchTraj_zero C.speed₁_pos, and_self]
      · simp only [hE, ↓reduceIte]
        dsimp only [invSwap]
        simp only [mul_zero, zero_smul, add_zero, dsSearchTraj_zero C.speed₁_pos, and_self]
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨segTraj_of_le le_rfl, segTraj_of_le le_rfl⟩

private lemma dsTrajs_swap (C : InvisibleConfig) (O₁ O₂ : PlaneIsometry)
    (hnot_both : ¬ (C.pos₁ = C.source ∧ C.pos₂ = C.source)) :
    (dsTrajs (invSwap C) O₂ O₁).1 = (dsTrajs C O₁ O₂).2.1 ∧
    (dsTrajs (invSwap C) O₂ O₁).2.1 = (dsTrajs C O₁ O₂).1 ∧
    (dsTrajs (invSwap C) O₂ O₁).2.2 = (dsTrajs C O₁ O₂).2.2 := by
  classical
  unfold dsTrajs
  dsimp only [invSwap]
  by_cases h1 : C.pos₁ = C.source
  · have h2 : C.pos₂ ≠ C.source := fun h ↦ hnot_both ⟨h1, h⟩
    simp only [h1, h2, ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩
  · by_cases h2 : C.pos₂ = C.source
    · simp only [h1, h2, ↓reduceIte, and_self]
    · simp only [h1, h2, ↓reduceIte, and_self]

private lemma dsTrajs_local_causal₁ (C C' : InvisibleConfig) (O₁ O₂ O₁' O₂' : PlaneIsometry)
    (hv₁ : C.speed₁ = C'.speed₁)
    (hq₁ : O₁.symm (C.pos₁ - C.source) = O₁'.symm (C'.pos₁ - C'.source))
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (hnoC : ∀ t ∈ Set.Ico 0 t₀, (dsTrajs C O₁ O₂).1 t ≠ (dsTrajs C O₁ O₂).2.1 t)
    (hnoC' : ∀ t ∈ Set.Ico 0 t₀, (dsTrajs C' O₁' O₂').1 t ≠ (dsTrajs C' O₁' O₂').2.1 t)
    (hobs : ∀ t ∈ Set.Ico 0 t₀,
      ((dsTrajs C O₁ O₂).1 t = C.source ∨ (dsTrajs C' O₁' O₂').1 t = C'.source) →
      ((dsTrajs C O₁ O₂).2.2 t = C.source ↔ (dsTrajs C' O₁' O₂').2.2 t = C'.source))
    (t : ℝ) (ht : t ∈ Set.Icc 0 t₀) :
    O₁.symm ((dsTrajs C O₁ O₂).1 t - C.source) =
      O₁'.symm ((dsTrajs C' O₁' O₂').1 t - C'.source) := by
  classical
  have hd₁ : dist C.pos₁ C.source = dist C'.pos₁ C'.source := by
    have h := congrArg norm hq₁; simpa [dist_eq_norm, -map_sub] using h
  have ht₁_eq : dist C.pos₁ C.source / C.speed₁ = dist C'.pos₁ C'.source / C'.speed₁ := by
    rw [hd₁, hv₁]
  have hpos_iff : C.pos₁ = C.source ↔ C'.pos₁ = C'.source := by
    rw [← dist_eq_zero (x := C.pos₁), ← dist_eq_zero (x := C'.pos₁), hd₁]
  by_cases hp₁ : C.pos₁ = C.source
  · have hp₁' : C'.pos₁ = C'.source := hpos_iff.mp hp₁
    by_cases hboth : C.pos₂ = C.source ∨ C'.pos₂ = C'.source
    · have ht₀_zero : t₀ = 0 := by
        rcases eq_or_lt_of_le ht₀ with h0 | hpos
        · exact h0.symm
        · exfalso
          rcases hboth with h2 | h2'
          · have hz := dsTrajs_zero C O₁ O₂
            exact hnoC 0 ⟨le_rfl, hpos⟩ (by rw [hz.1, hz.2, hp₁, h2])
          · have hz := dsTrajs_zero C' O₁' O₂'
            exact hnoC' 0 ⟨le_rfl, hpos⟩ (by rw [hz.1, hz.2, hp₁', h2'])
      have ht0 : t = 0 := le_antisymm (ht.2.trans ht₀_zero.le) ht.1
      rw [ht0, (dsTrajs_zero C O₁ O₂).1, (dsTrajs_zero C' O₁' O₂').1, hq₁]
    · push Not at hboth
      have hL : (dsTrajs C O₁ O₂).1 t =
          C.source + (dyadicSpeed C.speed₁ * t) • O₁ eastVec := by
        unfold dsTrajs at hnoC ⊢
        simp only [hp₁, hboth.1, ↓reduceIte] at hnoC ⊢
        exact (dsRelayTrajs_eq_before_hit C O₁ O₂ hboth.1 hnoC t ht).1
      have hR : (dsTrajs C' O₁' O₂').1 t =
          C'.source + (dyadicSpeed C'.speed₁ * t) • O₁' eastVec := by
        unfold dsTrajs at hnoC' ⊢
        simp only [hp₁', hboth.2, ↓reduceIte] at hnoC' ⊢
        exact (dsRelayTrajs_eq_before_hit C' O₁' O₂' hboth.2 hnoC' t ht).1
      rw [hL, hR, hv₁]; simp
  · have hp₁' : C'.pos₁ ≠ C'.source := mt hpos_iff.mpr hp₁
    have hpre : ∀ (K : InvisibleConfig) (P₁ P₂ : PlaneIsometry) (_ : K.pos₁ ≠ K.source)
        (_ : ∀ s ∈ Set.Ico 0 t₀, (dsTrajs K P₁ P₂).1 s ≠ (dsTrajs K P₁ P₂).2.1 s),
        ∀ s ∈ Set.Icc 0 t₀,
          P₁.symm ((dsTrajs K P₁ P₂).1 s - K.source) =
            if K.pos₂ = K.source then
              P₁.symm (dsSearchTraj K.pos₁ K.source P₁ K.speed₁ s - K.source)
            else segTraj (P₁.symm (K.pos₁ - K.source)) 0 0
              (dist K.pos₁ K.source / K.speed₁) s := by
      intro K P₁ P₂ hKp₁ hnoK s hs
      unfold dsTrajs at hnoK ⊢
      simp only [hKp₁, ↓reduceIte] at hnoK ⊢
      by_cases h2 : K.pos₂ = K.source
      · simp only [h2, ↓reduceIte] at hnoK ⊢
        have hno' : ∀ r ∈ Set.Ico 0 t₀,
            (dsRelayTrajs (invSwap K) P₂ P₁).1 r ≠ (dsRelayTrajs (invSwap K) P₂ P₁).2.1 r :=
          fun r hr h ↦ hnoK r hr h.symm
        rw [(dsRelayTrajs_eq_before_hit (invSwap K) P₂ P₁ hKp₁ hno' s hs).2.1]
        dsimp only [invSwap]
      · simp only [h2, ↓reduceIte]
        exact symm_segTraj_to_source P₁ K.pos₁ K.source _ s
    have hL := hpre C O₁ O₂ hp₁ hnoC t ht
    have hR := hpre C' O₁' O₂' hp₁' hnoC' t ht
    rw [hL, hR, dsSearchTraj_local, dsSearchTraj_local, hq₁, hd₁, hv₁]
    rcases le_or_gt t (dist C'.pos₁ C'.source / C'.speed₁) with hle | hgt
    · have hnorm' : ‖O₁'.symm (C'.pos₁ - C'.source)‖ = dist C'.pos₁ C'.source := by
        simp [dist_eq_norm, -map_sub]
      have hle' : t ≤ ‖O₁'.symm (C'.pos₁ - C'.source)‖ / C'.speed₁ := by rwa [hnorm']
      rw [dsSearchLocal_of_le hle', hnorm']
      split_ifs <;> rfl
    · have ht_pos : 0 < dist C'.pos₁ C'.source / C'.speed₁ :=
        div_pos (dist_pos.mpr hp₁') C'.speed₁_pos
      have ht₁_mem : dist C'.pos₁ C'.source / C'.speed₁ ∈ Set.Ico 0 t₀ :=
        ⟨ht_pos.le, lt_of_lt_of_le hgt ht.2⟩
      have htraj₁_at : (dsTrajs C O₁ O₂).1 (dist C'.pos₁ C'.source / C'.speed₁) = C.source := by
        have hloc := hpre C O₁ O₂ hp₁ hnoC (dist C'.pos₁ C'.source / C'.speed₁)
          ⟨ht₁_mem.1, ht₁_mem.2.le⟩
        have hnorm : ‖O₁.symm (C.pos₁ - C.source)‖ = dist C.pos₁ C.source := by
          simp [dist_eq_norm, -map_sub]
        rw [dsSearchTraj_local] at hloc
        have h0 : segTraj (O₁.symm (C.pos₁ - C.source)) 0 0 (dist C.pos₁ C.source / C.speed₁)
            (dist C.pos₁ C.source / C.speed₁) = 0 :=
          segTraj_right (div_nonneg dist_nonneg C.speed₁_pos.le) fun h0 ↦
            absurd h0.symm (div_pos (dist_pos.mpr hp₁) C.speed₁_pos).ne'
        rw [← ht₁_eq] at hloc ⊢
        rw [dsSearchLocal_of_le (by rw [hnorm]), hnorm] at hloc
        have hzero : O₁.symm ((dsTrajs C O₁ O₂).1 (dist C.pos₁ C.source / C.speed₁) -
            C.source) = 0 := by
          rw [hloc]; by_cases h2 : C.pos₂ = C.source <;> simp only [h2, ↓reduceIte] <;>
            exact h0
        exact sub_eq_zero.mp (O₁.symm.injective (by simpa using hzero))
      have hbomb_at : ∀ (K : InvisibleConfig) (P₁ P₂ : PlaneIsometry)
          (_ : K.pos₁ ≠ K.source)
          (_ : dist K.pos₁ K.source / K.speed₁ < t₀)
          (_ : ∀ s ∈ Set.Ico 0 t₀, (dsTrajs K P₁ P₂).1 s ≠ (dsTrajs K P₁ P₂).2.1 s),
          (dsTrajs K P₁ P₂).2.2 (dist K.pos₁ K.source / K.speed₁) = K.source ↔
            K.pos₂ ≠ K.source := by
        intro K P₁ P₂ hKp₁ hlt0 hnoK
        unfold dsTrajs at hnoK ⊢
        simp only [hKp₁, ↓reduceIte] at hnoK ⊢
        by_cases h2 : K.pos₂ = K.source
        · simp only [h2, ↓reduceIte, ne_eq, not_true_eq_false, iff_false] at hnoK ⊢
          have hno' : ∀ r ∈ Set.Ico 0 t₀,
              (dsRelayTrajs (invSwap K) P₂ P₁).1 r ≠ (dsRelayTrajs (invSwap K) P₂ P₁).2.1 r :=
            fun r hr h ↦ hnoK r hr h.symm
          have hposK : 0 < dist K.pos₁ K.source / K.speed₁ :=
            div_pos (dist_pos.mpr hKp₁) K.speed₁_pos
          rw [(dsRelayTrajs_eq_before_hit (invSwap K) P₂ P₁ hKp₁ hno'
            (dist K.pos₁ K.source / K.speed₁) ⟨hposK.le, hlt0.le⟩).2.2]
          intro heq
          have hnorm := congrArg (fun x ↦ ‖x - K.source‖) heq
          simp only [invSwap, add_sub_cancel_left, sub_self, norm_zero, norm_smul,
            P₂.norm_map, norm_eastVec, mul_one, Real.norm_eq_abs,
            abs_of_pos (mul_pos (dyadicSpeed_pos K.speed₂) hposK)] at hnorm
          linarith [mul_pos (dyadicSpeed_pos K.speed₂) hposK]
        · simp only [h2, ↓reduceIte, ne_eq, not_false_eq_true]
      have hbC := hbomb_at C O₁ O₂ hp₁ (by rw [ht₁_eq]; exact ht₁_mem.2) hnoC
      have hbC' := hbomb_at C' O₁' O₂' hp₁' ht₁_mem.2 hnoC'
      have ho := hobs (dist C'.pos₁ C'.source / C'.speed₁) ht₁_mem (Or.inl htraj₁_at)
      rw [ht₁_eq] at hbC
      have hiff2 : C.pos₂ = C.source ↔ C'.pos₂ = C'.source := by tauto
      by_cases h2 : C.pos₂ = C.source
      · simp only [h2, hiff2.mp h2, ↓reduceIte]
      · simp only [h2, mt hiff2.mpr h2, ↓reduceIte]

/-- Radius-independent `NoAxis / InvisibleBoundary` algorithm on
`Dom I := I.pos₁ = I.source ∨ I.pos₂ = I.source` achieving constant competitive ratio `32` for ALL
`D > 0` (without any lower bound on `D`). -/
public noncomputable def discretizedSpiralInvisibleAlg :
    NoAxisInvisibleAlg (fun I ↦ I.pos₁ = I.source ∨ I.pos₂ = I.source) where
  traj₁ := fun C O₁ O₂ ↦ (dsTrajs C O₁ O₂).1
  traj₂ := fun C O₁ O₂ ↦ (dsTrajs C O₁ O₂).2.1
  bomb := fun C O₁ O₂ ↦ (dsTrajs C O₁ O₂).2.2
  deliveryTime := fun I _ O₁ O₂ ↦ dsDeliveryTime I O₁ O₂
  valid := fun I hI O₁ O₂ ↦ by
    classical
    unfold dsTrajs dsDeliveryTime
    simp only [Instance.toInvisible_source, Instance.toInvisible_pos₁, Instance.toInvisible_pos₂,
      Instance.toInvisible_speed₁, Instance.toInvisible_speed₂]
    by_cases h1 : I.pos₁ = I.source
    · by_cases h2 : I.pos₂ = I.source
      · simp only [h1, h2, ↓reduceIte]
        have hmk : ∀ (J : Instance) (P₁ : PlaneIsometry),
            J.pos₁ = J.source → J.pos₂ = J.source →
            ∃ S : DeliverySchedule J,
              S.time = J.radius / J.speed₁ ∧
              S.traj₁ = (fun t ↦ J.source + (J.speed₁ * t) • P₁ eastVec) ∧
              S.traj₂ = (fun _ ↦ J.source) ∧
              S.bomb = (fun t ↦ J.source + (J.speed₁ * t) • P₁ eastVec) := fun J P₁ hj1 hj2 ↦ by
          have hu_norm : ‖P₁ eastVec‖ = 1 := by rw [P₁.norm_map, norm_eastVec]
          have htr1_lip : ∀ t t' : ℝ,
              dist (J.source + (J.speed₁ * t) • P₁ eastVec)
                (J.source + (J.speed₁ * t') • P₁ eastVec) ≤ J.speed₁ * |t - t'| := fun t t' ↦ by
            rw [dist_ray_points J.source (P₁ eastVec) hu_norm]
            have : J.speed₁ * t - J.speed₁ * t' = J.speed₁ * (t - t') := by ring
            rw [this, abs_mul, abs_of_pos J.speed₁_pos]
          refine ⟨{
            time := J.radius / J.speed₁
            time_nonneg := div_nonneg J.radius_pos.le J.speed₁_pos.le
            traj₁ := fun t ↦ J.source + (J.speed₁ * t) • P₁ eastVec
            traj₂ := fun _ ↦ J.source
            bomb := fun t ↦ J.source + (J.speed₁ * t) • P₁ eastVec
            traj₁_zero := by simp [hj1]
            traj₂_zero := hj2.symm
            bomb_zero := by simp
            delivered := by
              rw [mul_div_cancel₀ _ J.speed₁_pos.ne', dist_eq_norm, add_sub_cancel_left,
                norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos J.radius_pos]
            traj₁_lip := fun t _ t' _ ↦ htr1_lip t t'
            traj₂_lip := fun _ _ _ _ ↦ by
              rw [dist_self]; exact mul_nonneg J.speed₂_pos.le (abs_nonneg _)
            bomb_lip_max := fun t _ t' _ ↦
              (htr1_lip t t').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
            bomb_lip₁_of_no_r₂ := fun a b _ hab _ _ ↦ by
              simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using htr1_lip a b
            bomb_lip₂_of_no_r₁ := fun a b _ hab _ hno ↦ by
              rcases eq_or_lt_of_le hab with rfl | hlt
              · simp
              · exact absurd rfl (hno ((a + b) / 2) ⟨by linarith, by linarith⟩)
            bomb_const_of_no_robot := fun a c _ hac _ hno ↦ by
              rcases eq_or_lt_of_le hac with rfl | hlt
              · rfl
              · exact absurd rfl (hno ((a + c) / 2) ⟨by linarith, by linarith⟩).1 },
            rfl, rfl, rfl, rfl⟩
        by_cases h12 : I.speed₂ ≤ I.speed₁
        · simp only [h12, ↓reduceIte, max_eq_left h12]
          exact hmk I O₁ h1 h2
        · simp only [h12, ↓reduceIte, max_eq_right (le_of_not_ge h12)]
          obtain ⟨S, htime, ht1, ht2, hb⟩ := hmk I.swap O₂ h2 h1
          exact ⟨S.swap, by rw [DeliverySchedule.swap_time, htime]; rfl,
            by rw [DeliverySchedule.swap_traj₁, ht2]; rfl,
            by rw [DeliverySchedule.swap_traj₂, ht1]; rfl,
            by rw [DeliverySchedule.swap_bomb, hb]; rfl⟩
      · simp only [h1, h2, ↓reduceIte]
        exact dsRelayTrajs_valid I O₁ O₂ h1 h2
    · have h2 : I.pos₂ = I.source := hI.resolve_left h1
      simp only [h1, h2, ↓reduceIte]
      obtain ⟨S, htime, ht1, ht2, hb⟩ := dsRelayTrajs_valid I.swap O₂ O₁ h2 h1
      refine ⟨S.swap, by rw [DeliverySchedule.swap_time, htime],
        by rw [DeliverySchedule.swap_traj₁, ht2]; rfl,
        by rw [DeliverySchedule.swap_traj₂, ht1]; rfl,
        by rw [DeliverySchedule.swap_bomb, hb]; rfl⟩
  frame_equivariant := fun C O₁ O₂ Q S' t _ ↦ by
    classical
    have hiff1 : S' + Q (C.pos₁ - C.source) = S' ↔ C.pos₁ = C.source := by
      constructor
      · intro h
        have h0 : Q (C.pos₁ - C.source) = 0 := by simpa using congrArg (· - S') h
        exact sub_eq_zero.mp (Q.injective (by simpa using h0))
      · intro h; simp [h]
    have hiff2 : S' + Q (C.pos₂ - C.source) = S' ↔ C.pos₂ = C.source := by
      constructor
      · intro h
        have h0 : Q (C.pos₂ - C.source) = 0 := by simpa using congrArg (· - S') h
        exact sub_eq_zero.mp (Q.injective (by simpa using h0))
      · intro h; simp [h]
    have hd₁ : dist (S' + Q (C.pos₁ - C.source)) S' = dist C.pos₁ C.source := by
      simp [dist_eq_norm, -map_sub]
    have hd₂ : dist (S' + Q (C.pos₂ - C.source)) S' = dist C.pos₂ C.source := by
      simp [dist_eq_norm, -map_sub]
    unfold dsTrajs
    by_cases h1 : C.pos₁ = C.source
    · by_cases h2 : C.pos₂ = C.source
      · have h1' : (C.transform S' Q).pos₁ = (C.transform S' Q).source := hiff1.mpr h1
        have h2' : (C.transform S' Q).pos₂ = (C.transform S' Q).source := hiff2.mpr h2
        simp only [h1, h2, h1', h2', ↓reduceIte]
        simp only [InvisibleConfig.transform_source, InvisibleConfig.transform_speed₁,
          InvisibleConfig.transform_speed₂]
        by_cases h12 : C.speed₂ ≤ C.speed₁ <;> simp [h12, map_smul]
      · have h1' : (C.transform S' Q).pos₁ = (C.transform S' Q).source := hiff1.mpr h1
        have h2' : (C.transform S' Q).pos₂ ≠ (C.transform S' Q).source := mt hiff2.mp h2
        simp only [h1, h2, h1', h2', ↓reduceIte]
        exact dsRelayTrajs_transform C O₁ O₂ Q S' t
    · by_cases h2 : C.pos₂ = C.source
      · have h1' : (C.transform S' Q).pos₁ ≠ (C.transform S' Q).source := mt hiff1.mp h1
        have h2' : (C.transform S' Q).pos₂ = (C.transform S' Q).source := hiff2.mpr h2
        simp only [h1, h2, h1', h2', ↓reduceIte]
        have htr := dsRelayTrajs_transform (invSwap C) O₂ O₁ Q S' t
        exact ⟨htr.2.1, htr.1, htr.2.2⟩
      · have h1' : (C.transform S' Q).pos₁ ≠ (C.transform S' Q).source := mt hiff1.mp h1
        have h2' : (C.transform S' Q).pos₂ ≠ (C.transform S' Q).source := mt hiff2.mp h2
        simp only [h1, h2, h1', h2', ↓reduceIte]
        simp only [InvisibleConfig.transform_source, InvisibleConfig.transform_pos₁,
          InvisibleConfig.transform_pos₂, InvisibleConfig.transform_speed₁,
          InvisibleConfig.transform_speed₂]
        rw [hd₁, hd₂]
        have hs1 := segTraj_transform Q C.pos₁ C.source C.source S' 0
          (dist C.pos₁ C.source / C.speed₁) t
        have hs2 := segTraj_transform Q C.pos₂ C.source C.source S' 0
          (dist C.pos₂ C.source / C.speed₂) t
        simp only [sub_self, map_zero, add_zero] at hs1 hs2
        exact ⟨hs1, hs2, by simp⟩
  local_causal₁ := dsTrajs_local_causal₁
  local_causal₂ := fun C C' O₁ O₂ O₁' O₂' hv₂ hq₂ t₀ ht₀ hnoC hnoC' hobs t ht ↦ by
    by_cases hboth : (C.pos₁ = C.source ∧ C.pos₂ = C.source) ∨
        (C'.pos₁ = C'.source ∧ C'.pos₂ = C'.source)
    · have ht₀_zero : t₀ = 0 := by
        rcases eq_or_lt_of_le ht₀ with h0 | hpos
        · exact h0.symm
        · exfalso
          rcases hboth with ⟨h1, h2⟩ | ⟨h1', h2'⟩
          · have hz := dsTrajs_zero C O₁ O₂
            exact hnoC 0 ⟨le_rfl, hpos⟩ (by rw [hz.1, hz.2, h1, h2])
          · have hz := dsTrajs_zero C' O₁' O₂'
            exact hnoC' 0 ⟨le_rfl, hpos⟩ (by rw [hz.1, hz.2, h1', h2'])
      have ht0 : t = 0 := le_antisymm (ht.2.trans ht₀_zero.le) ht.1
      rw [ht0, (dsTrajs_zero C O₁ O₂).2, (dsTrajs_zero C' O₁' O₂').2, hq₂]
    · push Not at hboth
      have hS := dsTrajs_swap C O₁ O₂ (fun h ↦ hboth.1 h.1 h.2)
      have hS' := dsTrajs_swap C' O₁' O₂' (fun h ↦ hboth.2 h.1 h.2)
      have hres := dsTrajs_local_causal₁ (invSwap C) (invSwap C') O₂ O₁ O₂' O₁' hv₂ hq₂ t₀ ht₀
        (fun s hs ↦ by rw [hS.1, hS.2.1]; exact hnoC s hs)
        (fun s hs ↦ by rw [hS'.1, hS'.2.1]; exact hnoC' s hs)
        (fun s hs hor ↦ by
          rw [hS.1, hS'.1] at hor
          rw [hS.2.2, hS'.2.2]
          exact hobs s hs hor)
        t ht
      rwa [hS.1, hS'.1] at hres

/-! ### Competitive ratio `≤ 32` and refutation of Lemma 4.4 -/

private lemma dsRelayTime_le_32_opt (I : Instance) (O₁ O₂ : PlaneIsometry)
    (hp₁ : I.pos₁ = I.source) (hp₂ : I.pos₂ ≠ I.source) :
    dsRelayTime I O₁ O₂ ≤ 32 * offlineOptTime I := by
  have hd₁ : I.dist₁ = 0 := by simp [Instance.dist₁_eq_dist, hp₁]
  have hd₂_pos : 0 < I.dist₂ := dist_pos.mpr hp₂
  have hsolo : dsRelayTime I O₁ O₂ ≤ 2 * (I.radius / I.speed₁) := by
    have h1 := dsRelayTime_le_solo I O₁ O₂
    have h2 := lt_two_mul_dyadicSpeed I.speed₁_pos
    have h3 : I.radius / dyadicSpeed I.speed₁ ≤ 2 * (I.radius / I.speed₁) := by
      have h4 : 2 * (I.radius / I.speed₁) = I.radius / (I.speed₁ / 2) := by ring
      rw [h4]
      exact div_le_div_of_nonneg_left I.radius_pos.le (div_pos I.speed₁_pos two_pos) (by linarith)
    exact h1.trans h3
  by_cases h12 : I.speed₁ ≤ I.speed₂
  · by_cases h16 : 16 * dyadicSpeed I.speed₁ ≤ I.speed₂
    · -- Fast robot catches slow robot on exact dyadic spiral epoch `m` before `4 * d₂ / v₂`.
      obtain ⟨m, hm⟩ := exists_dsSpeed_eq h16
      set t_arr := I.dist₂ / I.speed₂
      have ht_pos : 0 < t_arr := div_pos hd₂_pos I.speed₂_pos
      have hTm_pos : 0 < dsStart I.speed₂ t_arr m := dsStart_pos I.speed₂_pos ht_pos m
      obtain ⟨t_c, htc_mem, htc_eq⟩ := exists_spiral_collision (φ₀ := 0)
        (dsSpeed_pos I.speed₂ m) (dsSpeed_lt I.speed₂_pos m) hTm_pos O₁ O₂
      have htc_le_end : t_c ≤ dsEnd I.speed₂ t_arr m := by
        rw [dsEnd_eq]; exact htc_mem.2
      have htc_le_end' : t_c ≤ dsEnd I.speed₂ (dist I.pos₂ I.source / I.speed₂) m := htc_le_end
      have htc_nn : 0 ≤ t_c := hTm_pos.le.trans htc_mem.1
      have htc_ep : t_c ∈ Set.Icc (dsStart I.speed₂ t_arr m) (dsStart I.speed₂ t_arr (m + 1)) :=
        ⟨htc_mem.1, htc_le_end.trans (dsEnd_lt_dsStart_succ I.speed₂_pos ht_pos m).le⟩
      have htc_eq' :
          O₂ (spiralTraj (dsSpeed I.speed₂ m) I.speed₂ 0
            (dsStart I.speed₂ (dist I.pos₂ I.source / I.speed₂) m) 0 t_c) =
            O₁ ((dsSpeed I.speed₂ m * (t_c - 0)) • eastVec) := htc_eq
      have hcol : I.source + (dyadicSpeed I.speed₁ * t_c) • O₁ eastVec =
          dsSearchTraj I.pos₂ I.source O₂ I.speed₂ t_c := by
        rw [dsSearchTraj_on_epoch I.speed₂_pos hp₂ htc_ep,
          ite_eq_left_iff.mpr fun h ↦ absurd htc_le_end' h, htc_eq', hm,
          sub_zero, map_smul]
      have htc_lt : t_c < 4 * t_arr :=
        lt_trans (lt_of_le_of_lt htc_le_end (dsEnd_lt_dsStart_succ I.speed₂_pos ht_pos m))
          (dsStart_lt_four_mul I.speed₂_pos ht_pos (m + 1))
      have hcatch : dsRelayTime I O₁ O₂ ≤ 4 * (I.dist₂ / I.speed₂) + I.radius / I.speed₂ := by
        have h1 := dsRelayTime_le_of_hit I O₁ O₂ hp₂ htc_nn hcol
        rw [max_eq_right h12] at h1
        linarith
      rw [offlineOptTime_of_le h12, hd₁]
      by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * 0
      · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar, zero_add]
        linarith [div_pos I.radius_pos I.speed₁_pos]
      · rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
          (by simp [div_nonneg hd₂_pos.le I.speed₂_pos.le]) (le_of_not_ge hfar),
          coopTime_zero I.dist₂ I.speed₁ I.speed₂ I.radius I.speed₂_pos.ne'
            (by linarith [I.speed₁_pos, I.speed₂_pos])]
        have h8 : 8 * I.speed₁ < I.speed₂ := by
          have := lt_two_mul_dyadicSpeed I.speed₁_pos; linarith
        have hcoef : (1 / 2 : ℝ) * (I.dist₂ / I.speed₂) ≤
            I.dist₂ * (I.speed₂ - I.speed₁) / (I.speed₂ * (I.speed₁ + I.speed₂)) := by
          have hden : 0 < I.speed₂ * (I.speed₁ + I.speed₂) :=
            mul_pos I.speed₂_pos (by linarith [I.speed₁_pos, I.speed₂_pos])
          have h1 : (1 / 2 : ℝ) * (I.dist₂ / I.speed₂) =
              I.dist₂ * ((I.speed₁ + I.speed₂) / 2) / (I.speed₂ * (I.speed₁ + I.speed₂)) := by
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
            field_simp
          rw [h1]
          exact div_le_div_of_nonneg_right (by nlinarith) hden.le
        linarith [div_pos I.radius_pos I.speed₂_pos, div_pos hd₂_pos I.speed₂_pos]
    · -- `v₂ < 16 * dyadicSpeed v₁ ≤ 16 * v₁`, so solo delivery is `≤ 32 * D / v₂ ≤ 32 * T_opt`.
      have hv₂_lt : I.speed₂ < 16 * I.speed₁ := by
        have := dyadicSpeed_le I.speed₁_pos; linarith [lt_of_not_ge h16]
      have hopt_ge : I.radius / I.speed₂ ≤ offlineOptTime I := by
        rw [offlineOptTime_of_le h12]
        exact radius_div_speed₂_le_optTimeOrdered I.dist₁_nonneg I.dist₂_nonneg
          I.speed₁_pos I.speed₂_pos h12 I.radius_pos
      have h1 : 2 * (I.radius / I.speed₁) ≤ 32 * (I.radius / I.speed₂) := by
        have hL : 2 * (I.radius / I.speed₁) = 32 * (I.radius / (16 * I.speed₁)) := by ring
        rw [hL]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left I.radius_pos.le I.speed₂_pos hv₂_lt.le) (by norm_num)
      linarith
  · -- `v₂ < v₁`: robot 1 is faster and starts at `S`, so `T_opt = D / v₁`.
    have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h12
    have hopt : offlineOptTime I = I.radius / I.speed₁ := by
      rw [← offlineOptTime_swap I, offlineOptTime_of_le h21]
      simp only [Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_radius,
        Instance.swap_speed₁, Instance.swap_speed₂]
      simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist]
      rw [show dist I.pos₁ I.source = 0 from hd₁,
        optTimeOrdered_eq_second I.speed₂_pos I.speed₁_pos h21 I.radius_pos
          (by rw [zero_div]; exact div_nonneg dist_nonneg I.speed₂_pos.le), zero_add]
    rw [hopt]
    linarith [div_pos I.radius_pos I.speed₁_pos]

/-- `discretizedSpiralInvisibleAlg` achieves constant competitive ratio `32` across ALL instances
with `I.pos₁ = I.source ∨ I.pos₂ = I.source`, ALL critical distances `D > 0` (no lower bound), and
ALL disoriented local frames `O₁, O₂ : O(2)`. -/
public theorem discretizedSpiralInvisibleAlg_competitive :
    discretizedSpiralInvisibleAlg.HasCompetitiveRatio 32 := by
  classical
  intro I hI O₁ O₂
  change dsDeliveryTime I O₁ O₂ ≤ 32 * offlineOptTime I
  unfold dsDeliveryTime
  by_cases h1 : I.pos₁ = I.source
  · by_cases h2 : I.pos₂ = I.source
    · simp only [h1, h2, ↓reduceIte]
      have hopt : offlineOptTime I = I.radius / max I.speed₁ I.speed₂ := by
        by_cases h12 : I.speed₁ ≤ I.speed₂
        · rw [offlineOptTime_of_le h12, max_eq_right h12,
            show I.dist₁ = 0 by simp [Instance.dist₁_eq_dist, h1],
            show I.dist₂ = 0 by simp [Instance.dist₂_eq_dist, h2],
            optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos (by simp),
            zero_add]
        · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h12
          rw [← offlineOptTime_swap I, offlineOptTime_of_le h21, max_eq_left h21]
          simp only [Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_radius,
            Instance.swap_speed₁, Instance.swap_speed₂]
          simp only [Instance.dist₁_eq_dist, Instance.dist₂_eq_dist]
          rw [show dist I.pos₁ I.source = 0 by simp [h1],
            show dist I.pos₂ I.source = 0 by simp [h2],
            optTimeOrdered_eq_second I.speed₂_pos I.speed₁_pos h21 I.radius_pos (by simp),
            zero_add]
      rw [hopt]
      linarith [div_pos I.radius_pos (lt_of_lt_of_le I.speed₁_pos (le_max_left I.speed₁ I.speed₂))]
    · simp only [h1, h2, ↓reduceIte]
      exact dsRelayTime_le_32_opt I O₁ O₂ h1 h2
  · have h2 : I.pos₂ = I.source := hI.resolve_left h1
    simp only [h1, h2, ↓reduceIte]
    rw [← offlineOptTime_swap I]
    exact dsRelayTime_le_32_opt I.swap O₂ O₁ h2 h1

/-- **Refutation of Lemma 4.4 (`lm:need_lower_bound_D`, `main.tex:720-739`)**:
There exists a valid `NoAxis / InvisibleBoundary` algorithm (`discretizedSpiralInvisibleAlg`) on
the exact domain `I.pos₁ = I.source ∨ I.pos₂ = I.source` (with no lower bound on `D = I.radius`)
that achieves a constant competitive ratio (`c = 32`) across all `D > 0` and all disoriented
frames `O₁, O₂ : O(2)`. Moreover, this domain is non-trivially inhabited for arbitrarily small
critical distances `D < ε` with distinct speeds and an off-source faster robot. -/
public theorem refute_lemma_need_lower_bound_D :
    (∃ (A : NoAxisInvisibleAlg (fun I ↦ I.pos₁ = I.source ∨ I.pos₂ = I.source)) (c : ℝ),
      0 < c ∧ A.HasCompetitiveRatio c) ∧
    (∀ ε > 0, ∃ I : Instance,
      (I.pos₁ = I.source ∨ I.pos₂ = I.source) ∧ I.radius < ε ∧
      I.pos₂ ≠ I.source ∧ I.speed₁ < I.speed₂) := by
  refine ⟨⟨discretizedSpiralInvisibleAlg, 32, by norm_num,
    discretizedSpiralInvisibleAlg_competitive⟩, fun ε hε ↦ ?_⟩
  refine ⟨{
    source := 0
    radius := ε / 2
    radius_pos := by linarith
    pos₁ := 0
    pos₂ := eastVec
    speed₁ := 1
    speed₂ := 20
    speed₁_pos := zero_lt_one
    speed₂_pos := by norm_num }, Or.inl rfl, by linarith, ?_, by norm_num⟩
  intro h
  have := congrArg norm h
  simp [norm_eastVec] at this

end Papers.arxiv_2210_04080
end
