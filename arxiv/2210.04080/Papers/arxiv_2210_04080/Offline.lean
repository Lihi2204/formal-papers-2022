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

public import Papers.arxiv_2210_04080.Defs

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Optimal Offline Algorithm (Section 2, Algorithm 1 and Theorem 2.1)

This module formalizes Section 2 of Coleman, Kranakis, Krizanc, and Morales-Ponce,
*Delivery to Safety with Two Cooperating Robots* (`arXiv:2210.04080`, `main.tex:179-240`).

## Main definitions

- `unitDir`: unit direction vector from `S` toward a point `p` (defaulting to `eastVec` if `p = S`).
- `offlineAlgSchedule`: explicit continuous `v`-Lipschitz realization of Algorithm 1
  (`alg:offline`, `main.tex:184-196`) for any Bomb Squad instance `I`.

## Main results

- `theorem_offline_lower`: every valid continuous-time delivery schedule `S : DeliverySchedule I`
  satisfies `offlineOptTime I ≤ S.time`.
- `theorem_offline_upper`: `(offlineAlgSchedule I).time = offlineOptTime I`.
- `theorem_offline`: Theorem 2.1 (`thm:offline`, `main.tex:199-209`), establishing optimality of
  Algorithm 1 with exact minimum delivery time matching Equation (1).
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Offline lower bound over all continuous delivery schedules -/

/-- The closed contact set `{ t ∈ [a, b] | f t = g t }` of two continuous planar trajectories
is closed. -/
public lemma isClosed_eq_on_Icc {f g : ℝ → Plane} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    IsClosed { t ∈ Set.Icc a b | f t = g t } := by
  have hsub : ContinuousOn (fun t ↦ dist (f t) (g t)) (Set.Icc a b) :=
    continuous_dist.comp_continuousOn (hf.prodMk hg)
  have hpre : { t ∈ Set.Icc a b | f t = g t } =
      Set.Icc a b ∩ (fun t ↦ dist (f t) (g t)) ⁻¹' {0} := by
    ext t
    simp [dist_eq_zero]
  rw [hpre]
  exact hsub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

/-- Given `a < b` and `c < b`, there is a point `m ∈ (a, b)` strictly greater than `c`. -/
public lemma exists_mem_Ioo_gt {a b c : ℝ} (hab : a < b) (hcb : c < b) :
    ∃ m ∈ Set.Ioo a b, c < m := by
  have hmax : max a c < b := max_lt hab hcb
  refine ⟨(max a c + b) / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith [le_max_left a c]
  · linarith
  · linarith [le_max_right a c]

private lemma offline_lower_ordered {I : Instance} (h12 : I.speed₁ ≤ I.speed₂)
    (S : DeliverySchedule I) :
    optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius ≤ S.time := by
  have hv₁ := I.speed₁_pos
  have hv₂ := I.speed₂_pos
  have hv12 : 0 < I.speed₁ + I.speed₂ := by linarith
  let S₂ : Set ℝ := { t ∈ Set.Icc 0 S.time | S.traj₂ t = S.bomb t }
  have hS₂_closed : IsClosed S₂ :=
    isClosed_eq_on_Icc S.traj₂_continuousOn S.bomb_continuousOn
  by_cases hS₂_empty : S₂ = ∅
  · -- Case 1: Robot 2 never touches the bomb on `[0, S.time]`.
    have hno₂ : ∀ t ∈ Set.Icc 0 S.time, S.traj₂ t ≠ S.bomb t := by
      intro t ht heq
      have : t ∈ S₂ := ⟨ht, heq⟩
      rw [hS₂_empty] at this
      exact this
    let S₁ : Set ℝ := { t ∈ Set.Icc 0 S.time | S.traj₁ t = S.bomb t }
    have hS₁_closed : IsClosed S₁ :=
      isClosed_eq_on_Icc S.traj₁_continuousOn S.bomb_continuousOn
    have hS₁_nonempty : S₁.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hno₁ : ∀ t ∈ Set.Ioo 0 S.time, S.traj₁ t ≠ S.bomb t ∧ S.traj₂ t ≠ S.bomb t := by
        intro t ht
        refine ⟨fun heq ↦ ?_, hno₂ t ⟨ht.1.le, ht.2.le⟩⟩
        have : t ∈ S₁ := ⟨⟨ht.1.le, ht.2.le⟩, heq⟩
        rw [hempty] at this
        exact this
      have hconst := S.bomb_const_of_no_robot 0 S.time le_rfl S.time_nonneg le_rfl hno₁
      have hdel := S.delivered
      rw [← hconst, S.bomb_zero, dist_self] at hdel
      linarith [I.radius_pos]
    have hS₁_bdd : BddBelow S₁ := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf S₁
    have ht₀_mem : t₀ ∈ S₁ := hS₁_closed.csInf_mem hS₁_nonempty hS₁_bdd
    have hbomb_t₀ : S.bomb t₀ = I.source := by
      have hconst := S.bomb_const_of_no_robot 0 t₀ le_rfl ht₀_mem.1.1 ht₀_mem.1.2 fun t ht ↦ by
        refine ⟨fun heq ↦ ?_, hno₂ t ⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩⟩
        have hle : t₀ ≤ t := csInf_le hS₁_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩, heq⟩
        linarith [ht.2]
      rw [← hconst, S.bomb_zero]
    have hleg₁ : I.dist₁ ≤ I.speed₁ * t₀ := by
      have h1 := S.traj₁_lip 0 ⟨le_rfl, S.time_nonneg⟩ t₀ ht₀_mem.1
      rw [S.traj₁_zero, ht₀_mem.2, hbomb_t₀, abs_of_nonpos (by linarith [ht₀_mem.1.1])] at h1
      simpa [Instance.dist₁_eq_dist] using h1
    have hleg₂ : I.radius ≤ I.speed₁ * (S.time - t₀) := by
      have h2 := S.bomb_lip₁_of_no_r₂ t₀ S.time ht₀_mem.1.1 ht₀_mem.1.2 le_rfl fun t ht ↦
        hno₂ t ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩
      rw [hbomb_t₀, dist_comm] at h2
      exact S.delivered.trans h2
    have hsum : (I.dist₁ + I.radius) / I.speed₁ ≤ S.time := by
      rw [div_le_iff₀ hv₁]
      nlinarith
    exact (optTimeOrdered_le_first _ _ _ _ _).trans hsum
  · -- Case 2: Robot 2 touches the bomb at least once; let `t* = sInf S₂`.
    have hS₂_nonempty : S₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hS₂_empty
    have hS₂_bdd : BddBelow S₂ := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_star : ℝ := sInf S₂
    have ht_star_mem : t_star ∈ S₂ := hS₂_closed.csInf_mem hS₂_nonempty hS₂_bdd
    have hno₂_before : ∀ t ∈ Set.Ioo 0 t_star, S.traj₂ t ≠ S.bomb t := by
      intro t ht heq
      have hle : t_star ≤ t := csInf_le hS₂_bdd ⟨⟨ht.1.le, ht.2.le.trans ht_star_mem.1.2⟩, heq⟩
      linarith [ht.2]
    let M : Plane := S.bomb t_star
    let s : ℝ := dist M I.source
    -- Bound 1: Robot 2 moves from `I.pos₂` to `M` in time `t_star`.
    have hr₂_to_M : I.dist₂ - s ≤ I.speed₂ * t_star := by
      have hlip := S.traj₂_lip 0 ⟨le_rfl, S.time_nonneg⟩ t_star ht_star_mem.1
      rw [S.traj₂_zero, ht_star_mem.2, abs_of_nonpos (by linarith [ht_star_mem.1.1])] at hlip
      have htri : I.dist₂ ≤ dist I.pos₂ M + s := dist_triangle I.pos₂ M I.source
      linarith
    -- Bound 2: Bomb moves from `M` to boundary in time `S.time - t_star` at speed `≤ v₂`.
    have hM_to_del : I.radius - s ≤ I.speed₂ * (S.time - t_star) := by
      have hlip := S.bomb_lip_max t_star ht_star_mem.1 S.time ⟨S.time_nonneg, le_rfl⟩
      rw [max_eq_right h12, abs_of_nonpos (by linarith [ht_star_mem.1.2])] at hlip
      have htri : dist (S.bomb S.time) I.source ≤ dist (S.bomb S.time) M + s :=
        dist_triangle (S.bomb S.time) M I.source
      rw [dist_comm (S.bomb S.time) M] at htri
      linarith [S.delivered]
    -- Consider whether robot 1 touched the bomb on `[0, t_star]`.
    let S₁' : Set ℝ := { t ∈ Set.Icc 0 t_star | S.traj₁ t = S.bomb t }
    have hS₁'_closed : IsClosed S₁' :=
      isClosed_eq_on_Icc (S.traj₁_continuousOn.mono (Set.Icc_subset_Icc_right ht_star_mem.1.2))
        (S.bomb_continuousOn.mono (Set.Icc_subset_Icc_right ht_star_mem.1.2))
    by_cases hS₁'_empty : S₁' = ∅
    · -- Subcase 2a: Robot 1 never touched the bomb on `[0, t_star]`, so `M = I.source` (`s = 0`).
      have hM_eq : M = I.source := by
        have hconst := S.bomb_const_of_no_robot 0 t_star le_rfl ht_star_mem.1.1 ht_star_mem.1.2
          fun t ht ↦ by
            refine ⟨fun heq ↦ ?_, hno₂_before t ht⟩
            have : t ∈ S₁' := ⟨⟨ht.1.le, ht.2.le⟩, heq⟩
            rw [hS₁'_empty] at this
            exact this
        exact hconst.symm.trans S.bomb_zero
      have hs0 : s = 0 := by simp [s, hM_eq]
      have hsum : (I.dist₂ + I.radius) / I.speed₂ ≤ S.time := by
        rw [div_le_iff₀ hv₂]
        linarith
      exact (optTimeOrdered_le_second _ _ _ _ _).trans hsum
    · -- Subcase 2b: Robot 1 touched the bomb at `t₀ = sInf S₁' ∈ [0, t_star]`.
      have hS₁'_nonempty : S₁'.Nonempty := Set.nonempty_iff_ne_empty.mpr hS₁'_empty
      have hS₁'_bdd : BddBelow S₁' := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₀ : ℝ := sInf S₁'
      have ht₀_mem : t₀ ∈ S₁' := hS₁'_closed.csInf_mem hS₁'_nonempty hS₁'_bdd
      have hbomb_t₀ : S.bomb t₀ = I.source := by
        have hconst := S.bomb_const_of_no_robot 0 t₀ le_rfl ht₀_mem.1.1
          (ht₀_mem.1.2.trans ht_star_mem.1.2) fun t ht ↦ by
            refine ⟨fun heq ↦ ?_, hno₂_before t ⟨ht.1, lt_of_lt_of_le ht.2 ht₀_mem.1.2⟩⟩
            have hle : t₀ ≤ t := csInf_le hS₁'_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩, heq⟩
            linarith [ht.2]
        rw [← hconst, S.bomb_zero]
      have hr₁_to_S : I.dist₁ ≤ I.speed₁ * t₀ := by
        have h1 := S.traj₁_lip 0 ⟨le_rfl, S.time_nonneg⟩ t₀
          ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht_star_mem.1.2⟩
        rw [S.traj₁_zero, ht₀_mem.2, hbomb_t₀, abs_of_nonpos (by linarith [ht₀_mem.1.1])] at h1
        simpa [Instance.dist₁_eq_dist] using h1
      have hS_to_M : s ≤ I.speed₁ * (t_star - t₀) := by
        have h2 := S.bomb_lip₁_of_no_r₂ t₀ t_star ht₀_mem.1.1 ht₀_mem.1.2 ht_star_mem.1.2
          fun t ht ↦ hno₂_before t ⟨lt_of_le_of_lt ht₀_mem.1.1 ht.1, ht.2⟩
        rw [hbomb_t₀, dist_comm] at h2
        exact h2
      have hr₁_total : I.dist₁ + s ≤ I.speed₁ * t_star := by linarith
      have ht_star_lb : (I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂) ≤ t_star := by
        rw [div_le_iff₀ hv12]
        linarith
      have hcoop_le : (I.radius - I.dist₂) / I.speed₂ +
          2 * (I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂) ≤ S.time := by
        have h1 : (I.speed₂ - I.speed₁) * t_star + I.radius + I.dist₁ ≤ I.speed₂ * S.time := by
          nlinarith
        have h2 : (I.speed₂ - I.speed₁) * ((I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂)) ≤
            (I.speed₂ - I.speed₁) * t_star :=
          mul_le_mul_of_nonneg_left ht_star_lb (sub_nonneg.mpr h12)
        have halg : I.speed₂ * ((I.radius - I.dist₂) / I.speed₂ +
            2 * (I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂)) =
            (I.speed₂ - I.speed₁) * ((I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂)) +
              I.radius + I.dist₁ := by
          have hv₂' : I.speed₂ ≠ 0 := hv₂.ne'
          have hv12' : I.speed₁ + I.speed₂ ≠ 0 := hv12.ne'
          field_simp; ring
        have h3 : I.speed₂ * ((I.radius - I.dist₂) / I.speed₂ +
            2 * (I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂)) ≤ I.speed₂ * S.time := by
          linarith
        exact le_of_mul_le_mul_left h3 hv₂
      exact (optTimeOrdered_le_third _ _ _ _ _).trans hcoop_le

/-- **Theorem 2.1 (Lower Bound, `thm:offline`, `main.tex:199-209`)**:
Every valid continuous delivery schedule `S : DeliverySchedule I` takes time at least
`offlineOptTime I`. -/
public theorem theorem_offline_lower (I : Instance) (S : DeliverySchedule I) :
    offlineOptTime I ≤ S.time := by
  by_cases h : I.speed₁ ≤ I.speed₂
  · rw [offlineOptTime_of_le h]
    exact offline_lower_ordered h S
  · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h
    rw [← offlineOptTime_swap I, offlineOptTime_of_le h21]
    simpa using offline_lower_ordered h21 S.swap

/-! ### Explicit continuous realization of Algorithm 1 (`alg:offline`) -/

/-- Unit direction vector from `S` toward `p`, defaulting to `eastVec` if `p = S`. -/
public noncomputable def unitDir (p S : Plane) : Plane :=
  if p = S then eastVec else (dist p S)⁻¹ • (p - S)

/-- `unitDir p S` always has Euclidean norm `1`. -/
@[simp]
public lemma norm_unitDir (p S : Plane) : ‖unitDir p S‖ = 1 := by
  unfold unitDir
  split_ifs with h
  · exact norm_eastVec
  · have hd : 0 < dist p S := dist_pos.mpr h
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, ← dist_eq_norm,
      inv_mul_cancel₀ hd.ne']

/-- Reconstruction of `p` from `S`, `dist p S`, and `unitDir p S`. -/
public lemma add_dist_smul_unitDir (p S : Plane) :
    S + (dist p S) • unitDir p S = p := by
  unfold unitDir
  split_ifs with h
  · simp [h]
  · have hd : dist p S ≠ 0 := (dist_pos.mpr h).ne'
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    abel

/-- Distance between two points along the same ray from `S`. -/
public lemma dist_ray_points (S u : Plane) (hu : ‖u‖ = 1) (r₁ r₂ : ℝ) :
    dist (S + r₁ • u) (S + r₂ • u) = |r₁ - r₂| := by
  rw [dist_eq_norm]
  have hsub : S + r₁ • u - (S + r₂ • u) = (r₁ - r₂) • u := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  rw [hsub, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- Helper to build a delivery schedule where only robot 2 carries the bomb (picking it up at
`t₂ = d₂ / v₂` at `S` and moving straight out along unit vector `u` to `S + D • u`), while robot 1
moves toward `S` at speed `v₁`. -/
public noncomputable def soloRobot₂Schedule (I : Instance) (u : Plane) (hu : ‖u‖ = 1) :
    DeliverySchedule I :=
  let t₂ : ℝ := I.dist₂ / I.speed₂
  let T : ℝ := (I.dist₂ + I.radius) / I.speed₂
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have hT_gt : t₂ < T := by
    dsimp only [t₂, T]
    rw [div_lt_div_iff_of_pos_right I.speed₂_pos]
    linarith [I.radius_pos]
  have hT_nn : 0 ≤ T := ht₂_nn.trans hT_gt.le
  let Q : Plane := I.source + I.radius • u
  have hdQ : dist I.source Q = I.radius := by
    rw [dist_eq_norm]
    have : I.source - (I.source + I.radius • u) = (-I.radius) • u := by
      rw [neg_smul]; abel
    rw [this, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos I.radius_pos]
  { time := T
    time_nonneg := hT_nn
    traj₁ := segTraj I.pos₁ I.source 0 (I.dist₁ / I.speed₁)
    traj₂ := fun t ↦ if t ≤ t₂ then segTraj I.pos₂ I.source 0 t₂ t
      else segTraj I.source Q t₂ T t
    bomb := fun t ↦ if t ≤ t₂ then I.source else segTraj I.source Q t₂ T t
    traj₁_zero := segTraj_of_le le_rfl
    traj₂_zero := by simp [ht₂_nn, segTraj_of_le le_rfl]
    bomb_zero := by simp [ht₂_nn]
    delivered := by
      have hnot : ¬ T ≤ t₂ := not_le.mpr hT_gt
      simp only [hnot, ↓reduceIte, segTraj_of_ge hT_gt le_rfl]
      rw [dist_comm, hdQ]
    traj₁_lip := fun t _ t' _ ↦
      segTraj_lip I.speed₁_pos.le (div_nonneg I.dist₁_nonneg I.speed₁_pos.le)
        (by
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          simp only [sub_zero, Instance.dist₁_eq_dist]
          rw [mul_div_cancel₀ _ hv₁]) t t'
    traj₂_lip := by
      refine dist_le_of_split (c := t₂) ?_ ?_
      · intro t ht t' ht'
        simp only [ht.2, ht'.2, ↓reduceIte]
        exact segTraj_lip I.speed₂_pos.le ht₂_nn
          (by
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            simp only [sub_zero, t₂, Instance.dist₂_eq_dist]
            rw [mul_div_cancel₀ _ hv₂]) t t'
      · intro t ht t' ht'
        have hval : ∀ s ∈ Set.Icc t₂ T,
            (if s ≤ t₂ then segTraj I.pos₂ I.source 0 t₂ s else segTraj I.source Q t₂ T s) =
            segTraj I.source Q t₂ T s := by
          intro s hs
          by_cases hle : s ≤ t₂
          · have heq : s = t₂ := le_antisymm hle hs.1
            rw [heq]
            simp only [le_rfl, ↓reduceIte, segTraj_of_le le_rfl]
            exact segTraj_right ht₂_nn fun h0 ↦ by
              have hd0 : I.dist₂ = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right I.speed₂_pos.ne'
              exact dist_eq_zero.mp hd0
          · simp only [hle, ↓reduceIte]
        rw [hval t ht, hval t' ht']
        exact segTraj_lip I.speed₂_pos.le hT_gt.le
          (by
            rw [hdQ]
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            have hdiff : I.speed₂ * (T - t₂) = I.radius := by
              dsimp only [T, t₂]; field_simp; ring
            linarith) t t'
    bomb_lip_max := by
      have hmax : I.speed₂ ≤ max I.speed₁ I.speed₂ := le_max_right _ _
      intro t _ t' _
      have hseg : ∀ s, (if s ≤ t₂ then I.source else segTraj I.source Q t₂ T s) =
          segTraj I.source Q t₂ T s := by
        intro s
        by_cases hle : s ≤ t₂
        · simp [hle, segTraj_of_le hle]
        · simp [hle]
      rw [hseg t, hseg t']
      have h1 := segTraj_lip I.speed₂_pos.le hT_gt.le
        (by
          rw [hdQ]
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hdiff : I.speed₂ * (T - t₂) = I.radius := by
            dsimp only [T, t₂]; field_simp; ring
          linarith) t t'
      exact h1.trans (mul_le_mul_of_nonneg_right hmax (abs_nonneg _))
    bomb_lip₁_of_no_r₂ := fun a b _ hab _ hno ↦ by
      rcases le_or_gt b t₂ with hbt₂ | ht₂b
      · have ha : a ≤ t₂ := hab.trans hbt₂
        simp only [ha, hbt₂, ↓reduceIte, dist_self]
        exact mul_nonneg I.speed₁_pos.le (sub_nonneg.mpr hab)
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · simp only [dist_self, sub_self, mul_zero, le_refl]
        · obtain ⟨mid, hmid_mem, hmid_gt⟩ := exists_mem_Ioo_gt hlt ht₂b
          have hnot : ¬ mid ≤ t₂ := not_le.mpr hmid_gt
          exact absurd (by simp [hnot]) (hno mid hmid_mem)
    bomb_lip₂_of_no_r₁ := fun a b _ hab _ _ ↦ by
      have hseg : ∀ s, (if s ≤ t₂ then I.source else segTraj I.source Q t₂ T s) =
          segTraj I.source Q t₂ T s := by
        intro s
        by_cases hle : s ≤ t₂
        · simp [hle, segTraj_of_le hle]
        · simp [hle]
      rw [hseg a, hseg b]
      have h1 := segTraj_lip I.speed₂_pos.le hT_gt.le
        (by
          rw [hdQ]
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hdiff : I.speed₂ * (T - t₂) = I.radius := by
            dsimp only [T, t₂]; field_simp; ring
          linarith) a b
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h1
      linarith
    bomb_const_of_no_robot := fun a b _ hab _ hno ↦ by
      rcases le_or_gt b t₂ with hbt₂ | ht₂b
      · have ha : a ≤ t₂ := hab.trans hbt₂
        simp [ha, hbt₂]
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · obtain ⟨mid, hmid_mem, hmid_gt⟩ := exists_mem_Ioo_gt hlt ht₂b
          have hnot : ¬ mid ≤ t₂ := not_le.mpr hmid_gt
          exact absurd (by simp [hnot]) (hno mid hmid_mem).2 }

/-- Helper to build the cooperative offline schedule when `v₁ ≤ v₂`, `d₁ / v₁ ≤ d₂ / v₂`, and
`s = (v₁ * d₂ - v₂ * d₁) / (v₁ + v₂) ≤ D`: robot 1 reaches `S` at `t₁ = d₁ / v₁`, carries the
bomb toward robot 2 to meeting point `M = S + s • u₂` at `t_m = (d₁ + d₂) / (v₁ + v₂)`, where
robot 2 takes it and delivers to `S + D • u₂` at `T = (D - d₂) / v₂ + 2 * (d₁ + d₂) / (v₁ + v₂)`. -/
public noncomputable def coopOfflineSchedule (I : Instance) (h12 : I.speed₁ ≤ I.speed₂)
    (harr : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂)
    (hmeet : I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ ≤ I.radius * (I.speed₁ + I.speed₂)) :
    DeliverySchedule I :=
  have hv₁ := I.speed₁_pos
  have hv₂ := I.speed₂_pos
  have hv12 : 0 < I.speed₁ + I.speed₂ := by linarith
  let t₁ : ℝ := I.dist₁ / I.speed₁
  let t_m : ℝ := (I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂)
  let s : ℝ := (I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁) / (I.speed₁ + I.speed₂)
  let T : ℝ := (I.radius - I.dist₂) / I.speed₂ + 2 * (I.dist₁ + I.dist₂) / (I.speed₁ + I.speed₂)
  have hvd : I.speed₂ * I.dist₁ ≤ I.speed₁ * I.dist₂ := by
    have := (div_le_div_iff₀ hv₁ hv₂).mp harr; linarith
  have hs_nn : 0 ≤ s := div_nonneg (by linarith) hv12.le
  have hs_le_D : s ≤ I.radius := (div_le_iff₀ hv12).mpr hmeet
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg hv₁.le
  have ht₁_le_tm : t₁ ≤ t_m := by
    dsimp only [t₁, t_m]
    rw [div_le_div_iff₀ hv₁ hv12]
    nlinarith
  have htm_le_T : t_m ≤ T := by
    have hdiff : T - t_m = (I.radius - s) / I.speed₂ := by
      dsimp only [T, t_m, s]
      have hv₂' : I.speed₂ ≠ 0 := hv₂.ne'
      have hv12' : I.speed₁ + I.speed₂ ≠ 0 := hv12.ne'
      field_simp; ring
    have hnn : 0 ≤ (I.radius - s) / I.speed₂ := div_nonneg (by linarith) hv₂.le
    linarith
  have hT_nn : 0 ≤ T := ht₁_nn.trans (ht₁_le_tm.trans htm_le_T)
  let u₂ : Plane := unitDir I.pos₂ I.source
  let M : Plane := I.source + s • u₂
  let Q : Plane := I.source + I.radius • u₂
  have hd_SM : dist I.source M = s := by
    have h := dist_ray_points I.source u₂ (norm_unitDir _ _) 0 s
    simpa [M, abs_of_nonneg hs_nn] using h
  have hd_MQ : dist M Q = I.radius - s := by
    have h := dist_ray_points I.source u₂ (norm_unitDir _ _) s I.radius
    rw [abs_of_nonpos (by linarith)] at h
    simpa [M, Q] using h
  have hd_p₂M : dist I.pos₂ M = I.dist₂ - s := by
    have hp₂ : I.pos₂ = I.source + I.dist₂ • u₂ := (add_dist_smul_unitDir I.pos₂ I.source).symm
    have h := dist_ray_points I.source u₂ (norm_unitDir _ _) I.dist₂ s
    have hds : s ≤ I.dist₂ := by
      dsimp only [s]
      rw [div_le_iff₀ hv12]
      nlinarith [I.dist₁_nonneg, I.dist₂_nonneg]
    rw [abs_of_nonneg (by linarith)] at h
    simpa [← hp₂, M] using h
  have hleg₁_eq : I.speed₁ * (t_m - t₁) = s := by
    dsimp only [t_m, t₁, s]
    have hv₁' : I.speed₁ ≠ 0 := hv₁.ne'
    have hv12' : I.speed₁ + I.speed₂ ≠ 0 := hv12.ne'
    field_simp; ring
  have hleg₂_in : I.speed₂ * t_m = I.dist₂ - s := by
    dsimp only [t_m, s]
    have hv12' : I.speed₁ + I.speed₂ ≠ 0 := hv12.ne'
    field_simp; ring
  have hleg₂_out : I.speed₂ * (T - t_m) = I.radius - s := by
    dsimp only [T, t_m, s]
    have hv₂' : I.speed₂ ≠ 0 := hv₂.ne'
    have hv12' : I.speed₁ + I.speed₂ ≠ 0 := hv12.ne'
    field_simp; ring
  let f₁ : ℝ → Plane := fun t ↦
    if t ≤ t₁ then segTraj I.pos₁ I.source 0 t₁ t else segTraj I.source M t₁ t_m t
  let f₂ : ℝ → Plane := fun t ↦
    if t ≤ t_m then segTraj I.pos₂ M 0 t_m t else segTraj M Q t_m T t
  let b : ℝ → Plane := fun t ↦
    if t ≤ t₁ then I.source else if t ≤ t_m then segTraj I.source M t₁ t_m t
    else segTraj M Q t_m T t
  { time := T
    time_nonneg := hT_nn
    traj₁ := f₁
    traj₂ := f₂
    bomb := b
    traj₁_zero := by simp [f₁, ht₁_nn, segTraj_of_le le_rfl]
    traj₂_zero := by simp [f₂, ht₁_nn.trans ht₁_le_tm, segTraj_of_le le_rfl]
    bomb_zero := by simp [b, ht₁_nn]
    delivered := by
      have hbT : b T = Q := by
        dsimp only [b]
        by_cases h1 : T ≤ t₁
        · have htm : t_m = T := le_antisymm htm_le_T (h1.trans ht₁_le_tm)
          have ht₁' : t₁ = t_m := le_antisymm ht₁_le_tm (htm.symm ▸ h1)
          have hs0 : s = 0 := by rw [← hleg₁_eq, ht₁', sub_self, mul_zero]
          have hD0 : I.radius - s = 0 := by rw [← hleg₂_out, htm, sub_self, mul_zero]
          linarith [I.radius_pos]
        · by_cases h2 : T ≤ t_m
          · have htm : t_m = T := le_antisymm htm_le_T h2
            have hD : I.radius = s := by
              have : I.radius - s = 0 := by rw [← hleg₂_out, htm, sub_self, mul_zero]
              linarith
            have hMQ : M = Q := by simp [M, Q, hD]
            simp only [h1, h2, ↓reduceIte]; rw [← htm, ← hMQ]
            exact segTraj_right ht₁_le_tm fun heq ↦ by
              have hs0 : s = 0 := by rw [← hleg₁_eq, heq, sub_self, mul_zero]
              simp [M, hs0]
          · simp only [h1, h2, ↓reduceIte]
            exact segTraj_of_ge (lt_of_not_ge h2) le_rfl
      rw [hbT]
      have h := dist_ray_points I.source u₂ (norm_unitDir _ _) I.radius 0
      simpa [Q, abs_of_pos I.radius_pos] using h.ge
    traj₁_lip := by
      refine dist_le_of_split (c := t₁) ?_ ?_
      · intro t ht t' ht'
        simp only [f₁, ht.2, ht'.2, ↓reduceIte]
        exact segTraj_lip hv₁.le ht₁_nn (by
          have hv₁' : I.speed₁ ≠ 0 := hv₁.ne'
          simp only [sub_zero, t₁, Instance.dist₁_eq_dist]
          rw [mul_div_cancel₀ _ hv₁']) t t'
      · intro t ht t' ht'
        have hval : ∀ x ∈ Set.Icc t₁ T, f₁ x = segTraj I.source M t₁ t_m x := by
          intro x hx
          dsimp only [f₁]
          by_cases hle : x ≤ t₁
          · have heq : x = t₁ := le_antisymm hle hx.1
            rw [heq]
            simp only [le_rfl, ↓reduceIte, segTraj_of_le le_rfl]
            exact segTraj_right ht₁_nn fun h0 ↦ by
              have hd0 : I.dist₁ = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right hv₁.ne'
              exact dist_eq_zero.mp hd0
          · simp only [hle, ↓reduceIte]
        rw [hval t ht, hval t' ht']
        exact segTraj_lip hv₁.le ht₁_le_tm (by rw [hd_SM, hleg₁_eq]) t t'
    traj₂_lip := by
      refine dist_le_of_split (c := t_m) ?_ ?_
      · intro t ht t' ht'
        simp only [f₂, ht.2, ht'.2, ↓reduceIte]
        exact segTraj_lip hv₂.le (ht₁_nn.trans ht₁_le_tm) (by
          simp only [sub_zero, hd_p₂M, hleg₂_in]; exact le_rfl) t t'
      · intro t ht t' ht'
        have hval : ∀ x ∈ Set.Icc t_m T, f₂ x = segTraj M Q t_m T x := by
          intro x hx
          dsimp only [f₂]
          by_cases hle : x ≤ t_m
          · have heq : x = t_m := le_antisymm hle hx.1
            rw [heq]
            simp only [le_rfl, ↓reduceIte, segTraj_of_le le_rfl]
            exact segTraj_right (ht₁_nn.trans ht₁_le_tm) fun h0 ↦ by
              have hds : I.dist₂ - s = 0 := by rw [← hleg₂_in, ← h0, mul_zero]
              exact dist_eq_zero.mp (hd_p₂M.trans hds)
          · simp only [hle, ↓reduceIte]
        rw [hval t ht, hval t' ht']
        exact segTraj_lip hv₂.le htm_le_T (by rw [hd_MQ, hleg₂_out]) t t'
    bomb_lip_max := by
      rw [max_eq_right h12]
      refine dist_le_of_split (c := t_m) ?_ ?_
      · intro t ht t' ht'
        have hval : ∀ x ∈ Set.Icc 0 t_m, b x = segTraj I.source M t₁ t_m x := by
          intro x hx
          dsimp only [b]
          by_cases h1 : x ≤ t₁
          · simp [h1, segTraj_of_le h1]
          · simp [h1, hx.2]
        rw [hval t ht, hval t' ht']
        have h1 := segTraj_lip hv₁.le ht₁_le_tm (by rw [hd_SM, hleg₁_eq]) t t'
        exact h1.trans (mul_le_mul_of_nonneg_right h12 (abs_nonneg _))
      · intro t ht t' ht'
        have hval : ∀ x ∈ Set.Icc t_m T, b x = segTraj M Q t_m T x := by
          intro x hx
          dsimp only [b]
          by_cases h2 : x ≤ t_m
          · have heq : x = t_m := le_antisymm h2 hx.1
            rw [heq, segTraj_of_le le_rfl]
            by_cases h1 : t_m ≤ t₁
            · have htm₁ : t₁ = t_m := le_antisymm ht₁_le_tm h1
              have hs0 : s = 0 := by rw [← hleg₁_eq, htm₁, sub_self, mul_zero]
              simp [h1, M, hs0]
            · simp only [h1, le_rfl, ↓reduceIte]
              exact segTraj_right ht₁_le_tm fun h0 ↦ by
                have hs0 : s = 0 := by rw [← hleg₁_eq, h0, sub_self, mul_zero]
                simp [M, hs0]
          · have h1 : ¬ x ≤ t₁ := fun hle ↦ h2 (hle.trans ht₁_le_tm)
            simp [h1, h2]
        rw [hval t ht, hval t' ht']
        exact segTraj_lip hv₂.le htm_le_T (by rw [hd_MQ, hleg₂_out]) t t'
    bomb_lip₁_of_no_r₂ := fun a₀ b₀ _ hab _ hno ↦ by
      rcases le_or_gt b₀ t_m with hbm | hmb
      · have hval : ∀ x ∈ Set.Icc 0 t_m, b x = segTraj I.source M t₁ t_m x := by
          intro x hx
          dsimp only [b]
          by_cases h1 : x ≤ t₁
          · simp [h1, segTraj_of_le h1]
          · simp [h1, hx.2]
        rw [hval a₀ ⟨by linarith, hab.trans hbm⟩, hval b₀ ⟨by linarith, hbm⟩]
        have h1 := segTraj_lip hv₁.le ht₁_le_tm (by rw [hd_SM, hleg₁_eq]) a₀ b₀
        rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h1
        linarith
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · simp only [dist_self, sub_self, mul_zero, le_refl]
        · obtain ⟨mid, hmid_mem, hmid_gt⟩ := exists_mem_Ioo_gt hlt hmb
          have hnot₂ : ¬ mid ≤ t_m := not_le.mpr hmid_gt
          have hnot₁ : ¬ mid ≤ t₁ := fun h ↦ hnot₂ (h.trans ht₁_le_tm)
          exact absurd (by simp [f₂, b, hnot₁, hnot₂]) (hno mid hmid_mem)
    bomb_lip₂_of_no_r₁ := fun a₀ b₀ ha₀ hab hb₀ hno ↦ by
      -- Since `b` is globally `v₂`-Lipschitz, this follows immediately from `bomb_lip_max`!
      have hlip : dist (b a₀) (b b₀) ≤ I.speed₂ * |a₀ - b₀| := by
        have hsplit := dist_le_of_split (f := b) (a := 0) (c := t_m) (b := T) (L := I.speed₂)
          (fun t ht t' ht' ↦ by
            have hval : ∀ x ∈ Set.Icc 0 t_m, b x = segTraj I.source M t₁ t_m x := by
              intro x hx
              dsimp only [b]
              by_cases h1 : x ≤ t₁
              · simp [h1, segTraj_of_le h1]
              · simp [h1, hx.2]
            rw [hval t ht, hval t' ht']
            exact (segTraj_lip hv₁.le ht₁_le_tm (by rw [hd_SM, hleg₁_eq]) t t').trans
              (mul_le_mul_of_nonneg_right h12 (abs_nonneg _)))
          (fun t ht t' ht' ↦ by
            have hval : ∀ x ∈ Set.Icc t_m T, b x = segTraj M Q t_m T x := by
              intro x hx
              dsimp only [b]
              by_cases h2 : x ≤ t_m
              · have heq : x = t_m := le_antisymm h2 hx.1
                rw [heq, segTraj_of_le le_rfl]
                by_cases h1 : t_m ≤ t₁
                · have htm₁ : t₁ = t_m := le_antisymm ht₁_le_tm h1
                  have hs0 : s = 0 := by rw [← hleg₁_eq, htm₁, sub_self, mul_zero]
                  simp [h1, M, hs0]
                · simp only [h1, le_rfl, ↓reduceIte]
                  exact segTraj_right ht₁_le_tm fun h0 ↦ by
                    have hs0 : s = 0 := by rw [← hleg₁_eq, h0, sub_self, mul_zero]
                    simp [M, hs0]
              · have h1 : ¬ x ≤ t₁ := fun hle ↦ h2 (hle.trans ht₁_le_tm)
                simp [h1, h2]
            rw [hval t ht, hval t' ht']
            exact segTraj_lip hv₂.le htm_le_T (by rw [hd_MQ, hleg₂_out]) t t')
        exact hsplit a₀ ⟨ha₀, hab.trans hb₀⟩ b₀ ⟨ha₀.trans hab, hb₀⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hlip
      linarith
    bomb_const_of_no_robot := fun a₀ b₀ _ hab _ hno ↦ by
      rcases le_or_gt b₀ t₁ with hbt₁ | ht₁b
      · have ha : a₀ ≤ t₁ := hab.trans hbt₁
        simp [b, ha, hbt₁]
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · obtain ⟨mid, hmid_mem, hmid_gt⟩ := exists_mem_Ioo_gt hlt ht₁b
          have hnot₁ : ¬ mid ≤ t₁ := not_le.mpr hmid_gt
          by_cases hmid_le : mid ≤ t_m
          · exact absurd (by simp [f₁, b, hnot₁, hmid_le]) (hno mid hmid_mem).1
          · exact absurd (by simp [f₂, b, hnot₁, hmid_le]) (hno mid hmid_mem).2 }

private noncomputable def offlineOrderedSchedule (I : Instance) (h12 : I.speed₁ ≤ I.speed₂) :
    DeliverySchedule I :=
  if harr : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ then
    soloRobot₂Schedule I (unitDir I.pos₁ I.source) (norm_unitDir _ _)
  else if hmeet : I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ ≤ I.radius * (I.speed₁ + I.speed₂) then
    coopOfflineSchedule I h12 (le_of_not_ge harr) hmeet
  else
    (soloRobot₂Schedule I.swap (unitDir I.pos₂ I.source) (norm_unitDir _ _)).swap

private lemma offlineOrderedSchedule_time (I : Instance) (h12 : I.speed₁ ≤ I.speed₂) :
    (offlineOrderedSchedule I h12).time =
      optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius := by
  unfold offlineOrderedSchedule
  by_cases harr : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁
  · simp only [harr, ↓reduceDIte]
    exact (optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos harr).symm
  · by_cases hmeet : I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ ≤ I.radius * (I.speed₁ + I.speed₂)
    · simp only [harr, hmeet, ↓reduceDIte]
      exact (optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12 (le_of_not_ge harr) hmeet).symm
    · simp only [harr, hmeet, ↓reduceDIte, DeliverySchedule.swap_time]
      exact (optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos
        (le_of_not_ge hmeet)).symm

/-- **Algorithm 1 (`alg:offline`, `main.tex:184-196`)**: explicit continuous `v`-Lipschitz
offline delivery schedule for any Bomb Squad instance `I`. -/
public noncomputable def offlineAlgSchedule (I : Instance) : DeliverySchedule I :=
  if h : I.speed₁ ≤ I.speed₂ then
    offlineOrderedSchedule I h
  else
    (offlineOrderedSchedule I.swap (le_of_not_ge h)).swap

/-- **Theorem 2.1 (Upper Bound, `thm:offline`, `main.tex:199-209`)**:
Algorithm 1 delivers the bomb in exact time `offlineOptTime I`. -/
public theorem theorem_offline_upper (I : Instance) :
    (offlineAlgSchedule I).time = offlineOptTime I := by
  unfold offlineAlgSchedule
  by_cases h : I.speed₁ ≤ I.speed₂
  · simp only [h, ↓reduceDIte]
    rw [offlineOrderedSchedule_time I h, offlineOptTime_of_le h]
  · simp only [h, ↓reduceDIte, DeliverySchedule.swap_time]
    have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h
    rw [← offlineOptTime_swap I, offlineOptTime_of_le h21]
    exact offlineOrderedSchedule_time I.swap h21

/-- **Theorem 2.1 (`thm:offline`, `main.tex:199-209`)**:
For any two robots `r₁, r₂` with `v₁ ≤ v₂`, Algorithm 1 (`offlineAlgSchedule`) is optimal and
delivers the bomb to distance `D` from `S` in minimum time
`min ((d₁ + D)/v₁) (min ((d₂ + D)/v₂) ((D - d₂)/v₂ + 2*(d₁ + d₂)/(v₁ + v₂)))`. -/
public theorem theorem_offline (I : Instance) (h12 : I.speed₁ ≤ I.speed₂) :
    (offlineAlgSchedule I).time =
      optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius ∧
    ∀ S : DeliverySchedule I,
      optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius ≤ S.time := by
  constructor
  · rw [theorem_offline_upper, offlineOptTime_of_le h12]
  · intro S
    rw [← offlineOptTime_of_le h12]
    exact theorem_offline_lower I S

end Papers.arxiv_2210_04080
end
