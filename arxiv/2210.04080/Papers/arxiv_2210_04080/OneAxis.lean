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
import Mathlib.Tactic.NormNum

/-!
# Online Algorithms for the `OneAxis` Model (Section 3, Theorems 3.1 and 3.2)

This module formalizes Section 3 of Coleman, Kranakis, Krizanc, and Morales-Ponce,
*Delivery to Safety with Two Cooperating Robots* (`arXiv:2210.04080`, `main.tex:242-381`).

## Main definitions

- `oneAxisTraj`, `oneAxisBomb`: infinite-horizon, `D`-independent trajectories of Algorithm 2
  (`alg:oneaxis`, `main.tex:319-325`).
- `oneAxisAlg`: the `OneAxisAlg` packaging Algorithm 2 with full F2F causality.

## Main results

- `theorem_oneaxis_lower`: Theorem 3.1 (`lm:oneaxis_lower`, `main.tex:248-315`) — every
  `OneAxisAlg` has competitive ratio at least `1.48102` (proved in full planar generality,
  even when the slow robot may drop and re-acquire the bomb).
- `theorem_oneaxis_upper`: Theorem 3.2 (`lm:oneaxis_upper`, `main.tex:328-377`) — Algorithm 2
  has competitive ratio at most `(5 + 4 * √2) / 7`.
- `theorem_oneaxis_tight`: exact tightness of Algorithm 2 (`(5 + 4 * √2) / 7` is attained at
  `d₁ = 0`, `d₂ = √2 * D`, `v₁ = (√2 - 1) * v₂`), plus `oneAxisAlg_radius_independent`
  formalizing the Remark (`main.tex:379-381`) that Algorithm 2 applies to all three boundary
  models.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Theorem 3.1 (`lm:oneaxis_lower`): Lower bound `1.48102` for `OneAxis` -/

private lemma inner_sub_le_dist {u p q : Plane} (hu : ‖u‖ = 1) :
    inner ℝ u p - inner ℝ u q ≤ dist p q := by
  have h1 : inner ℝ u p - inner ℝ u q = inner ℝ u (p - q) := by
    rw [inner_sub_right]
  rw [h1]
  calc inner ℝ u (p - q)
      ≤ |inner ℝ u (p - q)| := le_abs_self _
    _ ≤ ‖u‖ * ‖p - q‖ := abs_real_inner_le_norm u (p - q)
    _ = dist p q := by rw [hu, one_mul, dist_eq_norm]

private lemma oneaxis_lower_numeric :
    let x : ℝ := 167696 / 100000
    (148102 / 100000 : ℝ) * ((x ^ 2 + x + 2) / (x + 2)) ≤
      x + 1 / Real.sqrt (1 + (1 / (1 + x)) ^ 2) := by
  intro x
  have hrad_pos : 0 < 1 + (1 / (1 + x)) ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + (1 / (1 + x)) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hlhs_pos : 0 < (148102 / 100000 : ℝ) * ((x ^ 2 + x + 2) / (x + 2)) - x := by
    dsimp only [x]; norm_num
  have hsq : ((148102 / 100000 : ℝ) * ((x ^ 2 + x + 2) / (x + 2)) - x) ^ 2 *
      (1 + (1 / (1 + x)) ^ 2) ≤ 1 := by
    dsimp only [x]; norm_num
  have hprod : ((148102 / 100000 : ℝ) * ((x ^ 2 + x + 2) / (x + 2)) - x) *
      Real.sqrt (1 + (1 / (1 + x)) ^ 2) ≤ 1 := by
    have hsq2 : (((148102 / 100000 : ℝ) * ((x ^ 2 + x + 2) / (x + 2)) - x) *
        Real.sqrt (1 + (1 / (1 + x)) ^ 2)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le, one_pow]
      exact hsq
    nlinarith [mul_pos hlhs_pos hsqrt_pos]
  have hle : (148102 / 100000 : ℝ) * ((x ^ 2 + x + 2) / (x + 2)) - x ≤
      1 / Real.sqrt (1 + (1 / (1 + x)) ^ 2) :=
    (le_div_iff₀ hsqrt_pos).mpr hprod
  linarith

private lemma oneaxis_lower_for_x (A : OneAxisAlg) (c : ℝ) (hc : A.HasCompetitiveRatio c)
    (x : ℝ) (hx : 0 < x) :
    min ((1 + x) / ((x ^ 2 + x + 2) / (x + 2)))
      ((x + 1 / Real.sqrt (1 + (1 / (1 + x)) ^ 2)) / ((x ^ 2 + x + 2) / (x + 2))) ≤ c := by
  let v₁ : ℝ := 1 / (1 + x)
  have hv₁_pos : 0 < v₁ := by positivity
  have hv₁_lt_one : v₁ < 1 := by
    dsimp only [v₁]
    rw [div_lt_one (by linarith)]
    linarith
  have hv₁_le_one : v₁ ≤ 1 := hv₁_lt_one.le
  have hopt_pos : 0 < (x ^ 2 + x + 2) / (x + 2) := by positivity
  -- Step 1: Reference instance with robot 2 placed far away so it never interacts with `r₁`/bomb.
  let I_ref : Instance :=
    { source := 0
      radius := 1
      radius_pos := zero_lt_one
      pos₁ := 0
      pos₂ := (10 * (1 + x)) • eastVec
      speed₁ := v₁
      speed₂ := 1
      speed₁_pos := hv₁_pos
      speed₂_pos := zero_lt_one }
  let S_ref := A.run I_ref
  have hopt_ref_le : offlineOptTime I_ref ≤ 1 + x := by
    rw [offlineOptTime_of_le hv₁_le_one]
    have h1 :=
      optTimeOrdered_le_first I_ref.dist₁ I_ref.dist₂ I_ref.speed₁ I_ref.speed₂ I_ref.radius
    have hd₁ : I_ref.dist₁ = 0 := by simp [I_ref, Instance.dist₁_eq_dist]
    have hval : (I_ref.dist₁ + I_ref.radius) / I_ref.speed₁ = 1 + x := by
      rw [hd₁]; dsimp only [I_ref, v₁]; field_simp; ring
    linarith
  by_cases hbig : 2 * (1 + x) ≤ S_ref.time
  · -- Even the far-robot reference instance already forces `c ≥ 2`.
    have hc_ref : S_ref.time ≤ c * offlineOptTime I_ref := hc I_ref
    have hc_ge2 : 2 ≤ c := by
      have hpos := offlineOptTime_pos I_ref
      have h1 : 2 * offlineOptTime I_ref ≤ c * offlineOptTime I_ref := by linarith
      exact le_of_mul_le_mul_right h1 hpos
    have hbranch1 : (1 + x) / ((x ^ 2 + x + 2) / (x + 2)) ≤ 2 := by
      rw [div_le_iff₀ hopt_pos]
      have hx2 : 0 < x + 2 := by linarith
      rw [← mul_div_assoc, le_div_iff₀ hx2]
      nlinarith
    exact (min_le_left _ _).trans (hbranch1.trans hc_ge2)
  · have hT_ref_lt : S_ref.time < 2 * (1 + x) := lt_of_not_ge hbig
    -- In `I_ref`, robot 2 stays at distance > 8(1+x), so it never touches robot 1 or the bomb.
    have hno₂_ref : ∀ t ∈ Set.Icc 0 S_ref.time,
        S_ref.traj₂ t ≠ S_ref.traj₁ t ∧ S_ref.traj₂ t ≠ S_ref.bomb t := by
      intro t ht
      have hr₂_lb : 10 * (1 + x) - t ≤ dist (S_ref.traj₂ t) 0 := by
        have hlip := S_ref.traj₂_lip 0 ⟨le_rfl, S_ref.time_nonneg⟩ t ht
        rw [S_ref.traj₂_zero, abs_of_nonpos (by linarith [ht.1])] at hlip
        have htri : dist I_ref.pos₂ 0 ≤ dist I_ref.pos₂ (S_ref.traj₂ t) + dist (S_ref.traj₂ t) 0 :=
          dist_triangle _ _ _
        have hp₂ : dist I_ref.pos₂ 0 = 10 * (1 + x) := by
          simp [I_ref, norm_smul, abs_of_pos (by linarith : 0 < 1 + x)]
        dsimp only [I_ref] at hlip
        linarith
      have hr₁_ub : dist (S_ref.traj₁ t) 0 ≤ t := by
        have hlip := S_ref.traj₁_lip 0 ⟨le_rfl, S_ref.time_nonneg⟩ t ht
        rw [S_ref.traj₁_zero, abs_of_nonpos (by linarith [ht.1]), dist_comm] at hlip
        dsimp only [I_ref] at hlip
        nlinarith [ht.1]
      have hb_ub : dist (S_ref.bomb t) 0 ≤ t := by
        have hlip := S_ref.bomb_lip_max 0 ⟨le_rfl, S_ref.time_nonneg⟩ t ht
        rw [S_ref.bomb_zero, max_eq_right hv₁_le_one, abs_of_nonpos (by linarith [ht.1]),
          dist_comm] at hlip
        dsimp only [I_ref] at hlip
        linarith
      constructor <;> intro heq <;> (rw [heq] at hr₂_lb; linarith [ht.2])
    -- Hence `S_ref.bomb` is `v₁`-Lipschitz on `[0, S_ref.time]`, forcing `x < 1 + x ≤ S_ref.time`.
    have hbomb_ref_lip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S_ref.time →
        dist (S_ref.bomb a) (S_ref.bomb b) ≤ v₁ * (b - a) := by
      intro a b ha hab hb
      exact S_ref.bomb_lip₁_of_no_r₂ a b ha hab hb fun t ht ↦
        (hno₂_ref t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩).2
    have hT_ref_ge : 1 + x ≤ S_ref.time := by
      have h1 := hbomb_ref_lip 0 S_ref.time le_rfl S_ref.time_nonneg le_rfl
      rw [S_ref.bomb_zero, dist_comm] at h1
      have hdel := S_ref.delivered
      dsimp only [I_ref] at hdel
      have h2 : 1 ≤ v₁ * S_ref.time := by linarith
      dsimp only [v₁] at h2
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)] at h2
      linarith
    have hx_le_Tref : x ≤ S_ref.time := by linarith
    -- Step 2: Choose unit direction `e₁` aligned with `S_ref.bomb x` and orthogonal `e₂`.
    let e₁ : Plane := unitDir (S_ref.bomb x) 0
    have he₁ : ‖e₁‖ = 1 := norm_unitDir _ _
    obtain ⟨e₂, he₂, he₁₂⟩ := exists_unit_orth e₁ he₁
    let x₁ : ℝ := dist (S_ref.bomb x) 0
    have hx₁_nn : 0 ≤ x₁ := dist_nonneg
    have hbx_eq : S_ref.bomb x = x₁ • e₁ := by
      have h := add_dist_smul_unitDir (S_ref.bomb x) 0
      simpa [e₁, x₁] using h.symm
    have hbx_inner₁ : inner ℝ e₁ (S_ref.bomb x) = x₁ := by
      rw [hbx_eq, inner_smul_right, real_inner_self_eq_norm_sq, he₁]
      ring
    have hbx_inner₂ : inner ℝ e₂ (S_ref.bomb x) = 0 := by
      rw [hbx_eq, inner_smul_right, real_inner_comm, he₁₂]
      ring
    -- Place robot 2 at `(-x) • e₁` (opposite `S_ref.bomb x`).
    let I_adv : Instance :=
      { source := 0
        radius := 1
        radius_pos := zero_lt_one
        pos₁ := 0
        pos₂ := (-x) • e₁
        speed₁ := v₁
        speed₂ := 1
        speed₁_pos := hv₁_pos
        speed₂_pos := zero_lt_one }
    let S_adv := A.run I_adv
    have hd₂_adv : I_adv.dist₂ = x := by
      simp [I_adv, Instance.dist₂_eq_dist, norm_smul, he₁, abs_of_pos hx]
    have hopt_adv : offlineOptTime I_adv = (x ^ 2 + x + 2) / (x + 2) := by
      rw [offlineOptTime_of_le hv₁_le_one]
      have hd₁_adv : I_adv.dist₁ = 0 := by simp [I_adv, Instance.dist₁_eq_dist]
      rw [optTimeOrdered_eq_third hv₁_pos zero_lt_one hv₁_le_one]
      · rw [hd₁_adv, hd₂_adv]
        dsimp only [I_adv, v₁]
        have hx1 : 1 + x ≠ 0 := by linarith
        have hx2 : x + 2 ≠ 0 := by linarith
        field_simp; ring
      · rw [hd₁_adv, hd₂_adv, zero_div]; positivity
      · rw [hd₁_adv, hd₂_adv]; dsimp only [I_adv, v₁]
        have hx1 : 0 < 1 + x := by linarith
        field_simp; nlinarith
    -- Step 3: `x ≤ S_adv.time`, `S_adv.bomb x = S_ref.bomb x`, and no `r₂`-bomb touch on `[0, x)`.
    have hr₂_proj : ∀ t ∈ Set.Icc 0 S_adv.time, inner ℝ e₁ (S_adv.traj₂ t) ≤ -x + t := by
      intro t ht
      have hlip := S_adv.traj₂_lip 0 ⟨le_rfl, S_adv.time_nonneg⟩ t ht
      rw [S_adv.traj₂_zero, abs_of_nonpos (by linarith [ht.1]), dist_comm] at hlip
      dsimp only [I_adv] at hlip
      have hproj := inner_sub_le_dist (u := e₁) (p := S_adv.traj₂ t) (q := (-x) • e₁) he₁
      have hinit : inner ℝ e₁ ((-x) • e₁) = -x := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, he₁]; ring
      linarith
    have hx₁_lt_one : x₁ < 1 := by
      have h1 := hbomb_ref_lip 0 x le_rfl hx.le hx_le_Tref
      rw [S_ref.bomb_zero, dist_comm] at h1
      have h2 : v₁ * x < 1 := by
        dsimp only [v₁]
        rw [one_div, inv_mul_eq_div, div_lt_one (by linarith)]
        linarith
      linarith
    have hstep3 : x ≤ S_adv.time ∧ S_adv.bomb x = S_ref.bomb x ∧
        ∀ t ∈ Set.Ico 0 x, S_adv.traj₂ t ≠ S_adv.bomb t := by
      let T_cap : ℝ := min x S_adv.time
      have hT_cap_nn : 0 ≤ T_cap := le_min hx.le S_adv.time_nonneg
      have hT_cap_le_x : T_cap ≤ x := min_le_left _ _
      have hT_cap_le_adv : T_cap ≤ S_adv.time := min_le_right _ _
      have hT_cap_le_ref : T_cap ≤ S_ref.time := hT_cap_le_x.trans hx_le_Tref
      let C : Set ℝ := { t ∈ Set.Icc 0 T_cap |
        S_adv.traj₂ t = S_adv.traj₁ t ∨ S_adv.traj₂ t = S_adv.bomb t }
      have hC_closed : IsClosed C := by
        have h1 := isClosed_eq_on_Icc
          (S_adv.traj₂_continuousOn.mono (Set.Icc_subset_Icc_right hT_cap_le_adv))
          (S_adv.traj₁_continuousOn.mono (Set.Icc_subset_Icc_right hT_cap_le_adv))
        have h2 := isClosed_eq_on_Icc
          (S_adv.traj₂_continuousOn.mono (Set.Icc_subset_Icc_right hT_cap_le_adv))
          (S_adv.bomb_continuousOn.mono (Set.Icc_subset_Icc_right hT_cap_le_adv))
        have heq : C = { t ∈ Set.Icc 0 T_cap | S_adv.traj₂ t = S_adv.traj₁ t } ∪
            { t ∈ Set.Icc 0 T_cap | S_adv.traj₂ t = S_adv.bomb t } := by
          ext t; simp [C]
        rw [heq]
        exact h1.union h2
      by_cases hC_empty : C = ∅
      · have hno_adv : ∀ t ∈ Set.Ico 0 T_cap,
            S_adv.traj₂ t ≠ S_adv.traj₁ t ∧ S_adv.traj₂ t ≠ S_adv.bomb t := by
          intro t ht
          constructor <;> intro heq <;>
            (have : t ∈ C := ⟨⟨ht.1, ht.2.le⟩, by tauto⟩; rw [hC_empty] at this; exact this)
        have hagree := A.causal₁ I_ref I_adv rfl rfl rfl rfl T_cap hT_cap_nn hT_cap_le_ref
          hT_cap_le_adv (fun t ht ↦ hno₂_ref t ⟨ht.1, ht.2.le.trans hT_cap_le_ref⟩) hno_adv
        have hx_le : x ≤ S_adv.time := by
          by_contra hlt
          have hTadv_lt : S_adv.time < x := lt_of_not_ge hlt
          have hTcap_eq : T_cap = S_adv.time := min_eq_right hTadv_lt.le
          have hb_eq : S_adv.bomb S_adv.time = S_ref.bomb S_adv.time :=
            (hagree S_adv.time ⟨S_adv.time_nonneg, hTcap_eq.ge⟩).2.symm
          have hlip := hbomb_ref_lip 0 S_adv.time le_rfl S_adv.time_nonneg
            (hTadv_lt.le.trans hx_le_Tref)
          rw [S_ref.bomb_zero, dist_comm] at hlip
          have hdel := S_adv.delivered
          rw [hb_eq] at hdel
          dsimp only [I_adv] at hdel
          have hvx : v₁ * x < 1 := by
            dsimp only [v₁]; rw [one_div, inv_mul_eq_div, div_lt_one (by linarith)]; linarith
          nlinarith
        have hTcap_eq : T_cap = x := min_eq_left hx_le
        refine ⟨hx_le, (hagree x ⟨hx.le, hTcap_eq.ge⟩).2.symm, fun t ht ↦ ?_⟩
        exact (hno_adv t ⟨ht.1, hTcap_eq ▸ ht.2⟩).2
      · have hC_nonempty : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_empty
        have hC_bdd : BddBelow C := ⟨0, fun t ht ↦ ht.1.1⟩
        let t_m : ℝ := sInf C
        have htm_mem : t_m ∈ C := hC_closed.csInf_mem hC_nonempty hC_bdd
        have hno_before : ∀ t ∈ Set.Ico 0 t_m,
            S_adv.traj₂ t ≠ S_adv.traj₁ t ∧ S_adv.traj₂ t ≠ S_adv.bomb t := by
          intro t ht
          constructor <;> intro heq <;>
            (have hle : t_m ≤ t := csInf_le hC_bdd ⟨⟨ht.1, ht.2.le.trans htm_mem.1.2⟩, by tauto⟩;
             linarith [ht.2])
        have hagree := A.causal₁ I_ref I_adv rfl rfl rfl rfl t_m htm_mem.1.1
          (htm_mem.1.2.trans hT_cap_le_ref) (htm_mem.1.2.trans hT_cap_le_adv)
          (fun t ht ↦ hno₂_ref t ⟨ht.1, ht.2.le.trans (htm_mem.1.2.trans hT_cap_le_ref)⟩)
          hno_before
        rcases eq_or_lt_of_le (htm_mem.1.2.trans hT_cap_le_x) with htm_eq_x | htm_lt_x
        · have hx_le : x ≤ S_adv.time := htm_eq_x ▸ (htm_mem.1.2.trans hT_cap_le_adv)
          refine ⟨hx_le, (hagree x ⟨hx.le, htm_eq_x.ge⟩).2.symm, fun t ht ↦ ?_⟩
          exact (hno_before t ⟨ht.1, htm_eq_x.symm ▸ ht.2⟩).2
        · -- `t_m < x`: first rule out `traj₂_adv t_m = bomb_adv t_m`.
          have hbm_proj : -v₁ * (x - t_m) ≤ inner ℝ e₁ (S_ref.bomb t_m) := by
            have hlip := hbomb_ref_lip t_m x htm_mem.1.1 htm_lt_x.le hx_le_Tref
            have hproj := inner_sub_le_dist (u := e₁) (p := S_ref.bomb x) (q := S_ref.bomb t_m) he₁
            rw [dist_comm] at hproj
            linarith
          have hr₂_tm : inner ℝ e₁ (S_adv.traj₂ t_m) ≤ -(x - t_m) := by
            have := hr₂_proj t_m ⟨htm_mem.1.1, htm_mem.1.2.trans hT_cap_le_adv⟩
            linarith
          have hstrict : -(x - t_m) < -v₁ * (x - t_m) := by nlinarith
          have hneq_bomb : S_adv.traj₂ t_m ≠ S_adv.bomb t_m := by
            intro heq
            have hbm_eq : S_adv.bomb t_m = S_ref.bomb t_m :=
              (hagree t_m ⟨htm_mem.1.1, le_rfl⟩).2.symm
            rw [heq, hbm_eq] at hr₂_tm
            linarith
          have heq_r₁ : S_adv.traj₂ t_m = S_adv.traj₁ t_m := htm_mem.2.resolve_right hneq_bomb
          have hr₁_tm_eq : S_adv.traj₁ t_m = S_ref.traj₁ t_m :=
            (hagree t_m ⟨htm_mem.1.1, le_rfl⟩).1.symm
          -- Next, show robot 1 never touched the bomb on `(t_m, x)` in `I_ref`.
          have hno₁_ref_after : ∀ t ∈ Set.Ioo t_m x, S_ref.traj₁ t ≠ S_ref.bomb t := by
            intro t ht heq
            have h1 := S_ref.traj₁_lip t_m ⟨htm_mem.1.1, htm_mem.1.2.trans hT_cap_le_ref⟩ t
              ⟨htm_mem.1.1.trans ht.1.le, ht.2.le.trans hx_le_Tref⟩
            rw [abs_of_nonpos (by linarith [ht.1])] at h1
            have h2 := hbomb_ref_lip t x (htm_mem.1.1.trans ht.1.le) ht.2.le hx_le_Tref
            have htri : dist (S_ref.bomb x) (S_ref.traj₁ t_m) ≤
                dist (S_ref.bomb x) (S_ref.bomb t) + dist (S_ref.traj₁ t) (S_ref.traj₁ t_m) := by
              rw [heq]; exact dist_triangle _ _ _
            rw [dist_comm (S_ref.bomb x) (S_ref.bomb t),
              dist_comm (S_ref.traj₁ t) (S_ref.traj₁ t_m)] at htri
            have hproj := inner_sub_le_dist (u := e₁) (p := S_ref.bomb x) (q := S_ref.traj₁ t_m) he₁
            rw [← hr₁_tm_eq, ← heq_r₁] at hproj htri h1
            rw [hbx_inner₁] at hproj
            dsimp only [I_ref] at h1
            linarith only [h1, h2, htri, hproj, hr₂_tm, hstrict, hx₁_nn]
          -- Hence in `I_ref`, the bomb stayed stationary on `[t_m, x]`.
          have hbm_const : S_ref.bomb t_m = S_ref.bomb x :=
            S_ref.bomb_const_of_no_robot t_m x htm_mem.1.1 htm_lt_x.le hx_le_Tref fun t ht ↦
              ⟨hno₁_ref_after t ht,
               (hno₂_ref t ⟨htm_mem.1.1.trans ht.1.le, ht.2.le.trans hx_le_Tref⟩).2⟩
          have hbm_adv_tm : S_adv.bomb t_m = S_ref.bomb x :=
            (hagree t_m ⟨htm_mem.1.1, le_rfl⟩).2.symm.trans hbm_const
          -- Neither robot in `I_adv` can reach `S_ref.bomb x` during `[t_m, T_cap)`!
          have hno_reach : ∀ t ∈ Set.Ico t_m T_cap,
              S_adv.traj₁ t ≠ S_ref.bomb x ∧ S_adv.traj₂ t ≠ S_ref.bomb x := by
            intro t ht
            have ht_lt_x : t < x := lt_of_lt_of_le ht.2 hT_cap_le_x
            have hr₂_t : inner ℝ e₁ (S_adv.traj₂ t) < x₁ := by
              have := hr₂_proj t ⟨htm_mem.1.1.trans ht.1, ht.2.le.trans hT_cap_le_adv⟩
              linarith
            have hr₁_t : inner ℝ e₁ (S_adv.traj₁ t) < x₁ := by
              have hlip := S_adv.traj₁_lip t_m ⟨htm_mem.1.1, htm_mem.1.2.trans hT_cap_le_adv⟩ t
                ⟨htm_mem.1.1.trans ht.1, ht.2.le.trans hT_cap_le_adv⟩
              rw [abs_of_nonpos (by linarith [ht.1]), dist_comm] at hlip
              have hproj :=
                inner_sub_le_dist (u := e₁) (p := S_adv.traj₁ t) (q := S_adv.traj₁ t_m) he₁
              rw [← heq_r₁] at hproj hlip
              dsimp only [I_adv] at hlip
              nlinarith only [hproj, hlip, hr₂_tm, ht.1, ht_lt_x, hv₁_lt_one, hx₁_nn]
            constructor <;> intro heq
            · rw [heq, hbx_inner₁] at hr₁_t; exact lt_irrefl _ hr₁_t
            · rw [heq, hbx_inner₁] at hr₂_t; exact lt_irrefl _ hr₂_t
          -- Therefore neither robot touches `S_adv.bomb` on `[t_m, T_cap)`.
          have hno_touch_after : ∀ t ∈ Set.Ico t_m T_cap,
              S_adv.traj₁ t ≠ S_adv.bomb t ∧ S_adv.traj₂ t ≠ S_adv.bomb t := by
            let U : Set ℝ := { t ∈ Set.Icc t_m T_cap |
              S_adv.traj₁ t = S_adv.bomb t ∨ S_adv.traj₂ t = S_adv.bomb t }
            have hU_closed : IsClosed U := by
              have h1 := isClosed_eq_on_Icc
                (S_adv.traj₁_continuousOn.mono (Set.Icc_subset_Icc htm_mem.1.1 hT_cap_le_adv))
                (S_adv.bomb_continuousOn.mono (Set.Icc_subset_Icc htm_mem.1.1 hT_cap_le_adv))
              have h2 := isClosed_eq_on_Icc
                (S_adv.traj₂_continuousOn.mono (Set.Icc_subset_Icc htm_mem.1.1 hT_cap_le_adv))
                (S_adv.bomb_continuousOn.mono (Set.Icc_subset_Icc htm_mem.1.1 hT_cap_le_adv))
              have heq : U = { t ∈ Set.Icc t_m T_cap | S_adv.traj₁ t = S_adv.bomb t } ∪
                  { t ∈ Set.Icc t_m T_cap | S_adv.traj₂ t = S_adv.bomb t } := by
                ext t; simp [U]
              rw [heq]; exact h1.union h2
            intro t ht
            by_contra hbad
            have htU : t ∈ U := ⟨⟨ht.1, ht.2.le⟩, by tauto⟩
            have hU_ne : U.Nonempty := ⟨t, htU⟩
            have hU_bdd : BddBelow U := ⟨t_m, fun s hs ↦ hs.1.1⟩
            let tu : ℝ := sInf U
            have htu_mem : tu ∈ U := hU_closed.csInf_mem hU_ne hU_bdd
            have htu_le_t : tu ≤ t := csInf_le hU_bdd htU
            have htu_lt_cap : tu < T_cap := lt_of_le_of_lt htu_le_t ht.2
            have hconst_tu : S_adv.bomb t_m = S_adv.bomb tu :=
              S_adv.bomb_const_of_no_robot t_m tu htm_mem.1.1 htu_mem.1.1
                (htu_mem.1.2.trans hT_cap_le_adv) fun s hs ↦ by
                  constructor <;> intro heq <;>
                    (have hle : tu ≤ s := csInf_le hU_bdd
                       ⟨⟨hs.1.le, hs.2.le.trans htu_mem.1.2⟩, by tauto⟩;
                     linarith [hs.2])
            have hbu_eq : S_adv.bomb tu = S_ref.bomb x := hconst_tu.symm.trans hbm_adv_tm
            have hnr := hno_reach tu ⟨htu_mem.1.1, htu_lt_cap⟩
            rcases htu_mem.2 with h1 | h2
            · exact hnr.1 (h1.trans hbu_eq)
            · exact hnr.2 (h2.trans hbu_eq)
          have hconst_cap : S_adv.bomb t_m = S_adv.bomb T_cap :=
            S_adv.bomb_const_of_no_robot t_m T_cap htm_mem.1.1 htm_mem.1.2 hT_cap_le_adv
              fun t ht ↦ hno_touch_after t ⟨ht.1.le, ht.2⟩
          have hb_cap : S_adv.bomb T_cap = S_ref.bomb x := hconst_cap.symm.trans hbm_adv_tm
          have hx_le : x ≤ S_adv.time := by
            by_contra hlt
            have hTadv_lt : S_adv.time < x := lt_of_not_ge hlt
            have hTcap_eq : T_cap = S_adv.time := min_eq_right hTadv_lt.le
            have hdel := S_adv.delivered
            rw [← hTcap_eq, hb_cap] at hdel
            dsimp only [I_adv] at hdel
            linarith
          have hTcap_eq : T_cap = x := min_eq_left hx_le
          refine ⟨hx_le, hTcap_eq ▸ hb_cap, fun t ht ↦ ?_⟩
          rcases lt_or_ge t t_m with hlt | hge
          · exact (hno_before t ⟨ht.1, hlt⟩).2
          · exact (hno_touch_after t ⟨hge, hTcap_eq.symm ▸ ht.2⟩).2
    rcases hstep3 with ⟨hx_le_Tadv, hbx_adv, hno₂_before_x⟩
    -- Step 4: Analyze whether robot 2 ever acquires the bomb on `[0, S_adv.time]`.
    have hc_adv : S_adv.time ≤ c * ((x ^ 2 + x + 2) / (x + 2)) := by
      simpa [hopt_adv] using hc I_adv
    let S₂ : Set ℝ := { t ∈ Set.Icc 0 S_adv.time | S_adv.traj₂ t = S_adv.bomb t }
    have hS₂_closed : IsClosed S₂ :=
      isClosed_eq_on_Icc S_adv.traj₂_continuousOn S_adv.bomb_continuousOn
    by_cases hS₂_empty : S₂ = ∅
    · -- No cooperation: bomb is `v₁`-Lipschitz on `[0, S_adv.time]`, so `S_adv.time ≥ 1 + x`.
      have hlip :=
        S_adv.bomb_lip₁_of_no_r₂ 0 S_adv.time le_rfl S_adv.time_nonneg le_rfl fun t ht heq ↦ by
        have : t ∈ S₂ := ⟨⟨ht.1.le, ht.2.le⟩, heq⟩
        rw [hS₂_empty] at this
        exact this
      rw [S_adv.bomb_zero, dist_comm] at hlip
      have hdel := S_adv.delivered
      dsimp only [I_adv] at hdel hlip
      have hT_ge : 1 + x ≤ S_adv.time := by
        have h1 : 1 ≤ v₁ * S_adv.time := by linarith
        dsimp only [v₁] at h1
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)] at h1
        linarith
      have hdiv : (1 + x) / ((x ^ 2 + x + 2) / (x + 2)) ≤ c := by
        rw [div_le_iff₀ hopt_pos]
        linarith
      exact (min_le_left _ _).trans hdiv
    · -- Cooperation: robot 2 first acquires the bomb at `t_acq = x + t ≥ x`.
      have hS₂_ne : S₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hS₂_empty
      have hS₂_bdd : BddBelow S₂ := ⟨0, fun t ht ↦ ht.1.1⟩
      let t_acq : ℝ := sInf S₂
      have ht_acq_mem : t_acq ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
      have hx_le_tacq : x ≤ t_acq := by
        by_contra hlt
        exact hno₂_before_x t_acq ⟨ht_acq_mem.1.1, lt_of_not_ge hlt⟩ ht_acq_mem.2
      let t : ℝ := t_acq - x
      have ht_nn : 0 ≤ t := sub_nonneg.mpr hx_le_tacq
      let Q : Plane := S_adv.bomb t_acq
      let x₂ : ℝ := inner ℝ e₁ Q
      let y₂ : ℝ := inner ℝ e₂ Q
      -- Bound `dist (S_adv.bomb x) Q ≤ v₁ * t` since robot 2 didn't touch the bomb on `(x, t_acq)`.
      have hbomb_xt : dist (S_ref.bomb x) Q ≤ v₁ * t := by
        rw [← hbx_adv]
        exact S_adv.bomb_lip₁_of_no_r₂ x t_acq hx.le hx_le_tacq ht_acq_mem.1.2 fun s hs heq ↦ by
          have hle : t_acq ≤ s :=
            csInf_le hS₂_bdd ⟨⟨hx.le.trans hs.1.le, hs.2.le.trans ht_acq_mem.1.2⟩, heq⟩
          linarith [hs.2]
      have hx₂_lb : -t ≤ x₂ := by
        have hproj := inner_sub_le_dist (u := e₁) (p := S_ref.bomb x) (q := Q) he₁
        rw [hbx_inner₁] at hproj
        change x₁ - x₂ ≤ dist (S_ref.bomb x) Q at hproj
        nlinarith only [hproj, hbomb_xt, hx₁_nn, hv₁_le_one, ht_nn]
      have hx₂_ub : x₂ ≤ t := by
        have hproj := hr₂_proj t_acq ht_acq_mem.1
        rw [ht_acq_mem.2] at hproj
        dsimp only [x₂, Q, t]
        linarith
      have hx₂_abs : |x₂| ≤ t := abs_le.mpr ⟨hx₂_lb, hx₂_ub⟩
      have hy₂_abs : |y₂| ≤ v₁ * t := by
        have h1 := inner_sub_le_dist (u := e₂) (p := Q) (q := S_ref.bomb x) he₂
        have h2 := inner_sub_le_dist (u := e₂) (p := S_ref.bomb x) (q := Q) he₂
        rw [hbx_inner₂] at h1 h2
        rw [dist_comm] at h1
        change y₂ - 0 ≤ dist (S_ref.bomb x) Q at h1
        change 0 - y₂ ≤ dist (S_ref.bomb x) Q at h2
        exact abs_le.mpr ⟨by linarith only [h2, hbomb_xt], by linarith only [h1, hbomb_xt]⟩
      -- Norm bound `‖Q‖ ≤ t * √(1 + v₁^2)`.
      have hQ_norm : ‖Q‖ ≤ t * Real.sqrt (1 + v₁ ^ 2) := by
        have hpyth := norm_sq_eq_inner_sq_add he₁ he₂ he₁₂ Q
        have hsq1 : x₂ ^ 2 ≤ t ^ 2 := by nlinarith only [abs_le.mp hx₂_abs]
        have hsq2 : y₂ ^ 2 ≤ (v₁ * t) ^ 2 := by nlinarith only [abs_le.mp hy₂_abs]
        have hQ_sq : ‖Q‖ ^ 2 ≤ (t * Real.sqrt (1 + v₁ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          change ‖Q‖ ^ 2 = x₂ ^ 2 + y₂ ^ 2 at hpyth
          nlinarith only [hpyth, hsq1, hsq2]
        nlinarith only [hQ_sq, norm_nonneg Q, mul_nonneg ht_nn (Real.sqrt_nonneg (1 + v₁ ^ 2))]
      -- Two lower bounds on `S_adv.time`: `x + t` and `x + t + (1 - ‖Q‖)`.
      have hlb₁ : x + t ≤ S_adv.time := by dsimp only [t]; linarith only [ht_acq_mem.1.2]
      have hlb₂ : x + t + (1 - t * Real.sqrt (1 + v₁ ^ 2)) ≤ S_adv.time := by
        have hlip := S_adv.bomb_lip_max t_acq ht_acq_mem.1 S_adv.time ⟨S_adv.time_nonneg, le_rfl⟩
        rw [max_eq_right hv₁_le_one, abs_of_nonpos (by linarith only [ht_acq_mem.1.2])] at hlip
        have htri : dist (S_adv.bomb S_adv.time) 0 ≤ dist (S_adv.bomb S_adv.time) Q + ‖Q‖ := by
          simpa [dist_zero_right] using dist_triangle (S_adv.bomb S_adv.time) Q 0
        rw [dist_comm (S_adv.bomb S_adv.time) Q] at htri
        have hdel := S_adv.delivered
        dsimp only [I_adv] at hdel hlip
        change dist Q (S_adv.bomb S_adv.time) ≤ 1 * -(t_acq - S_adv.time) at hlip
        change 1 ≤ dist (S_adv.bomb S_adv.time) 0 at hdel
        have htx : x + t = t_acq := by dsimp only [t]; ring
        linarith only [hlip, htri, hdel, hQ_norm, htx]
      -- Balance the two bounds at `t = 1 / √(1 + v₁^2)`.
      have hsqrt_pos : 0 < Real.sqrt (1 + v₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_gt1 : 1 < Real.sqrt (1 + v₁ ^ 2) := by
        rw [Real.lt_sqrt zero_le_one]; nlinarith
      have hT_lb : x + 1 / Real.sqrt (1 + v₁ ^ 2) ≤ S_adv.time := by
        rcases le_total (1 / Real.sqrt (1 + v₁ ^ 2)) t with hge | hle
        · linarith
        · have h1 : t * Real.sqrt (1 + v₁ ^ 2) ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hle
          have h2 : (Real.sqrt (1 + v₁ ^ 2) - 1) * t ≤
              (Real.sqrt (1 + v₁ ^ 2) - 1) * (1 / Real.sqrt (1 + v₁ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (by linarith)
          have h3 : (Real.sqrt (1 + v₁ ^ 2) - 1) * (1 / Real.sqrt (1 + v₁ ^ 2)) =
              1 - 1 / Real.sqrt (1 + v₁ ^ 2) := by
            have hs' : Real.sqrt (1 + v₁ ^ 2) ≠ 0 := hsqrt_pos.ne'
            field_simp
          linarith
      have hdiv : (x + 1 / Real.sqrt (1 + v₁ ^ 2)) / ((x ^ 2 + x + 2) / (x + 2)) ≤ c := by
        rw [div_le_iff₀ hopt_pos]
        linarith
      exact (min_le_right _ _).trans hdiv

/-- **Theorem 3.1 (`lm:oneaxis_lower`, `main.tex:248-315`)**:
Any online algorithm for the `OneAxis` model has competitive ratio at least `1.48102`. -/
public theorem theorem_oneaxis_lower (A : OneAxisAlg) (c : ℝ) (hc : A.HasCompetitiveRatio c) :
    (148102 / 100000 : ℝ) ≤ c := by
  let x : ℝ := 167696 / 100000
  have hx : 0 < x := by positivity
  have hmain := oneaxis_lower_for_x A c hc x hx
  have hopt_pos : 0 < (x ^ 2 + x + 2) / (x + 2) := by positivity
  have hb1 : (148102 / 100000 : ℝ) ≤ (1 + x) / ((x ^ 2 + x + 2) / (x + 2)) := by
    rw [le_div_iff₀ hopt_pos]; dsimp only [x]; norm_num
  have hb2 : (148102 / 100000 : ℝ) ≤
      (x + 1 / Real.sqrt (1 + (1 / (1 + x)) ^ 2)) / ((x ^ 2 + x + 2) / (x + 2)) := by
    rw [le_div_iff₀ hopt_pos]
    exact oneaxis_lower_numeric
  exact (le_min hb1 hb2).trans hmain

/-! ### Algorithm 2 (`alg:oneaxis`) and Theorem 3.2 (`lm:oneaxis_upper`) -/

/-- Radius-independent robot trajectory of Algorithm 2 (`alg:oneaxis`, `main.tex:319-325`):
move straight from `p` to `S` at speed `v`, then move North (`northVec`) at speed `v` forever. -/
public noncomputable def oneAxisTraj (S p : Plane) (v t : ℝ) : Plane :=
  let t₀ := dist p S / v
  if t ≤ t₀ then segTraj p S 0 t₀ t else S + (v * (t - t₀)) • northVec

/-- Radius-independent bomb trajectory of Algorithm 2: stays at `S` until the first robot arrives,
then moves North at the maximum progress achieved by either robot. -/
public noncomputable def oneAxisBomb (S p₁ p₂ : Plane) (v₁ v₂ t : ℝ) : Plane :=
  let prog₁ := v₁ * (t - dist p₁ S / v₁)
  let prog₂ := v₂ * (t - dist p₂ S / v₂)
  S + max 0 (max prog₁ prog₂) • northVec

private lemma oneAxisTraj_lip {S p : Plane} {v : ℝ} (hv : 0 < v) :
    ∀ t t' : ℝ, dist (oneAxisTraj S p v t) (oneAxisTraj S p v t') ≤ v * |t - t'| := by
  let t₀ := dist p S / v
  have ht₀_nn : 0 ≤ t₀ := div_nonneg dist_nonneg hv.le
  have hseg : ∀ a b : ℝ, dist (segTraj p S 0 t₀ a) (segTraj p S 0 t₀ b) ≤ v * |a - b| :=
    segTraj_lip hv.le ht₀_nn (by
      have hv' : v ≠ 0 := hv.ne'
      simp only [sub_zero, t₀]; rw [mul_div_cancel₀ _ hv'])
  have hray : ∀ a b : ℝ,
      dist (S + (v * (a - t₀)) • northVec) (S + (v * (b - t₀)) • northVec) ≤ v * |a - b| := by
    intro a b
    rw [dist_ray_points S northVec norm_northVec]
    have hsub : v * (a - t₀) - v * (b - t₀) = v * (a - b) := by ring
    rw [hsub, abs_mul, abs_of_pos hv]
  have hval_t₀ : segTraj p S 0 t₀ t₀ = S :=
    segTraj_right ht₀_nn fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  intro t t'
  unfold oneAxisTraj
  dsimp only
  change dist (if t ≤ t₀ then segTraj p S 0 t₀ t else S + (v * (t - t₀)) • northVec)
      (if t' ≤ t₀ then segTraj p S 0 t₀ t' else S + (v * (t' - t₀)) • northVec) ≤
    v * |t - t'|
  split_ifs with h1 h2 h2
  · exact hseg t t'
  · have ht'gt : t₀ < t' := lt_of_not_ge h2
    calc dist (segTraj p S 0 t₀ t) (S + (v * (t' - t₀)) • northVec)
        ≤ dist (segTraj p S 0 t₀ t) S + dist S (S + (v * (t' - t₀)) • northVec) :=
          dist_triangle _ _ _
      _ ≤ v * |t - t₀| + v * |t₀ - t'| := by
          have hA : dist (segTraj p S 0 t₀ t) S ≤ v * |t - t₀| := by
            simpa [hval_t₀] using hseg t t₀
          have hB : dist S (S + (v * (t' - t₀)) • northVec) ≤ v * |t₀ - t'| := by
            simpa using hray t₀ t'
          linarith
      _ = v * |t - t'| := by
          rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr ht'gt.le),
            abs_of_nonpos (sub_nonpos.mpr (h1.trans ht'gt.le))]
          ring
  · have htgt : t₀ < t := lt_of_not_ge h1
    calc dist (S + (v * (t - t₀)) • northVec) (segTraj p S 0 t₀ t')
        ≤ dist (S + (v * (t - t₀)) • northVec) S + dist S (segTraj p S 0 t₀ t') :=
          dist_triangle _ _ _
      _ ≤ v * |t - t₀| + v * |t₀ - t'| := by
          have hA : dist (S + (v * (t - t₀)) • northVec) S ≤ v * |t - t₀| := by
            simpa using hray t t₀
          have hB : dist S (segTraj p S 0 t₀ t') ≤ v * |t₀ - t'| := by
            simpa [hval_t₀] using hseg t₀ t'
          linarith
      _ = v * |t - t'| := by
          rw [abs_of_nonneg (sub_nonneg.mpr htgt.le), abs_of_nonneg (sub_nonneg.mpr h2),
            abs_of_nonneg (sub_nonneg.mpr (h2.trans htgt.le))]
          ring
  · exact hray t t'

/-- Delivery schedule produced by Algorithm 2 (`alg:oneaxis`) on instance `I`. -/
public noncomputable def oneAxisSchedule (I : Instance) : DeliverySchedule I :=
  let T : ℝ := min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂)
  have hT_nn : 0 ≤ T := le_min
    (div_nonneg (by linarith [I.dist₁_nonneg, I.radius_pos]) I.speed₁_pos.le)
    (div_nonneg (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos.le)
  let p₁ : ℝ → ℝ := fun t ↦ I.speed₁ * (t - I.dist₁ / I.speed₁)
  let p₂ : ℝ → ℝ := fun t ↦ I.speed₂ * (t - I.dist₂ / I.speed₂)
  { time := T
    time_nonneg := hT_nn
    traj₁ := oneAxisTraj I.source I.pos₁ I.speed₁
    traj₂ := oneAxisTraj I.source I.pos₂ I.speed₂
    bomb := oneAxisBomb I.source I.pos₁ I.pos₂ I.speed₁ I.speed₂
    traj₁_zero := by
      simp [oneAxisTraj, div_nonneg dist_nonneg I.speed₁_pos.le, segTraj_of_le le_rfl]
    traj₂_zero := by
      simp [oneAxisTraj, div_nonneg dist_nonneg I.speed₂_pos.le, segTraj_of_le le_rfl]
    bomb_zero := by
      unfold oneAxisBomb
      have h1 : I.speed₁ * (0 - dist I.pos₁ I.source / I.speed₁) ≤ 0 := by
        have : 0 ≤ dist I.pos₁ I.source / I.speed₁ := div_nonneg dist_nonneg I.speed₁_pos.le
        nlinarith [I.speed₁_pos]
      have h2 : I.speed₂ * (0 - dist I.pos₂ I.source / I.speed₂) ≤ 0 := by
        have : 0 ≤ dist I.pos₂ I.source / I.speed₂ := div_nonneg dist_nonneg I.speed₂_pos.le
        nlinarith [I.speed₂_pos]
      have hm : max 0 (max (I.speed₁ * (0 - dist I.pos₁ I.source / I.speed₁))
          (I.speed₂ * (0 - dist I.pos₂ I.source / I.speed₂))) = 0 :=
        max_eq_left (max_le h1 h2)
      dsimp only
      rw [hm]
      simp
    delivered := by
      unfold oneAxisBomb
      have hdist : dist (I.source + max 0 (max (p₁ T) (p₂ T)) • northVec) I.source =
          |max 0 (max (p₁ T) (p₂ T))| := by
        have h := dist_ray_points I.source northVec norm_northVec (max 0 (max (p₁ T) (p₂ T))) 0
        simpa using h
      change I.radius ≤ dist (I.source + max 0 (max (p₁ T) (p₂ T)) • northVec) I.source
      rw [hdist, abs_of_nonneg (le_max_left _ _)]
      rcases le_total ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) with h | h
      · have hT : T = (I.dist₁ + I.radius) / I.speed₁ := min_eq_left h
        have hp1 : p₁ T = I.radius := by
          dsimp only [p₁]; rw [hT]
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          field_simp; ring
        exact (hp1.symm.le.trans (le_max_left _ _)).trans (le_max_right _ _)
      · have hT : T = (I.dist₂ + I.radius) / I.speed₂ := min_eq_right h
        have hp2 : p₂ T = I.radius := by
          dsimp only [p₂]; rw [hT]
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          field_simp; ring
        exact (hp2.symm.le.trans (le_max_right _ _)).trans (le_max_right _ _)
    traj₁_lip := fun t _ t' _ ↦ oneAxisTraj_lip I.speed₁_pos t t'
    traj₂_lip := fun t _ t' _ ↦ oneAxisTraj_lip I.speed₂_pos t t'
    bomb_lip_max := fun t _ t' _ ↦ by
      unfold oneAxisBomb
      change dist (I.source + max 0 (max (p₁ t) (p₂ t)) • northVec)
        (I.source + max 0 (max (p₁ t') (p₂ t')) • northVec) ≤ max I.speed₁ I.speed₂ * |t - t'|
      rw [dist_ray_points I.source northVec norm_northVec]
      have hm1 : |max 0 (max (p₁ t) (p₂ t)) - max 0 (max (p₁ t') (p₂ t'))| ≤
          |max (p₁ t) (p₂ t) - max (p₁ t') (p₂ t')| := by
        simpa using abs_max_sub_max_le_max (0 : ℝ) (max (p₁ t) (p₂ t)) 0 (max (p₁ t') (p₂ t'))
      have hm2 : |max (p₁ t) (p₂ t) - max (p₁ t') (p₂ t')| ≤
          max |p₁ t - p₁ t'| |p₂ t - p₂ t'| :=
        abs_max_sub_max_le_max _ _ _ _
      have hp1 : |p₁ t - p₁ t'| = I.speed₁ * |t - t'| := by
        have : p₁ t - p₁ t' = I.speed₁ * (t - t') := by dsimp only [p₁]; ring
        rw [this, abs_mul, abs_of_pos I.speed₁_pos]
      have hp2 : |p₂ t - p₂ t'| = I.speed₂ * |t - t'| := by
        have : p₂ t - p₂ t' = I.speed₂ * (t - t') := by dsimp only [p₂]; ring
        rw [this, abs_mul, abs_of_pos I.speed₂_pos]
      rw [hp1, hp2] at hm2
      have hmax : max (I.speed₁ * |t - t'|) (I.speed₂ * |t - t'|) =
          max I.speed₁ I.speed₂ * |t - t'| := (max_mul_of_nonneg _ _ (abs_nonneg _)).symm
      linarith
    bomb_lip₁_of_no_r₂ := fun a b _ hab _ hno ↦ by
      -- On `(a, b)`, `p₂ t ≤ max 0 (p₁ t)`; by continuity/linearity, this holds at `a` and `b` too.
      have hle_open : ∀ t ∈ Set.Ioo a b, p₂ t ≤ max 0 (p₁ t) := by
        intro t ht
        by_contra hgt
        have hp2_gt : max 0 (p₁ t) < p₂ t := lt_of_not_ge hgt
        have hp2_pos : 0 < p₂ t := lt_of_le_of_lt (le_max_left _ _) hp2_gt
        have hp2_gt1 : p₁ t < p₂ t := lt_of_le_of_lt (le_max_right _ _) hp2_gt
        have ht_gt : dist I.pos₂ I.source / I.speed₂ < t := by
          dsimp only [p₂, Instance.dist₂_eq_dist] at hp2_pos
          nlinarith [I.speed₂_pos]
        have hnot : ¬ t ≤ dist I.pos₂ I.source / I.speed₂ := not_le.mpr ht_gt
        have hmax_eq : max 0 (max (p₁ t) (p₂ t)) = p₂ t := by
          rw [max_eq_right hp2_gt1.le, max_eq_right hp2_pos.le]
        exact hno t ht (by
          unfold oneAxisTraj oneAxisBomb
          simp only [hnot, ↓reduceIte]
          change I.source + p₂ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
          rw [hmax_eq])
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hle_a : p₂ a ≤ max 0 (p₁ a) := by
          by_contra hgt
          have hgap : 0 < p₂ a - max 0 (p₁ a) := sub_pos.mpr (lt_of_not_ge hgt)
          let δ := min ((b - a) / 2) ((p₂ a - max 0 (p₁ a)) / (2 * (I.speed₁ + I.speed₂)))
          have hδ_pos : 0 < δ := lt_min (by linarith)
            (div_pos hgap (by linarith [I.speed₁_pos, I.speed₂_pos]))
          have hδ_le1 : δ ≤ (b - a) / 2 := min_le_left _ _
          have hmem : a + δ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
          have h1 := hle_open (a + δ) hmem
          have hp2_diff : p₂ (a + δ) = p₂ a + I.speed₂ * δ := by dsimp only [p₂]; ring
          have hp1_diff : p₁ (a + δ) = p₁ a + I.speed₁ * δ := by dsimp only [p₁]; ring
          have hmax_diff : max 0 (p₁ (a + δ)) ≤ max 0 (p₁ a) + I.speed₁ * δ := by
            rw [hp1_diff]
            exact max_le (by linarith [le_max_left 0 (p₁ a), mul_pos I.speed₁_pos hδ_pos])
              (by linarith [le_max_right 0 (p₁ a)])
          have hδ_le : δ ≤ (p₂ a - max 0 (p₁ a)) / (2 * (I.speed₁ + I.speed₂)) := min_le_right _ _
          have hbound : (I.speed₁ + I.speed₂) * δ ≤ (p₂ a - max 0 (p₁ a)) / 2 := by
            have := (le_div_iff₀ (by linarith [I.speed₁_pos, I.speed₂_pos] :
              0 < 2 * (I.speed₁ + I.speed₂))).mp hδ_le
            linarith
          linarith [mul_pos I.speed₂_pos hδ_pos]
        have hle_b : p₂ b ≤ max 0 (p₁ b) := by
          by_contra hgt
          have hgap : 0 < p₂ b - max 0 (p₁ b) := sub_pos.mpr (lt_of_not_ge hgt)
          let δ := min ((b - a) / 2) ((p₂ b - max 0 (p₁ b)) / (2 * (I.speed₁ + I.speed₂)))
          have hδ_pos : 0 < δ := lt_min (by linarith)
            (div_pos hgap (by linarith [I.speed₁_pos, I.speed₂_pos]))
          have hδ_le1 : δ ≤ (b - a) / 2 := min_le_left _ _
          have hmem : b - δ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
          have h1 := hle_open (b - δ) hmem
          have hp2_diff : p₂ (b - δ) = p₂ b - I.speed₂ * δ := by dsimp only [p₂]; ring
          have hp1_diff : p₁ (b - δ) = p₁ b - I.speed₁ * δ := by dsimp only [p₁]; ring
          have hmax_diff : max 0 (p₁ (b - δ)) ≤ max 0 (p₁ b) := by
            rw [hp1_diff]
            have hsp : 0 < I.speed₁ * δ := mul_pos I.speed₁_pos hδ_pos
            exact max_le (le_max_left _ _) (by linarith [le_max_right 0 (p₁ b), hsp])
          have hδ_le : δ ≤ (p₂ b - max 0 (p₁ b)) / (2 * (I.speed₁ + I.speed₂)) := min_le_right _ _
          have hbound : I.speed₂ * δ ≤ (p₂ b - max 0 (p₁ b)) / 2 := by
            have := (le_div_iff₀ (by linarith [I.speed₁_pos, I.speed₂_pos] :
              0 < 2 * (I.speed₁ + I.speed₂))).mp hδ_le
            nlinarith [I.speed₁_pos, hδ_pos]
          linarith
        have hma : max 0 (max (p₁ a) (p₂ a)) = max 0 (p₁ a) := by
          rw [← max_assoc, max_eq_left hle_a]
        have hmb : max 0 (max (p₁ b) (p₂ b)) = max 0 (p₁ b) := by
          rw [← max_assoc, max_eq_left hle_b]
        unfold oneAxisBomb
        change dist (I.source + max 0 (max (p₁ a) (p₂ a)) • northVec)
          (I.source + max 0 (max (p₁ b) (p₂ b)) • northVec) ≤ I.speed₁ * (b - a)
        rw [hma, hmb, dist_ray_points I.source northVec norm_northVec]
        have hm : |max 0 (p₁ a) - max 0 (p₁ b)| ≤ |p₁ a - p₁ b| := by
          simpa using abs_max_sub_max_le_max (0 : ℝ) (p₁ a) 0 (p₁ b)
        have hd : |p₁ a - p₁ b| = I.speed₁ * (b - a) := by
          have : p₁ a - p₁ b = -(I.speed₁ * (b - a)) := by dsimp only [p₁]; ring
          rw [this, abs_neg, abs_of_nonneg (mul_nonneg I.speed₁_pos.le (sub_nonneg.mpr hab))]
        linarith
    bomb_lip₂_of_no_r₁ := fun a b _ hab _ hno ↦ by
      have hle_open : ∀ t ∈ Set.Ioo a b, p₁ t ≤ max 0 (p₂ t) := by
        intro t ht
        by_contra hgt
        have hp1_gt : max 0 (p₂ t) < p₁ t := lt_of_not_ge hgt
        have hp1_pos : 0 < p₁ t := lt_of_le_of_lt (le_max_left _ _) hp1_gt
        have hp1_gt2 : p₂ t < p₁ t := lt_of_le_of_lt (le_max_right _ _) hp1_gt
        have ht_gt : dist I.pos₁ I.source / I.speed₁ < t := by
          dsimp only [p₁, Instance.dist₁_eq_dist] at hp1_pos
          nlinarith [I.speed₁_pos]
        have hnot : ¬ t ≤ dist I.pos₁ I.source / I.speed₁ := not_le.mpr ht_gt
        have hmax_eq : max 0 (max (p₁ t) (p₂ t)) = p₁ t := by
          rw [max_eq_left hp1_gt2.le, max_eq_right hp1_pos.le]
        exact hno t ht (by
          unfold oneAxisTraj oneAxisBomb
          simp only [hnot, ↓reduceIte]
          change I.source + p₁ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
          rw [hmax_eq])
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hle_a : p₁ a ≤ max 0 (p₂ a) := by
          by_contra hgt
          have hgap : 0 < p₁ a - max 0 (p₂ a) := sub_pos.mpr (lt_of_not_ge hgt)
          let δ := min ((b - a) / 2) ((p₁ a - max 0 (p₂ a)) / (2 * (I.speed₁ + I.speed₂)))
          have hδ_pos : 0 < δ := lt_min (by linarith)
            (div_pos hgap (by linarith [I.speed₁_pos, I.speed₂_pos]))
          have hδ_le1 : δ ≤ (b - a) / 2 := min_le_left _ _
          have hmem : a + δ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
          have h1 := hle_open (a + δ) hmem
          have hp1_diff : p₁ (a + δ) = p₁ a + I.speed₁ * δ := by dsimp only [p₁]; ring
          have hp2_diff : p₂ (a + δ) = p₂ a + I.speed₂ * δ := by dsimp only [p₂]; ring
          have hmax_diff : max 0 (p₂ (a + δ)) ≤ max 0 (p₂ a) + I.speed₂ * δ := by
            rw [hp2_diff]
            exact max_le (by linarith [le_max_left 0 (p₂ a), mul_pos I.speed₂_pos hδ_pos])
              (by linarith [le_max_right 0 (p₂ a)])
          have hδ_le : δ ≤ (p₁ a - max 0 (p₂ a)) / (2 * (I.speed₁ + I.speed₂)) := min_le_right _ _
          have hbound : (I.speed₁ + I.speed₂) * δ ≤ (p₁ a - max 0 (p₂ a)) / 2 := by
            have := (le_div_iff₀ (by linarith [I.speed₁_pos, I.speed₂_pos] :
              0 < 2 * (I.speed₁ + I.speed₂))).mp hδ_le
            linarith
          linarith [mul_pos I.speed₁_pos hδ_pos]
        have hle_b : p₁ b ≤ max 0 (p₂ b) := by
          by_contra hgt
          have hgap : 0 < p₁ b - max 0 (p₂ b) := sub_pos.mpr (lt_of_not_ge hgt)
          let δ := min ((b - a) / 2) ((p₁ b - max 0 (p₂ b)) / (2 * (I.speed₁ + I.speed₂)))
          have hδ_pos : 0 < δ := lt_min (by linarith)
            (div_pos hgap (by linarith [I.speed₁_pos, I.speed₂_pos]))
          have hδ_le1 : δ ≤ (b - a) / 2 := min_le_left _ _
          have hmem : b - δ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
          have h1 := hle_open (b - δ) hmem
          have hp1_diff : p₁ (b - δ) = p₁ b - I.speed₁ * δ := by dsimp only [p₁]; ring
          have hp2_diff : p₂ (b - δ) = p₂ b - I.speed₂ * δ := by dsimp only [p₂]; ring
          have hmax_diff : max 0 (p₂ (b - δ)) ≤ max 0 (p₂ b) := by
            rw [hp2_diff]
            have hsp : 0 < I.speed₂ * δ := mul_pos I.speed₂_pos hδ_pos
            exact max_le (le_max_left _ _) (by linarith [le_max_right 0 (p₂ b), hsp])
          have hδ_le : δ ≤ (p₁ b - max 0 (p₂ b)) / (2 * (I.speed₁ + I.speed₂)) := min_le_right _ _
          have hbound : I.speed₁ * δ ≤ (p₁ b - max 0 (p₂ b)) / 2 := by
            have := (le_div_iff₀ (by linarith [I.speed₁_pos, I.speed₂_pos] :
              0 < 2 * (I.speed₁ + I.speed₂))).mp hδ_le
            nlinarith [I.speed₂_pos, hδ_pos]
          linarith
        have hma : max 0 (max (p₁ a) (p₂ a)) = max 0 (p₂ a) := by
          rw [max_comm (p₁ a) (p₂ a), ← max_assoc, max_eq_left hle_a]
        have hmb : max 0 (max (p₁ b) (p₂ b)) = max 0 (p₂ b) := by
          rw [max_comm (p₁ b) (p₂ b), ← max_assoc, max_eq_left hle_b]
        unfold oneAxisBomb
        change dist (I.source + max 0 (max (p₁ a) (p₂ a)) • northVec)
          (I.source + max 0 (max (p₁ b) (p₂ b)) • northVec) ≤ I.speed₂ * (b - a)
        rw [hma, hmb, dist_ray_points I.source northVec norm_northVec]
        have hm : |max 0 (p₂ a) - max 0 (p₂ b)| ≤ |p₂ a - p₂ b| := by
          simpa using abs_max_sub_max_le_max (0 : ℝ) (p₂ a) 0 (p₂ b)
        have hd : |p₂ a - p₂ b| = I.speed₂ * (b - a) := by
          have : p₂ a - p₂ b = -(I.speed₂ * (b - a)) := by dsimp only [p₂]; ring
          rw [this, abs_neg, abs_of_nonneg (mul_nonneg I.speed₂_pos.le (sub_nonneg.mpr hab))]
        linarith
    bomb_const_of_no_robot := fun a b _ hab _ hno ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hnp : ∀ t ∈ Set.Ioo a b, p₁ t ≤ 0 ∧ p₂ t ≤ 0 := by
          intro t ht
          constructor <;> by_contra hpos
          · have hp1_pos : 0 < p₁ t := lt_of_not_ge hpos
            rcases le_total (p₁ t) (p₂ t) with hle | hge
            · have hp2_pos : 0 < p₂ t := lt_of_lt_of_le hp1_pos hle
              have ht_gt : dist I.pos₂ I.source / I.speed₂ < t := by
                dsimp only [p₂, Instance.dist₂_eq_dist] at hp2_pos; nlinarith [I.speed₂_pos]
              have hnot : ¬ t ≤ dist I.pos₂ I.source / I.speed₂ := not_le.mpr ht_gt
              have hmax : max 0 (max (p₁ t) (p₂ t)) = p₂ t := by
                rw [max_eq_right hle, max_eq_right hp2_pos.le]
              exact (hno t ht).2 (by
                unfold oneAxisTraj oneAxisBomb; simp only [hnot, ↓reduceIte]
                change I.source + p₂ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
                rw [hmax])
            · have ht_gt : dist I.pos₁ I.source / I.speed₁ < t := by
                dsimp only [p₁, Instance.dist₁_eq_dist] at hp1_pos; nlinarith [I.speed₁_pos]
              have hnot : ¬ t ≤ dist I.pos₁ I.source / I.speed₁ := not_le.mpr ht_gt
              have hmax : max 0 (max (p₁ t) (p₂ t)) = p₁ t := by
                rw [max_eq_left hge, max_eq_right hp1_pos.le]
              exact (hno t ht).1 (by
                unfold oneAxisTraj oneAxisBomb; simp only [hnot, ↓reduceIte]
                change I.source + p₁ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
                rw [hmax])
          · have hp2_pos : 0 < p₂ t := lt_of_not_ge hpos
            rcases le_total (p₁ t) (p₂ t) with hle | hge
            · have ht_gt : dist I.pos₂ I.source / I.speed₂ < t := by
                dsimp only [p₂, Instance.dist₂_eq_dist] at hp2_pos; nlinarith [I.speed₂_pos]
              have hnot : ¬ t ≤ dist I.pos₂ I.source / I.speed₂ := not_le.mpr ht_gt
              have hmax : max 0 (max (p₁ t) (p₂ t)) = p₂ t := by
                rw [max_eq_right hle, max_eq_right hp2_pos.le]
              exact (hno t ht).2 (by
                unfold oneAxisTraj oneAxisBomb; simp only [hnot, ↓reduceIte]
                change I.source + p₂ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
                rw [hmax])
            · have hp1_pos : 0 < p₁ t := lt_of_lt_of_le hp2_pos hge
              have ht_gt : dist I.pos₁ I.source / I.speed₁ < t := by
                dsimp only [p₁, Instance.dist₁_eq_dist] at hp1_pos; nlinarith [I.speed₁_pos]
              have hnot : ¬ t ≤ dist I.pos₁ I.source / I.speed₁ := not_le.mpr ht_gt
              have hmax : max 0 (max (p₁ t) (p₂ t)) = p₁ t := by
                rw [max_eq_left hge, max_eq_right hp1_pos.le]
              exact (hno t ht).1 (by
                unfold oneAxisTraj oneAxisBomb; simp only [hnot, ↓reduceIte]
                change I.source + p₁ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
                rw [hmax])
        -- Since `p₁, p₂` are strictly increasing linear functions and `≤ 0` on `(a, b)`,
        -- they are `≤ 0` at `a` and `b`!
        have hb1 : p₁ b ≤ 0 := by
          by_contra hpos
          have h1 : 0 < p₁ b := lt_of_not_ge hpos
          let δ := min ((b - a) / 2) (p₁ b / (2 * I.speed₁))
          have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos h1 (by linarith [I.speed₁_pos]))
          have hmem : b - δ ∈ Set.Ioo a b :=
            ⟨by linarith [min_le_left ((b - a) / 2) (p₁ b / (2 * I.speed₁))], by linarith⟩
          have hle := (hnp (b - δ) hmem).1
          have hdiff : p₁ (b - δ) = p₁ b - I.speed₁ * δ := by dsimp only [p₁]; ring
          have hδ_le : I.speed₁ * δ ≤ p₁ b / 2 := by
            have := (le_div_iff₀ (by linarith [I.speed₁_pos] : 0 < 2 * I.speed₁)).mp
              (min_le_right ((b - a) / 2) (p₁ b / (2 * I.speed₁)))
            linarith
          linarith
        have hb2 : p₂ b ≤ 0 := by
          by_contra hpos
          have h2 : 0 < p₂ b := lt_of_not_ge hpos
          let δ := min ((b - a) / 2) (p₂ b / (2 * I.speed₂))
          have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos h2 (by linarith [I.speed₂_pos]))
          have hmem : b - δ ∈ Set.Ioo a b :=
            ⟨by linarith [min_le_left ((b - a) / 2) (p₂ b / (2 * I.speed₂))], by linarith⟩
          have hle := (hnp (b - δ) hmem).2
          have hdiff : p₂ (b - δ) = p₂ b - I.speed₂ * δ := by dsimp only [p₂]; ring
          have hδ_le : I.speed₂ * δ ≤ p₂ b / 2 := by
            have := (le_div_iff₀ (by linarith [I.speed₂_pos] : 0 < 2 * I.speed₂)).mp
              (min_le_right ((b - a) / 2) (p₂ b / (2 * I.speed₂)))
            linarith
          linarith
        have ha1 : p₁ a ≤ 0 := by
          have : p₁ a ≤ p₁ b := by dsimp only [p₁]; nlinarith [I.speed₁_pos]
          linarith
        have ha2 : p₂ a ≤ 0 := by
          have : p₂ a ≤ p₂ b := by dsimp only [p₂]; nlinarith [I.speed₂_pos]
          linarith
        unfold oneAxisBomb
        change I.source + max 0 (max (p₁ a) (p₂ a)) • northVec =
          I.source + max 0 (max (p₁ b) (p₂ b)) • northVec
        rw [max_eq_left (max_le ha1 ha2), max_eq_left (max_le hb1 hb2)] }

/-- Delivery time of `oneAxisSchedule I`. -/
@[simp]
public lemma oneAxisSchedule_time (I : Instance) :
    (oneAxisSchedule I).time =
      min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) := by rfl

private lemma oneAxisBomb_eq_solo₁ {I : Instance} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hno : ∀ t ∈ Set.Ico 0 t₀, oneAxisTraj I.source I.pos₂ I.speed₂ t ≠
      oneAxisBomb I.source I.pos₁ I.pos₂ I.speed₁ I.speed₂ t) :
    ∀ t ∈ Set.Icc 0 t₀,
      oneAxisBomb I.source I.pos₁ I.pos₂ I.speed₁ I.speed₂ t =
        I.source + max 0 (I.speed₁ * (t - I.dist₁ / I.speed₁)) • northVec := by
  let p₁ : ℝ → ℝ := fun t ↦ I.speed₁ * (t - I.dist₁ / I.speed₁)
  let p₂ : ℝ → ℝ := fun t ↦ I.speed₂ * (t - I.dist₂ / I.speed₂)
  have hle_Ico : ∀ t ∈ Set.Ico 0 t₀, p₂ t ≤ max 0 (p₁ t) := by
    intro t ht
    by_contra hgt
    have hp2_gt : max 0 (p₁ t) < p₂ t := lt_of_not_ge hgt
    have hp2_pos : 0 < p₂ t := lt_of_le_of_lt (le_max_left _ _) hp2_gt
    have hp2_gt1 : p₁ t < p₂ t := lt_of_le_of_lt (le_max_right _ _) hp2_gt
    have ht_gt : dist I.pos₂ I.source / I.speed₂ < t := by
      dsimp only [p₂, Instance.dist₂_eq_dist] at hp2_pos; nlinarith [I.speed₂_pos]
    have hnot : ¬ t ≤ dist I.pos₂ I.source / I.speed₂ := not_le.mpr ht_gt
    have hmax_eq : max 0 (max (p₁ t) (p₂ t)) = p₂ t := by
      rw [max_eq_right hp2_gt1.le, max_eq_right hp2_pos.le]
    exact hno t ht (by
      unfold oneAxisTraj oneAxisBomb; simp only [hnot, ↓reduceIte]
      change I.source + p₂ t • northVec = I.source + max 0 (max (p₁ t) (p₂ t)) • northVec
      rw [hmax_eq])
  intro t ht
  have hle : p₂ t ≤ max 0 (p₁ t) := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le ht₀ with h0 | ht_pos
      · rw [← h0]
        have hp2_0 : p₂ 0 ≤ 0 := by
          dsimp only [p₂]
          have : 0 ≤ I.dist₂ / I.speed₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
          nlinarith [I.speed₂_pos]
        exact hp2_0.trans (le_max_left _ _)
      · by_contra hgt
        have hgap : 0 < p₂ t - max 0 (p₁ t) := sub_pos.mpr (lt_of_not_ge hgt)
        let δ := min (t / 2) ((p₂ t - max 0 (p₁ t)) / (2 * (I.speed₁ + I.speed₂)))
        have hδ_pos : 0 < δ := lt_min (by linarith)
          (div_pos hgap (by linarith [I.speed₁_pos, I.speed₂_pos]))
        have hδ_le1 : δ ≤ t / 2 := min_le_left _ _
        have hδ_le2 : δ ≤ (p₂ t - max 0 (p₁ t)) / (2 * (I.speed₁ + I.speed₂)) := min_le_right _ _
        have hmem : t - δ ∈ Set.Ico 0 t := ⟨by linarith, by linarith⟩
        have h1 := hle_Ico (t - δ) hmem
        have hp2_diff : p₂ (t - δ) = p₂ t - I.speed₂ * δ := by dsimp only [p₂]; ring
        have hp1_diff : p₁ (t - δ) = p₁ t - I.speed₁ * δ := by dsimp only [p₁]; ring
        have hmax_diff : max 0 (p₁ (t - δ)) ≤ max 0 (p₁ t) := by
          rw [hp1_diff]
          have hsp : 0 < I.speed₁ * δ := mul_pos I.speed₁_pos hδ_pos
          exact max_le (le_max_left _ _) (by linarith [le_max_right 0 (p₁ t), hsp])
        have hbound : I.speed₂ * δ ≤ (p₂ t - max 0 (p₁ t)) / 2 := by
          have := (le_div_iff₀ (by linarith [I.speed₁_pos, I.speed₂_pos] :
            0 < 2 * (I.speed₁ + I.speed₂))).mp hδ_le2
          nlinarith [I.speed₁_pos, hδ_pos]
        linarith
    · exact hle_Ico t ⟨ht.1, hlt⟩
  unfold oneAxisBomb
  change I.source + max 0 (max (p₁ t) (p₂ t)) • northVec = I.source + max 0 (p₁ t) • northVec
  rw [← max_assoc, max_eq_left hle]

/-- **Algorithm 2 (`alg:oneaxis`, `main.tex:319-325`)** packaged as a genuine `OneAxisAlg`. -/
public noncomputable def oneAxisAlg : OneAxisAlg where
  run := oneAxisSchedule
  causal₁ := fun I I' hS _ hp₁ hv₁ t₀ ht₀ _ _ hnoI hnoI' t ht ↦ by
    have htraj : oneAxisTraj I.source I.pos₁ I.speed₁ t =
        oneAxisTraj I'.source I'.pos₁ I'.speed₁ t := by
      rw [hS, hp₁, hv₁]
    have hbI := oneAxisBomb_eq_solo₁ ht₀ (fun s hs ↦ (hnoI s hs).2) t ht
    have hbI' := oneAxisBomb_eq_solo₁ ht₀ (fun s hs ↦ (hnoI' s hs).2) t ht
    refine ⟨htraj, ?_⟩
    change oneAxisBomb I.source I.pos₁ I.pos₂ I.speed₁ I.speed₂ t =
      oneAxisBomb I'.source I'.pos₁ I'.pos₂ I'.speed₁ I'.speed₂ t
    have hd₁ : I.dist₁ = I'.dist₁ := by simp [Instance.dist₁_eq_dist, hS, hp₁]
    rw [hbI, hbI', hS, hv₁, hd₁]
  causal₂ := fun I I' hS _ hp₂ hv₂ t₀ ht₀ _ _ hnoI hnoI' t ht ↦ by
    have htraj : oneAxisTraj I.source I.pos₂ I.speed₂ t =
        oneAxisTraj I'.source I'.pos₂ I'.speed₂ t := by
      rw [hS, hp₂, hv₂]
    have hcomm : ∀ (J : Instance) s,
        oneAxisBomb J.source J.pos₁ J.pos₂ J.speed₁ J.speed₂ s =
        oneAxisBomb J.swap.source J.swap.pos₁ J.swap.pos₂ J.swap.speed₁ J.swap.speed₂ s := by
      intro J s; unfold oneAxisBomb; simp [max_comm]
    have hbI := oneAxisBomb_eq_solo₁ (I := I.swap) ht₀ (fun s hs ↦ by
      rw [← hcomm]; exact (hnoI s hs).2) t ht
    have hbI' := oneAxisBomb_eq_solo₁ (I := I'.swap) ht₀ (fun s hs ↦ by
      rw [← hcomm]; exact (hnoI' s hs).2) t ht
    refine ⟨htraj, ?_⟩
    change oneAxisBomb I.source I.pos₁ I.pos₂ I.speed₁ I.speed₂ t =
      oneAxisBomb I'.source I'.pos₁ I'.pos₂ I'.speed₁ I'.speed₂ t
    rw [hcomm I t, hcomm I' t, hbI, hbI']
    simp [Instance.dist₁_eq_dist, hS, hp₂, hv₂]

/-- **Remark (`main.tex:379-381`)**: Algorithm 2's trajectories `traj₁, traj₂, bomb` make zero use
of the critical distance `I.radius`, and hence apply identically to `VisibleBoundary`,
`DiscoverableBoundary`, and `InvisibleBoundary`. -/
public theorem oneAxisAlg_radius_independent (I I' : Instance)
    (hS : I.source = I'.source) (hp₁ : I.pos₁ = I'.pos₁) (hp₂ : I.pos₂ = I'.pos₂)
    (hv₁ : I.speed₁ = I'.speed₁) (hv₂ : I.speed₂ = I'.speed₂) :
    (oneAxisAlg.run I).traj₁ = (oneAxisAlg.run I').traj₁ ∧
    (oneAxisAlg.run I).traj₂ = (oneAxisAlg.run I').traj₂ ∧
    (oneAxisAlg.run I).bomb = (oneAxisAlg.run I').bomb := by
  change oneAxisTraj I.source I.pos₁ I.speed₁ = oneAxisTraj I'.source I'.pos₁ I'.speed₁ ∧
    oneAxisTraj I.source I.pos₂ I.speed₂ = oneAxisTraj I'.source I'.pos₂ I'.speed₂ ∧
    oneAxisBomb I.source I.pos₁ I.pos₂ I.speed₁ I.speed₂ =
      oneAxisBomb I'.source I'.pos₁ I'.pos₂ I'.speed₁ I'.speed₂
  rw [hS, hp₁, hp₂, hv₁, hv₂]
  exact ⟨rfl, rfl, rfl⟩

/-- Core dimensionless inequality for Theorem 3.2 (`lm:oneaxis_upper`):
for `0 < r ≤ 1` and `0 ≤ x`,
`min (1 / r) (x + 1) ≤ ((5 + 4 * √2) / 7) * (1 + x * (1 - r) / (1 + r))`. -/
private lemma oneaxis_upper_core {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hx : 0 ≤ x) :
    min (1 / r) (x + 1) ≤ ((5 + 4 * Real.sqrt 2) / 7) * (1 + x * (1 - r) / (1 + r)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have h1r : 0 < 1 + r := by linarith
  have hc_pos : 0 < 4 * Real.sqrt 2 - 2 := by nlinarith
  -- Key SOS identity at `r = 1 / (x + 1)`:
  have hsos : 7 * (x + 1) * (x + 2) ≤ (5 + 4 * Real.sqrt 2) * (x ^ 2 + x + 2) := by
    have hdiff : (5 + 4 * Real.sqrt 2) * (x ^ 2 + x + 2) - 7 * (x + 1) * (x + 2) =
        (4 * Real.sqrt 2 - 2) * (x - Real.sqrt 2) ^ 2 := by
      nlinarith [hs2]
    nlinarith [sq_nonneg (x - Real.sqrt 2)]
  rcases le_total (1 / r) (x + 1) with hcase | hcase
  · -- Case 1: `1 / r ≤ x + 1`, i.e., `1 ≤ r * (x + 1)`.
    rw [min_eq_left hcase]
    have hrx : 1 ≤ r * (x + 1) := by rw [div_le_iff₀ hr0] at hcase; linarith
    -- Multiply by `7 * r * (1 + r) > 0`.
    suffices hpoly : 7 * (1 + r) ≤ (5 + 4 * Real.sqrt 2) * r * ((1 + r) + x * (1 - r)) by
      have hden : 0 < 7 * r * (1 + r) := by positivity
      have h1 : 1 / r * (7 * r * (1 + r)) = 7 * (1 + r) := by field_simp
      have h2 : ((5 + 4 * Real.sqrt 2) / 7) * (1 + x * (1 - r) / (1 + r)) * (7 * r * (1 + r)) =
          (5 + 4 * Real.sqrt 2) * r * ((1 + r) + x * (1 - r)) := by
        have hr' : r ≠ 0 := hr0.ne'
        have h1r' : 1 + r ≠ 0 := h1r.ne'
        field_simp
      have h3 : 1 / r * (7 * r * (1 + r)) ≤
          ((5 + 4 * Real.sqrt 2) / 7) * (1 + x * (1 - r) / (1 + r)) * (7 * r * (1 + r)) := by
        linarith
      exact le_of_mul_le_mul_right h3 hden
    -- Show `f(r) = (5 + 4√2) * r * ((1 + r) + x * (1 - r)) - 7 * (1 + r) ≥ 0` on `[1/(x+1), 1]`.
    -- Rewrite using `t = r - 1/(x+1) ≥ 0` and `u = 1 - r ≥ 0`:
    have hx1_pos : 0 < x + 1 := by linarith
    have hfat0 : 0 ≤ (5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
        ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1)) := by
      have hx1' : x + 1 ≠ 0 := hx1_pos.ne'
      have hmul : ((5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
          ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1))) * (x + 1) ^ 2 =
          (5 + 4 * Real.sqrt 2) * (x ^ 2 + x + 2) - 7 * (x + 1) * (x + 2) := by
        field_simp; ring
      have hnn : 0 ≤ ((5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
          ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1))) * (x + 1) ^ 2 := by
        linarith
      exact nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos hx1_pos)
    have hfat1 : 0 ≤ (5 + 4 * Real.sqrt 2) * 1 * ((1 + 1) + x * (1 - 1)) - 7 * (1 + 1) := by
      nlinarith
    -- For quadratic `f(r)` with leading coeff `(5 + 4√2) * (1 - x)`: concave when `x ≥ 1`,
    -- and monotone increasing when `x ≤ 1`.
    rcases le_total x 1 with hx_le1 | hx_ge1
    · have hslope : 0 ≤ (5 + 4 * Real.sqrt 2) * (1 + x) - 7 := by nlinarith
      have hincr : (5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
          ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1)) ≤
          (5 + 4 * Real.sqrt 2) * r * ((1 + r) + x * (1 - r)) - 7 * (1 + r) := by
        have hdiff : ((5 + 4 * Real.sqrt 2) * r * ((1 + r) + x * (1 - r)) - 7 * (1 + r)) -
            ((5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
              ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1))) =
            (r - 1 / (x + 1)) *
              ((5 + 4 * Real.sqrt 2) * ((1 - x) * (r + 1 / (x + 1)) + (1 + x)) - 7) := by
          ring
        have hr_ge : 0 ≤ r - 1 / (x + 1) := by
          have : 1 / (x + 1) ≤ r := by rw [div_le_iff₀ hx1_pos]; linarith
          linarith
        have hterm : 0 ≤ (5 + 4 * Real.sqrt 2) * ((1 - x) * (r + 1 / (x + 1)) + (1 + x)) - 7 := by
          have hnn : 0 ≤ (1 - x) * (r + 1 / (x + 1)) := by
            apply mul_nonneg <;> [linarith; positivity]
          nlinarith
        nlinarith
      linarith
    · -- Concave quadratic on `[1/(x+1), 1]`: convex combination + positive concavity term.
      have hr_ge : 0 ≤ r - 1 / (x + 1) := by
        have : 1 / (x + 1) ≤ r := by rw [div_le_iff₀ hx1_pos]; linarith
        linarith
      have h1r_ge : 0 ≤ 1 - r := by linarith
      have hlen_pos : 0 < 1 - 1 / (x + 1) := by
        have : 1 / (x + 1) < 1 := by rw [div_lt_one hx1_pos]; linarith
        linarith
      have hconc : ((5 + 4 * Real.sqrt 2) * r * ((1 + r) + x * (1 - r)) - 7 * (1 + r)) *
          (1 - 1 / (x + 1)) =
          (1 - r) * ((5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
            ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1))) +
          (r - 1 / (x + 1)) * ((5 + 4 * Real.sqrt 2) * 1 * ((1 + 1) + x * (1 - 1)) - 7 * (1 + 1)) +
          (1 - 1 / (x + 1)) * (5 + 4 * Real.sqrt 2) * (x - 1) * (r - 1 / (x + 1)) * (1 - r) := by
        ring
      have hprod_nn : 0 ≤ ((5 + 4 * Real.sqrt 2) * r * ((1 + r) + x * (1 - r)) - 7 * (1 + r)) *
          (1 - 1 / (x + 1)) := by
        rw [hconc]
        have t1 : 0 ≤ (1 - r) * ((5 + 4 * Real.sqrt 2) * (1 / (x + 1)) *
            ((1 + 1 / (x + 1)) + x * (1 - 1 / (x + 1))) - 7 * (1 + 1 / (x + 1))) :=
          mul_nonneg h1r_ge hfat0
        have t2 : 0 ≤ (r - 1 / (x + 1)) *
            ((5 + 4 * Real.sqrt 2) * 1 * ((1 + 1) + x * (1 - 1)) - 7 * (1 + 1)) :=
          mul_nonneg hr_ge hfat1
        have t3 : 0 ≤ (1 - 1 / (x + 1)) * (5 + 4 * Real.sqrt 2) * (x - 1) *
            (r - 1 / (x + 1)) * (1 - r) := by
          have : 0 ≤ (5 + 4 * Real.sqrt 2) := by linarith
          have : 0 ≤ x - 1 := by linarith
          positivity
        linarith
      have hres := nonneg_of_mul_nonneg_left hprod_nn hlen_pos
      linarith
  · -- Case 2: `x + 1 ≤ 1 / r`, i.e., `r * (x + 1) ≤ 1`.
    rw [min_eq_right hcase]
    have hrx : r * (x + 1) ≤ 1 := by rwa [le_div_iff₀ hr0, mul_comm] at hcase
    suffices hlin : 7 * (x + 1) * (1 + r) ≤ (5 + 4 * Real.sqrt 2) * ((1 + r) + x * (1 - r)) by
      have hden : 0 < 7 * (1 + r) := by positivity
      have h1 : (x + 1) * (7 * (1 + r)) = 7 * (x + 1) * (1 + r) := by ring
      have h2 : ((5 + 4 * Real.sqrt 2) / 7) * (1 + x * (1 - r) / (1 + r)) * (7 * (1 + r)) =
          (5 + 4 * Real.sqrt 2) * ((1 + r) + x * (1 - r)) := by
        have h1r' : 1 + r ≠ 0 := h1r.ne'
        field_simp
      have h3 : (x + 1) * (7 * (1 + r)) ≤
          ((5 + 4 * Real.sqrt 2) / 7) * (1 + x * (1 - r) / (1 + r)) * (7 * (1 + r)) := by
        linarith
      exact le_of_mul_le_mul_right h3 hden
    -- Linear in `x` on `[0, (1 - r) / r]`: check both endpoints `x = 0` and `x = (1 - r) / r`!
    have h0 : 0 ≤ (5 + 4 * Real.sqrt 2) * (1 + r) - 7 * (1 + r) := by nlinarith
    have h1 : 0 ≤ (5 + 4 * Real.sqrt 2) * ((1 + r) + ((1 - r) / r) * (1 - r)) -
        7 * ((1 - r) / r + 1) * (1 + r) := by
      have hr' : r ≠ 0 := hr0.ne'
      have hmul : ((5 + 4 * Real.sqrt 2) * ((1 + r) + ((1 - r) / r) * (1 - r)) -
          7 * ((1 - r) / r + 1) * (1 + r)) * r =
          (5 + 4 * Real.sqrt 2) * (2 * r ^ 2 - r + 1) - 7 * (1 + r) := by
        field_simp; ring
      have hsos_r : (5 + 4 * Real.sqrt 2) * (2 * r ^ 2 - r + 1) - 7 * (1 + r) =
          (10 + 8 * Real.sqrt 2) * (r - (Real.sqrt 2 - 1)) ^ 2 := by
        nlinarith [hs2]
      have hnn : 0 ≤ ((5 + 4 * Real.sqrt 2) * ((1 + r) + ((1 - r) / r) * (1 - r)) -
          7 * ((1 - r) / r + 1) * (1 + r)) * r := by
        rw [hmul, hsos_r]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      exact nonneg_of_mul_nonneg_left hnn hr0
    rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
    · have hx0 : x = 0 := by linarith
      rw [hx0]; linarith
    · have hlen_pos : 0 < (1 - r) / r := div_pos (by linarith) hr0
      have hx_le : x ≤ (1 - r) / r := by rw [le_div_iff₀ hr0]; linarith
      have hcomb : ((5 + 4 * Real.sqrt 2) * ((1 + r) + x * (1 - r)) -
          7 * (x + 1) * (1 + r)) * ((1 - r) / r) =
          ((1 - r) / r - x) * ((5 + 4 * Real.sqrt 2) * (1 + r) - 7 * (1 + r)) +
          x * ((5 + 4 * Real.sqrt 2) * ((1 + r) + ((1 - r) / r) * (1 - r)) -
            7 * ((1 - r) / r + 1) * (1 + r)) := by
        ring
      have hprod_nn : 0 ≤ ((5 + 4 * Real.sqrt 2) * ((1 + r) + x * (1 - r)) -
          7 * (x + 1) * (1 + r)) * ((1 - r) / r) := by
        rw [hcomb]
        exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hx h1)
      linarith [nonneg_of_mul_nonneg_left hprod_nn hlen_pos]

private lemma oneaxis_upper_ordered (I : Instance) (h12 : I.speed₁ ≤ I.speed₂) :
    (oneAxisAlg.run I).time ≤ ((5 + 4 * Real.sqrt 2) / 7) * offlineOptTime I := by
  have hc_ge1 : (1 : ℝ) ≤ (5 + 4 * Real.sqrt 2) / 7 := by
    have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  change min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) ≤
    ((5 + 4 * Real.sqrt 2) / 7) * offlineOptTime I
  rw [offlineOptTime_of_le h12]
  by_cases harr : I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁
  · rw [optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos harr]
    have hle : min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) ≤
        (I.dist₂ + I.radius) / I.speed₂ := min_le_right _ _
    have hpos : 0 < (I.dist₂ + I.radius) / I.speed₂ :=
      div_pos (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos
    nlinarith
  · have harr' : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ := le_of_not_ge harr
    by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
    · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
      have hle : min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) ≤
          (I.dist₁ + I.radius) / I.speed₁ := min_le_left _ _
      have hpos : 0 < (I.dist₁ + I.radius) / I.speed₁ :=
        div_pos (by linarith [I.dist₁_nonneg, I.radius_pos]) I.speed₁_pos
      nlinarith
    · -- Use the exact shift decomposition (`optTimeOrdered_shift`) to reduce to `d₁ = 0`.
      rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
      let d₂' : ℝ := I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁
      have hd₂'_nn : 0 ≤ d₂' := by
        have h1 := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp harr'
        have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
        linarith
      have halg_shift : min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) =
          I.dist₁ / I.speed₁ + min (I.radius / I.speed₁) ((d₂' + I.radius) / I.speed₂) := by
        rw [add_min]
        congr 1
        · have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'; field_simp
        · dsimp only [d₂']
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          field_simp; ring
      rw [halg_shift]
      have ht_nn : 0 ≤ I.dist₁ / I.speed₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
      suffices hzero : min (I.radius / I.speed₁) ((d₂' + I.radius) / I.speed₂) ≤
          ((5 + 4 * Real.sqrt 2) / 7) * optTimeOrdered 0 d₂' I.speed₁ I.speed₂ I.radius by
        nlinarith
      have hmeet' : I.speed₁ * d₂' - I.speed₂ * 0 ≤ I.radius * (I.speed₁ + I.speed₂) := by
        have hlt := lt_of_not_ge hfar
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have heq : I.speed₁ * d₂' = I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ := by
          dsimp only [d₂']; field_simp
        linarith
      rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
        (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet']
      let r : ℝ := I.speed₁ / I.speed₂
      let x : ℝ := d₂' / I.radius
      have hr0 : 0 < r := div_pos I.speed₁_pos I.speed₂_pos
      have hr1 : r ≤ 1 := (div_le_one I.speed₂_pos).mpr h12
      have hx0 : 0 ≤ x := div_nonneg hd₂'_nn I.radius_pos.le
      have hcore := oneaxis_upper_core hr0 hr1 hx0
      have hscale : 0 < I.radius / I.speed₂ := div_pos I.radius_pos I.speed₂_pos
      have hmul := mul_le_mul_of_nonneg_left hcore hscale.le
      have hlhs : (I.radius / I.speed₂) * min (1 / r) (x + 1) =
          min (I.radius / I.speed₁) ((d₂' + I.radius) / I.speed₂) := by
        rw [mul_min_of_nonneg _ _ hscale.le]
        dsimp only [r, x]
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hD : I.radius ≠ 0 := I.radius_pos.ne'
        congr 1 <;> field_simp
      have hrhs : (I.radius / I.speed₂) * (1 + x * (1 - r) / (1 + r)) =
          (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) := by
        dsimp only [r, x]
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
        have hv21 : I.speed₂ + I.speed₁ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
        have hD : I.radius ≠ 0 := I.radius_pos.ne'
        have h1r : 1 + I.speed₁ / I.speed₂ ≠ 0 := by positivity
        field_simp; ring
      rw [hlhs, mul_left_comm, hrhs] at hmul
      exact hmul

/-- **Theorem 3.2 (Upper Bound, `lm:oneaxis_upper`, `main.tex:328-377`)**:
Algorithm 2 (`oneAxisAlg`) has competitive ratio at most `(5 + 4 * √2) / 7`. -/
public theorem theorem_oneaxis_upper :
    oneAxisAlg.HasCompetitiveRatio ((5 + 4 * Real.sqrt 2) / 7) := by
  intro I
  by_cases h : I.speed₁ ≤ I.speed₂
  · exact oneaxis_upper_ordered I h
  · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h
    have htime : (oneAxisAlg.run I).time = (oneAxisAlg.run I.swap).time := by
      change (oneAxisSchedule I).time = (oneAxisSchedule I.swap).time
      simp [min_comm]
    rw [htime, ← offlineOptTime_swap I]
    exact oneaxis_upper_ordered I.swap h21

/-- **Theorem 3.2 (Exact Tightness, `lm:oneaxis_upper`, `main.tex:328-377`)**:
Algorithm 2 attains the exact competitive ratio `(5 + 4 * √2) / 7` at the concrete instance
`D = 1`, `d₁ = 0`, `d₂ = √2`, `v₁ = √2 - 1`, `v₂ = 1`. -/
public theorem theorem_oneaxis_tight :
    ∃ I : Instance,
      (oneAxisAlg.run I).time = ((5 + 4 * Real.sqrt 2) / 7) * offlineOptTime I := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let I : Instance :=
    { source := 0
      radius := 1
      radius_pos := zero_lt_one
      pos₁ := 0
      pos₂ := (-Real.sqrt 2) • northVec
      speed₁ := Real.sqrt 2 - 1
      speed₂ := 1
      speed₁_pos := by linarith
      speed₂_pos := zero_lt_one }
  refine ⟨I, ?_⟩
  have hd₁ : I.dist₁ = 0 := by simp [I, Instance.dist₁_eq_dist]
  have hd₂ : I.dist₂ = Real.sqrt 2 := by
    simp [I, Instance.dist₂_eq_dist, norm_smul, abs_of_pos (by linarith : 0 < Real.sqrt 2)]
  have h12 : I.speed₁ ≤ I.speed₂ := by dsimp only [I]; linarith
  have htime : (oneAxisAlg.run I).time = Real.sqrt 2 + 1 := by
    change min ((I.dist₁ + I.radius) / I.speed₁) ((I.dist₂ + I.radius) / I.speed₂) =
      Real.sqrt 2 + 1
    rw [hd₁, hd₂]
    dsimp only [I]
    have h1 : (0 + 1) / (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
      have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith
      field_simp; linarith
    rw [h1, div_one, min_self]
  have hopt : offlineOptTime I = (1 - Real.sqrt 2) / 1 + 2 * (0 + Real.sqrt 2) / Real.sqrt 2 := by
    rw [offlineOptTime_of_le h12, optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12]
    · rw [hd₁, hd₂]; dsimp only [I]; ring
    · rw [hd₁, hd₂, zero_div]; positivity
    · rw [hd₁, hd₂]; dsimp only [I]; nlinarith
  rw [htime, hopt]
  have hs2_ne : Real.sqrt 2 ≠ 0 := by linarith
  have hopt_simp :
      (1 - Real.sqrt 2) / 1 + 2 * (0 + Real.sqrt 2) / Real.sqrt 2 = 3 - Real.sqrt 2 := by
    field_simp; ring
  rw [hopt_simp]
  nlinarith

end Papers.arxiv_2210_04080
end
