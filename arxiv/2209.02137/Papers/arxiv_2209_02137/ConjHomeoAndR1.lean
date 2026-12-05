module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.DenjoyTheorem
public import Papers.arxiv_2209_02137.AbCConvergence

import Mathlib.Topology.UniformSpace.Compact

/-!
# Section 5 (Part I): Lemma 5.1 (`lem:convH`), Injectivity of $\Psi$, and Property `(R1)`

Formalization of Lemma 5.1 (`lem:convH`), real-line stage lifts `scaledCyclicOrderIso` and
`stageOrderIso`, injectivity of $\mathbf{a} \mapsto T_{\mathbf{a}}$, and property `(R1)` of
Philipp Kunde's *There is no complete numerical invariant for smooth conjugacy of circle
diffeomorphisms* (`arXiv:2209.02137`).
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function Set
open scoped ContDiff NNReal Topology

section Lemma51ConjugatingHomeomorphism

private lemma circleRotation_fract_eq (α : ℝ) :
    circleRotation (Int.fract α) = circleRotation α := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_coe, circleRotation_coe]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr
    ⟨-⌊α⌋, by rw [Int.fract]; push_cast; ring⟩

private lemma irrational_fract_of_irrational {α : ℝ} (hα : Irrational α) :
    Irrational (Int.fract α) := by
  rintro ⟨q, hq⟩
  exact hα ⟨q + ⌊α⌋, by push_cast; rw [hq, Int.fract]; ring⟩

private lemma tendsto_eval_of_tendsto_smoothCircleDiff {u : ℕ → SmoothCircleDiff}
    {f : SmoothCircleDiff} (hu : Tendsto u atTop (𝓝 f)) (z : UnitAddCircle) :
    Tendsto (fun n ↦ u n z) atTop (𝓝 (f z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hck0 : Tendsto (fun n ↦ ckDist 0 (u n) f) atTop (𝓝 0) :=
    (tendsto_iff_forall_ckDist_tendsto.mp hu) 0
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hck0
  exact (dist_le_c0Dist (u n) f z).trans
    ((c0Dist_le_ckDiffSeminorm 0 (u n) f).trans (le_max_left _ _))

/-- Pointwise evaluation convergence from uniform convergence in `C(UnitAddCircle, UnitAddCircle)`.
-/
theorem tendsto_apply_of_tendsto_continuousMap {u : ℕ → C(UnitAddCircle, UnitAddCircle)}
    {g : C(UnitAddCircle, UnitAddCircle)} (hu : Tendsto u atTop (𝓝 g)) (z : UnitAddCircle) :
    Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ ContinuousMap.dist_apply_le_dist z)
    (tendsto_iff_dist_tendsto_zero.mp hu)

/-- Continuous-map wrapper for $H_{\mathbf{a}, n} : \mathbb{S}^1 \to \mathbb{S}^1$. -/
@[expose] noncomputable def cumulConjContMap (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    C(UnitAddCircle, UnitAddCircle) :=
  ⟨⇑(cumulConjDiff P a n), (cumulConjDiff P a n).toHomeomorph.continuous⟩

/-- Continuous-map wrapper for $H_{\mathbf{a}, n}^{-1} : \mathbb{S}^1 \to \mathbb{S}^1$. -/
@[expose] noncomputable def cumulConjInvContMap (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    C(UnitAddCircle, UnitAddCircle) :=
  ⟨⇑(cumulConjDiff P a n)⁻¹, (cumulConjDiff P a n)⁻¹.toHomeomorph.continuous⟩

/-- **Lemma 5.1 (`lem:convH`)**: for any `P : AbCScaleDenom`, irrational $\alpha \in \mathbb{R}$,
$\mathbf{a} \in \{0, 1\}^\mathbb{N}$, and $T_{\mathbf{a}} \in \mathcal{H}^\infty$ such that
$\hat{T}_{\mathbf{a}, n} \to T_{\mathbf{a}}$ in `SmoothCircleDiff`, there exists a unique
orientation-preserving circle homeomorphism $H_{\mathbf{a}} \in \mathcal{H}$ with
$H_{\mathbf{a}}(0) = 0$ and $H_{\mathbf{a}} \circ R_\alpha \circ H_{\mathbf{a}}^{-1} =
T_{\mathbf{a}}$, and both $(H_{\mathbf{a}, n})$ and $(H_{\mathbf{a}, n}^{-1})$ converge uniformly on
`UnitAddCircle` to $H_{\mathbf{a}}$ and $H_{\mathbf{a}}^{-1}$ respectively. -/
theorem existsUnique_conj_homeo_and_tendsto (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    (a : ℕ → Bool) {T_a : SmoothCircleDiff}
    (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) :
    ∃ H_a : UnitAddCircle ≃ₜ UnitAddCircle,
      H_a ∈ orientPresHomeos ∧
      H_a 0 = 0 ∧
      ⇑H_a ∘ circleRotation α ∘ ⇑H_a.symm = ⇑T_a ∧
      (∀ H' : UnitAddCircle ≃ₜ UnitAddCircle,
        H' 0 = 0 → ⇑H' ∘ circleRotation α ∘ ⇑H'.symm = ⇑T_a → H' = H_a) ∧
      Tendsto (cumulConjContMap P a) atTop (𝓝 ⟨⇑H_a, H_a.continuous⟩) ∧
      Tendsto (cumulConjInvContMap P a) atTop (𝓝 ⟨⇑H_a.symm, H_a.symm.continuous⟩) ∧
      ∀ n : ℕ, dist (cumulConjInvContMap P a n) ⟨⇑H_a.symm, H_a.symm.continuous⟩ ≤
        ∑' k : ℕ, 1 / (P.q (k + n) : ℝ) := by
  have hrot_Ta : circleRotationNumber T_a = Int.fract α :=
    (isClosed_hInftyAlpha α).mem_of_tendsto hhat
      (Eventually.of_forall fun n ↦ circleRotationNumber_conj_rot (cumulConjDiff P a n) α)
  have hirr_Ta : Irrational (circleRotationNumber T_a) := by
    rw [hrot_Ta]; exact irrational_fract_of_irrational hα
  have hF2 : ContDiff ℝ 2 T_a.normalizedLift :=
    T_a.contDiff_normalizedLift.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨h_D, hh_D_deg, hh_D_zero, hh_D_sem⟩ :=
    denjoy_conjugate_circleRotation_of_contDiff_two hF2 T_a.isCircleDeg1MapLift_normalizedLift
      T_a.deriv_normalizedLift_pos hirr_Ta
  rw [hrot_Ta, circleRotation_fract_eq] at hh_D_sem
  let H_a : UnitAddCircle ≃ₜ UnitAddCircle := h_D.symm
  have hHa_mem : H_a ∈ orientPresHomeos :=
    (mem_orientPresHomeos_iff_hasDegPosOneLift H_a).mpr (hasDegPosOneLift_symm hh_D_deg)
  have hHa_zero : H_a 0 = 0 := by
    apply h_D.injective
    simp only [H_a, Homeomorph.apply_symm_apply, hh_D_zero]
  have hHa_conj : ⇑H_a ∘ circleRotation α ∘ ⇑H_a.symm = ⇑T_a := by
    ext z
    apply h_D.injective
    simp only [H_a, comp_apply, Homeomorph.symm_symm, Homeomorph.apply_symm_apply]
    exact (hh_D_sem.eq z).symm
  have hHa_uniq : ∀ H' : UnitAddCircle ≃ₜ UnitAddCircle,
      H' 0 = 0 → ⇑H' ∘ circleRotation α ∘ ⇑H'.symm = ⇑T_a → H' = H_a := by
    intro H' hH'0 hH'c
    have hsymm_conj : ⇑H'.symm ∘ ⇑T_a ∘ ⇑H' = circleRotation α := by
      ext z; apply H'.injective
      rw [comp_apply, Homeomorph.apply_symm_apply, ← hH'c]
      simp only [comp_apply, Homeomorph.symm_apply_apply]
    have hHa_symm_conj : ⇑H_a.symm ∘ ⇑T_a ∘ ⇑H_a = circleRotation α := by
      ext z; apply H_a.injective
      rw [comp_apply, Homeomorph.apply_symm_apply, ← hHa_conj]
      simp only [comp_apply, Homeomorph.symm_apply_apply]
    have h0' : H'.symm 0 = 0 := H'.injective (by simp [hH'0])
    have h0a : H_a.symm 0 = 0 := H_a.injective (by simp [hHa_zero])
    have heq_symm := (exists_rot_comp_of_conj_irrational_rotation hα
      (h₁ := H'.symm) (h₂ := H_a.symm) hsymm_conj hHa_symm_conj).2 h0' h0a
    simpa only [Homeomorph.symm_symm] using congrArg Homeomorph.symm heq_symm
  have hinv_step : ∀ n : ℕ,
      dist (cumulConjInvContMap P a n) (cumulConjInvContMap P a (n + 1)) ≤
        1 / (P.q n : ℝ) := fun n ↦ by
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    change dist ((cumulConjDiff P a n)⁻¹ z) ((cumulConjDiff P a (n + 1))⁻¹ z) ≤ 1 / (P.q n : ℝ)
    rw [cumulConjDiff_succ, mul_inv_rev, SmoothCircleDiff.mul_apply, dist_comm]
    refine (dist_le_c0Dist (P.stageDiff n (a n))⁻¹ 1 ((cumulConjDiff P a n)⁻¹ z)).trans ?_
    exact (c0Dist_stageConjDiff_one_le (P.one_le_scale n) (Nat.succ_pos n)
      (P.twenty_le_q n) (a n)).2
  have hcauchy_inv : CauchySeq (cumulConjInvContMap P a) :=
    cauchySeq_of_dist_le_of_summable _ hinv_step P.summable_inv_q
  let g_lim : C(UnitAddCircle, UnitAddCircle) := limUnder atTop (cumulConjInvContMap P a)
  have htend_inv : Tendsto (cumulConjInvContMap P a) atTop (𝓝 g_lim) :=
    hcauchy_inv.tendsto_limUnder
  have hdist_inv : ∀ n : ℕ,
      dist (cumulConjInvContMap P a n) g_lim ≤ ∑' k : ℕ, 1 / (P.q (k + n) : ℝ) := fun n ↦ by
    refine (dist_le_tsum_of_dist_le_of_tendsto _ hinv_step P.summable_inv_q htend_inv n).trans_eq ?_
    exact tsum_congr fun k ↦ by rw [add_comm]
  have hg_zero : g_lim 0 = 0 := by
    have hev : Tendsto (fun n ↦ cumulConjInvContMap P a n 0) atTop (𝓝 (g_lim 0)) :=
      tendsto_apply_of_tendsto_continuousMap htend_inv 0
    have h0n : (fun n ↦ cumulConjInvContMap P a n 0) = fun _ ↦ 0 :=
      funext fun n ↦ (cumulConjDiff_fix_zero P a n).2
    rw [h0n] at hev
    exact tendsto_nhds_unique hev tendsto_const_nhds
  have hrot_cont : Continuous (circleRotation α) := by
    rw [circleRotation_eq_coe_addLeft]
    exact (Homeomorph.addLeft _).continuous
  have hg_sem : Semiconj g_lim T_a (circleRotation α) := by
    intro z
    have hstage_eq : ∀ n : ℕ,
        cumulConjInvContMap P a n (abcHatDiff P α a n z) =
          circleRotation α (cumulConjInvContMap P a n z) := fun n ↦ by
      change (cumulConjDiff P a n)⁻¹
          ((cumulConjDiff P a n * SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹) z) =
        circleRotation α ((cumulConjDiff P a n)⁻¹ z)
      have h1 : (cumulConjDiff P a n)⁻¹
          ((cumulConjDiff P a n * SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹) z) =
          SmoothCircleDiff.rot α ((cumulConjDiff P a n)⁻¹ z) := by
        change ((cumulConjDiff P a n)⁻¹ *
          (cumulConjDiff P a n * SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹)) z = _
        have hgrp : (cumulConjDiff P a n)⁻¹ *
            (cumulConjDiff P a n * SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹) =
            SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹ := by group
        rw [hgrp, SmoothCircleDiff.mul_apply]
      rw [h1]
      induction ((cumulConjDiff P a n)⁻¹ z) using QuotientAddGroup.induction_on with | H x =>
      rw [SmoothCircleDiff.rot_coe, circleRotation_coe, add_comm]
    have hlhs : Tendsto (fun n ↦ cumulConjInvContMap P a n (abcHatDiff P α a n z))
        atTop (𝓝 (g_lim (T_a z))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hd1 : Tendsto (fun n ↦ dist (cumulConjInvContMap P a n) g_lim) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp htend_inv
      have hd2 : Tendsto (fun n ↦ dist (g_lim (abcHatDiff P α a n z)) (g_lim (T_a z)))
          atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp
          ((g_lim.continuous.tendsto (T_a z)).comp
            (tendsto_eval_of_tendsto_smoothCircleDiff hhat z))
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hd1.add hd2)
      exact (dist_triangle _ (g_lim (abcHatDiff P α a n z)) _).trans
        (add_le_add (ContinuousMap.dist_apply_le_dist _) le_rfl)
    have hrhs : Tendsto (fun n ↦ circleRotation α (cumulConjInvContMap P a n z))
        atTop (𝓝 (circleRotation α (g_lim z))) :=
      (hrot_cont.tendsto (g_lim z)).comp (tendsto_apply_of_tendsto_continuousMap htend_inv z)
    rw [funext hstage_eq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hg_eq_Ha_symm : g_lim = ⟨⇑H_a.symm, H_a.symm.continuous⟩ := by
    ext y
    have hcomm : Function.Commute (⇑g_lim ∘ ⇑H_a) (circleRotation α) := by
      intro w
      simp only [comp_apply]
      have hw : H_a (circleRotation α w) = T_a (H_a w) := by
        rw [← hHa_conj]; simp only [comp_apply, Homeomorph.symm_apply_apply]
      rw [hw, hg_sem.eq (H_a w)]
    have h0_comp : (⇑g_lim ∘ ⇑H_a) 0 = ((0 : ℝ) : UnitAddCircle) := by
      simp only [comp_apply, hHa_zero, hg_zero, QuotientAddGroup.mk_zero]
    have hid := circleRotation_eq_of_commute_irrational hα
      (g_lim.continuous.comp H_a.continuous) hcomm h0_comp
    have hy := congrFun hid (H_a.symm y)
    simp only [comp_apply, Homeomorph.apply_symm_apply] at hy
    simpa [circleRotation_eq_coe_addLeft] using hy
  rw [hg_eq_Ha_symm] at htend_inv hdist_inv
  have htend_fwd : Tendsto (cumulConjContMap P a) atTop (𝓝 ⟨⇑H_a, H_a.continuous⟩) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous H_a.continuous)
    obtain ⟨δ, hδ, hHa_uc⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_inv) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (cumulConjContMap P a n) ⟨⇑H_a, H_a.continuous⟩ ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (half_pos hε).le]
      intro z
      change dist (cumulConjDiff P a n z) (H_a z) ≤ ε / 2
      let y := cumulConjDiff P a n z
      have hd_inv : dist (cumulConjInvContMap P a n y) (H_a.symm y) < δ :=
        (ContinuousMap.dist_apply_le_dist y).trans_lt (hN n hn)
      have hzy : cumulConjInvContMap P a n y = z := by
        change ((cumulConjDiff P a n)⁻¹ * cumulConjDiff P a n) z = z
        rw [inv_mul_cancel, SmoothCircleDiff.one_apply]
      rw [hzy] at hd_inv
      have hHa_dist := hHa_uc hd_inv
      rw [Homeomorph.apply_symm_apply, dist_comm] at hHa_dist
      exact hHa_dist.le
    exact hle.trans_lt (half_lt_self hε)
  exact ⟨H_a, hHa_mem, hHa_zero, hHa_conj, hHa_uniq, htend_fwd, htend_inv, hdist_inv⟩

/-- Canonical conjugating homeomorphism $H_{\mathbf{a}} \in \mathcal{H}$ from Lemma 5.1. -/
noncomputable def limitConjHomeo (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    (a : ℕ → Bool) {T_a : SmoothCircleDiff}
    (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) : UnitAddCircle ≃ₜ UnitAddCircle :=
  Classical.choose (existsUnique_conj_homeo_and_tendsto P hα a hhat)

/-- Defining properties and uniform convergence of `limitConjHomeo` (Lemma 5.1 `lem:convH`). -/
theorem limitConjHomeo_spec (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α) (a : ℕ → Bool)
    {T_a : SmoothCircleDiff} (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) :
    let H_a := limitConjHomeo P hα a hhat
    H_a ∈ orientPresHomeos ∧
      H_a 0 = 0 ∧
      ⇑H_a ∘ circleRotation α ∘ ⇑H_a.symm = ⇑T_a ∧
      (∀ H' : UnitAddCircle ≃ₜ UnitAddCircle,
        H' 0 = 0 → ⇑H' ∘ circleRotation α ∘ ⇑H'.symm = ⇑T_a → H' = H_a) ∧
      Tendsto (cumulConjContMap P a) atTop (𝓝 ⟨⇑H_a, H_a.continuous⟩) ∧
      Tendsto (cumulConjInvContMap P a) atTop (𝓝 ⟨⇑H_a.symm, H_a.symm.continuous⟩) ∧
      ∀ n : ℕ, dist (cumulConjInvContMap P a n) ⟨⇑H_a.symm, H_a.symm.continuous⟩ ≤
        ∑' k : ℕ, 1 / (P.q (k + n) : ℝ) :=
  Classical.choose_spec (existsUnique_conj_homeo_and_tendsto P hα a hhat)

end Lemma51ConjugatingHomeomorphism

section RealLiftsInjectivityAndR1

/-- Surjectivity of `scaledCyclicLift s q t` on $\mathbb{R}$. -/
theorem scaledCyclicLift_surjective {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    Surjective (scaledCyclicLift s q t) := by
  have hFs := contDiff_scaledCyclicLift hs hq ht0 ht20
  have hFper := scaledCyclicLift_add_one s hq t
  have hint : ∀ x : ℝ, ∀ k : ℤ, scaledCyclicLift s q t (x + k) =
      scaledCyclicLift s q t x + k := fun x k ↦ by
    simpa only [mul_one] using AddCircle.lift_add_int_mul hFper x k
  intro y
  let a : ℝ := (⌊y - scaledCyclicLift s q t 0⌋ : ℝ)
  let b : ℝ := (⌈y - scaledCyclicLift s q t 0⌉ : ℝ)
  have ha : scaledCyclicLift s q t a ≤ y := by
    have := hint 0 ⌊y - scaledCyclicLift s q t 0⌋
    rw [zero_add] at this; linarith [Int.floor_le (y - scaledCyclicLift s q t 0)]
  have hb : y ≤ scaledCyclicLift s q t b := by
    have := hint 0 ⌈y - scaledCyclicLift s q t 0⌉
    rw [zero_add] at this; linarith [Int.le_ceil (y - scaledCyclicLift s q t 0)]
  have hab : a ≤ b := Int.cast_le.mpr (Int.floor_le_ceil _)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hFs.continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- Order isomorphism on $\mathbb{R}$ induced by `scaledCyclicLift s q t`. -/
@[expose] noncomputable def scaledCyclicOrderIso {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (scaledCyclicLift s q t)
    (strictMono_of_deriv_pos fun x ↦ ht0.trans_le (deriv_scaledCyclicLift_ge hs hq ht0 ht20 x))
    (scaledCyclicLift_surjective hs hq ht0 ht20)

/-- Formula for `scaledCyclicOrderIso` and its inverse on each period $[m / q, (m + 1) / q]$. -/
theorem scaledCyclicOrderIso_on_period {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (m : ℤ) :
    (∀ w ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)),
      (s : ℝ) * (q : ℝ) * scaledCyclicOrderIso hs hq ht0 ht20 (w / ((s : ℝ) * (q : ℝ))) =
        (m : ℝ) * (s : ℝ) + hatHBase t (w - (m : ℝ) * (s : ℝ))) ∧
    (∀ w ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)),
      (s : ℝ) * (q : ℝ) * (scaledCyclicOrderIso hs hq ht0 ht20).symm (w / ((s : ℝ) * (q : ℝ))) =
        (m : ℝ) * (s : ℝ) + (hatHBaseHomeo t ht0 ht20).symm (w - (m : ℝ) * (s : ℝ))) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq_pos : (0 : ℝ) < (s : ℝ) * (q : ℝ) := mul_pos hs_pos hq_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hfwd : ∀ w ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)),
      (s : ℝ) * (q : ℝ) * scaledCyclicOrderIso hs hq ht0 ht20 (w / ((s : ℝ) * (q : ℝ))) =
        (m : ℝ) * (s : ℝ) + hatHBase t (w - (m : ℝ) * (s : ℝ)) := by
    intro w hw
    change (s : ℝ) * (q : ℝ) * scaledCyclicLift s q t (w / ((s : ℝ) * (q : ℝ))) = _
    rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
    · have hdiv : (((m : ℝ) + 1) * (s : ℝ)) / ((s : ℝ) * (q : ℝ)) =
          ((m + 1 : ℤ) : ℝ) / (q : ℝ) := by push_cast; field_simp [hs_pos.ne', hq_pos.ne']
      rw [hdiv, scaledCyclicLift_div_int s hq ht0 ht20 (m + 1)]
      have hsub : ((m : ℝ) + 1) * (s : ℝ) - (m : ℝ) * (s : ℝ) = (s : ℝ) := by ring
      rw [hsub, hatHBase_def, hatHDelta_eq_zero_of_ge ht0 ht20 (by linarith)]
      push_cast; field_simp [hq_pos.ne']; ring
    · have hqw : (q : ℝ) * (w / ((s : ℝ) * (q : ℝ))) = w / (s : ℝ) := by
        field_simp [hs_pos.ne', hq_pos.ne']
      have hfl : ⌊w / (s : ℝ)⌋ = m := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hs_pos).mpr hw.1, (div_lt_iff₀ hs_pos).mpr hw_lt⟩
      have hfr : (s : ℝ) * Int.fract (w / (s : ℝ)) = w - (m : ℝ) * (s : ℝ) := by
        rw [Int.fract, hfl]; field_simp [hs_pos.ne']
      change (s : ℝ) * (q : ℝ) * scaledCyclicLift s q t (w / ((s : ℝ) * (q : ℝ))) = _
      rw [scaledCyclicLift_def, hqw, hfr, hatHBase_def]
      field_simp [hs_pos.ne', hq_pos.ne']; ring
  refine ⟨hfwd, fun w hw ↦ ?_⟩
  let u : ℝ := (m : ℝ) * (s : ℝ) + (hatHBaseHomeo t ht0 ht20).symm (w - (m : ℝ) * (s : ℝ))
  have hu_mem : u ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) := by
    have h0 : (hatHBaseHomeo t ht0 ht20).symm 0 = 0 :=
      (hatHBaseHomeo t ht0 ht20).injective (by
        rw [Homeomorph.apply_symm_apply, hatHBaseHomeo_apply,
          (hatHBase_affine_pieces ht0 ht20).1 0 ht0.le])
    have hs_fix : (hatHBaseHomeo t ht0 ht20).symm (s : ℝ) = (s : ℝ) :=
      (hatHBaseHomeo t ht0 ht20).injective (by
        rw [Homeomorph.apply_symm_apply, hatHBaseHomeo_apply,
          (hatHBase_affine_pieces ht0 ht20).2.2.2.2 (s : ℝ) (by linarith)])
    have hsm_inv : StrictMono ⇑(hatHBaseHomeo t ht0 ht20).symm := fun a b hab ↦ by
      by_contra! hle
      have h := (strictMono_hatHBase ht0 ht20).monotone hle
      simp only [← hatHBaseHomeo_apply ht0 ht20, Homeomorph.apply_symm_apply] at h
      linarith
    have hlo : 0 ≤ (hatHBaseHomeo t ht0 ht20).symm (w - (m : ℝ) * (s : ℝ)) :=
      h0 ▸ hsm_inv.monotone (by linarith [hw.1])
    have hhi : (hatHBaseHomeo t ht0 ht20).symm (w - (m : ℝ) * (s : ℝ)) ≤ (s : ℝ) :=
      (hsm_inv.monotone (by linarith [hw.2])).trans_eq hs_fix
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hcheck := hfwd u hu_mem
  have hu_eval : (m : ℝ) * (s : ℝ) + hatHBase t (u - (m : ℝ) * (s : ℝ)) = w := by
    dsimp only [u]
    rw [add_sub_cancel_left, ← hatHBaseHomeo_apply ht0 ht20, Homeomorph.apply_symm_apply]
    ring
  rw [hu_eval] at hcheck
  have happ : scaledCyclicOrderIso hs hq ht0 ht20 (u / ((s : ℝ) * (q : ℝ))) =
      w / ((s : ℝ) * (q : ℝ)) := by
    field_simp [hsq_pos.ne'] at hcheck ⊢; linarith
  have hsymm := congrArg (scaledCyclicOrderIso hs hq ht0 ht20).symm happ
  rw [OrderIso.symm_apply_apply] at hsymm
  rw [← hsymm, mul_div_cancel₀ _ hsq_pos.ne']

/-- Real-line order isomorphism lifting `P.stageDiff k bit`. -/
@[expose] noncomputable def stageOrderIso (P : AbCScaleDenom) (k : ℕ) (bit : Bool) : ℝ ≃o ℝ :=
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
  if bit then
    (scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2).symm
  else
    scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2

/-- Definitional unfolding of `stageOrderIso`. -/
lemma stageOrderIso_def (P : AbCScaleDenom) (k : ℕ) (bit : Bool) :
    stageOrderIso P k bit =
      let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
      if bit then (scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2).symm
      else scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 := rfl

/-- `stageOrderIso P k false` equals `scaledCyclicOrderIso`. -/
@[simp] theorem stageOrderIso_false (P : AbCScaleDenom) (k : ℕ) :
    stageOrderIso P k false =
      let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
      scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 := rfl

/-- `stageOrderIso P k true` equals `scaledCyclicOrderIso.symm`. -/
@[simp] theorem stageOrderIso_true (P : AbCScaleDenom) (k : ℕ) :
    stageOrderIso P k true =
      let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
      (scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2).symm := rfl

/-- `stageOrderIso P k bit` lifts `P.stageDiff k bit` along $\mathbb{R} \to \mathbb{S}^1$. -/
theorem stageOrderIso_coe (P : AbCScaleDenom) (k : ℕ) (bit : Bool) (x : ℝ) :
    (stageOrderIso P k bit x : UnitAddCircle) = P.stageDiff k bit (x : UnitAddCircle) := by
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
  rw [stageOrderIso_def, AbCScaleDenom.stageDiff_def, stageConjDiff_def]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (scaledCyclicDiff_coe (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 x).symm
  · simp only [↓reduceIte]
    let d := scaledCyclicDiff (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
    let E := scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
    apply d.injective
    have h1 : d (E.symm x : UnitAddCircle) = (E (E.symm x) : UnitAddCircle) :=
      scaledCyclicDiff_coe (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 (E.symm x)
    have h2 : d (d⁻¹ (x : UnitAddCircle)) = (x : UnitAddCircle) := by
      change (d * d⁻¹) (x : UnitAddCircle) = _; rw [mul_inv_cancel, SmoothCircleDiff.one_apply]
    rw [h1, E.apply_symm_apply, h2]

/-- **Injectivity of $\mathbf{a} \mapsto T_{\mathbf{a}}$ (`abc_limit_injective`)**: if
$\hat{T}_{\mathbf{a}, n} \to T_{\mathbf{a}}$ for every $\mathbf{a} \in \{0, 1\}^\mathbb{N}$ with
irrational $\alpha$, then $\mathbf{a} \mapsto T_{\mathbf{a}}$ is injective. -/
theorem abc_limit_injective (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    {T : (ℕ → Bool) → SmoothCircleDiff}
    (hhat : ∀ a : ℕ → Bool, Tendsto (abcHatDiff P α a) atTop (𝓝 (T a))) :
    Injective T := by
  intro a b hab_T
  by_contra hab
  have hex : ∃ k : ℕ, a k ≠ b k := Function.ne_iff.mp hab
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : a k₀ ≠ b k₀ := Nat.find_spec hex
  have hk₀_eq : ∀ i < k₀, a i = b i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  let s := P.scale k₀
  let q := P.q k₀
  let q' := P.q (k₀ + 1)
  let t := stageParamT (k₀ + 1) q
  have ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k₀) (P.twenty_le_q k₀)
  have ht128 : t ≤ 1 / 128 := by
    have hq128 : (128 : ℝ) ≤ q := by
      have h := P.ge_mul_two_pow k₀
      have h1 : 1 ≤ 2 ^ k₀ := Nat.one_le_two_pow
      exact_mod_cast (by nlinarith : 128 ≤ q)
    have hpow : (128 : ℝ) ≤ (q : ℝ) ^ (2 * (k₀ + 1) - 1) :=
      hq128.trans ((pow_one (q : ℝ)).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega)))
    dsimp only [t]
    rw [stageParamT_def, one_div]
    exact inv_anti₀ (by norm_num) hpow
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast P.one_le_scale k₀
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast P.one_le_q k₀
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast P.one_le_q (k₀ + 1)
  have hsq_le : 64 * s * q ≤ q' := by
    have hs_le : s ≤ 2 ^ (k₀ + 2) := P.scale_le_two_pow k₀
    have hqb : 1 ≤ abcDerivBase ^ (2 * (k₀ + 1)) :=
      Nat.one_le_pow _ _ (zero_lt_two.trans_le two_le_abcDerivBase)
    have hqp : q ≤ ∏ i ∈ Finset.range (k₀ + 1), (P.q i) ^ (16 * (i + 1)) := by
      rw [Finset.prod_range_succ]
      have h1 : q ≤ q ^ (16 * (k₀ + 1)) := Nat.le_self_pow (by omega) q
      exact h1.trans (Nat.le_mul_of_pos_left _
        (Finset.prod_pos fun i _ ↦ Nat.pow_pos (P.one_le_q i)))
    calc 64 * s * q ≤ 64 * 2 ^ (k₀ + 2) * q :=
          Nat.mul_le_mul_right q (Nat.mul_le_mul_left 64 hs_le)
      _ ≤ (64 * 2 ^ (k₀ + 3) * 1) * q := by ring_nf; omega
      _ ≤ 64 * 2 ^ (k₀ + 3) * abcDerivBase ^ (2 * (k₀ + 1)) *
            (∏ i ∈ Finset.range (k₀ + 1), (P.q i) ^ (16 * (i + 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hqb) hqp
      _ ≤ q' := P.q_growth k₀
  let m : ℕ := ⌈(q' : ℝ) / (4 * (s : ℝ) * (q : ℝ))⌉₊
  let x₀ : ℝ := (m : ℝ) / (q' : ℝ)
  let w : ℝ := (s : ℝ) * (q : ℝ) * x₀
  have hw_lo : 1 / 4 ≤ w := by
    dsimp only [w, x₀, m]
    have h1 : (q' : ℝ) / (4 * (s : ℝ) * (q : ℝ)) ≤
        ⌈(q' : ℝ) / (4 * (s : ℝ) * (q : ℝ))⌉₊ := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h1 hq'_pos.le) (mul_pos hs_pos hq_pos).le
    have hsimp : (s : ℝ) * (q : ℝ) *
        ((q' : ℝ) / (4 * (s : ℝ) * (q : ℝ)) / (q' : ℝ)) = 1 / 4 := by
      field_simp [hs_pos.ne', hq_pos.ne', hq'_pos.ne']
    rwa [hsimp] at h2
  have hw_hi : w ≤ 17 / 64 := by
    dsimp only [w, x₀, m]
    have hpos_arg : 0 < (q' : ℝ) / (4 * (s : ℝ) * (q : ℝ)) := by positivity
    have h1 : (⌈(q' : ℝ) / (4 * (s : ℝ) * (q : ℝ))⌉₊ : ℝ) ≤
        (q' : ℝ) / (4 * (s : ℝ) * (q : ℝ)) + 1 := (Nat.ceil_lt_add_one hpos_arg.le).le
    have hsq_r : (64 : ℝ) * (s : ℝ) * (q : ℝ) ≤ q' := by exact_mod_cast hsq_le
    have hrat : (s : ℝ) * (q : ℝ) / (q' : ℝ) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ hq'_pos (by norm_num)]; linarith
    calc (s : ℝ) * (q : ℝ) * ((⌈(q' : ℝ) / (4 * (s : ℝ) * (q : ℝ))⌉₊ : ℝ) / (q' : ℝ))
        ≤ (s : ℝ) * (q : ℝ) * (((q' : ℝ) / (4 * (s : ℝ) * (q : ℝ)) + 1) / (q' : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hq'_pos.le) (by positivity)
      _ = 1 / 4 + (s : ℝ) * (q : ℝ) / (q' : ℝ) := by
          field_simp [hs_pos.ne', hq_pos.ne', hq'_pos.ne']
      _ ≤ 1 / 4 + 1 / 64 := by linarith
      _ = 17 / 64 := by norm_num
  have hw_period : w ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast P.one_le_scale k₀
    simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hper_f, hper_i⟩ := scaledCyclicOrderIso_on_period (P.one_le_scale k₀) (P.one_le_q k₀)
    ht.1 ht.2 0
  have hx₀_eq : w / ((P.scale k₀ : ℝ) * (P.q k₀ : ℝ)) = x₀ := by
    change w / ((s : ℝ) * (q : ℝ)) = x₀
    dsimp only [w]; field_simp [hs_pos.ne', hq_pos.ne']
  have hv_f := hper_f w hw_period
  have hv_i := hper_i w hw_period
  simp only [Int.cast_zero, zero_mul, zero_add, sub_zero] at hv_f hv_i
  rw [hx₀_eq] at hv_f hv_i
  have hf_val : hatHBase t w = t * (w - 1 / 4) + 3 * t :=
    (hatHBase_affine_pieces ht.1 ht.2).2.1 w ⟨by linarith, by nlinarith⟩
  have hi_val : (hatHBaseHomeo t ht.1 ht.2).symm w = t * (w - 1 / 2) + 1 / 2 :=
    (hatHBaseHomeo_symm_affine_pieces ht.1 ht.2).2.2.1 w ⟨by linarith, by linarith⟩
  have hdiff_ne : P.stageDiff k₀ true (x₀ : UnitAddCircle) ≠
      P.stageDiff k₀ false (x₀ : UnitAddCircle) := by
    rw [← stageOrderIso_coe, ← stageOrderIso_coe]
    unfold stageOrderIso
    simp only [↓reduceIte, Bool.false_eq_true]
    let y₁ := (scaledCyclicOrderIso (P.one_le_scale k₀) (P.one_le_q k₀) ht.1 ht.2).symm x₀
    let y₂ := scaledCyclicOrderIso (P.one_le_scale k₀) (P.one_le_q k₀) ht.1 ht.2 x₀
    have hv_f' : (s : ℝ) * (q : ℝ) * y₂ = t * (w - 1 / 4) + 3 * t := by
      change (s : ℝ) * (q : ℝ) * y₂ = hatHBase t w at hv_f
      rwa [hf_val] at hv_f
    have hv_i' : (s : ℝ) * (q : ℝ) * y₁ = t * (w - 1 / 2) + 1 / 2 := by
      change (s : ℝ) * (q : ℝ) * y₁ = (hatHBaseHomeo t ht.1 ht.2).symm w at hv_i
      rwa [hi_val] at hv_i
    have hsub_sq : (s : ℝ) * (q : ℝ) * (y₁ - y₂) =
        (t * (w - 1 / 2) + 1 / 2) - (t * (w - 1 / 4) + 3 * t) := by
      linarith [hv_i', hv_f']
    have hnum_pos : 1 / 4 < (t * (w - 1 / 2) + 1 / 2) - (t * (w - 1 / 4) + 3 * t) := by linarith
    have hnum_hi : (t * (w - 1 / 2) + 1 / 2) - (t * (w - 1 / 4) + 3 * t) < 1 / 2 := by nlinarith
    have hy_pos : 0 < y₁ - y₂ := by
      by_contra! hle
      have : (s : ℝ) * (q : ℝ) * (y₁ - y₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith
    have hy_lt : y₁ - y₂ < 1 / 2 := by
      have hsq1 : (1 : ℝ) ≤ (s : ℝ) * (q : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast P.one_le_scale k₀)
          (by exact_mod_cast P.one_le_q k₀)
      by_contra! hge
      have : 1 / 2 ≤ (s : ℝ) * (q : ℝ) * (y₁ - y₂) := by nlinarith
      linarith
    intro heq
    have hnorm0 : ‖((y₁ - y₂ : ℝ) : UnitAddCircle)‖ = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero.mpr heq, norm_zero]
    have hnorm_abs : ‖((y₁ - y₂ : ℝ) : UnitAddCircle)‖ = |y₁ - y₂| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by rw [abs_one, abs_of_pos hy_pos]; linarith)
    rw [hnorm_abs, abs_of_pos hy_pos] at hnorm0
    linarith
  have hstage_ne : P.stageDiff k₀ (a k₀) (x₀ : UnitAddCircle) ≠
      P.stageDiff k₀ (b k₀) (x₀ : UnitAddCircle) := by
    cases ha_b : a k₀ <;> cases hb_b : b k₀
    · exact absurd (ha_b.trans hb_b.symm) hk₀_ne
    · exact fun h ↦ hdiff_ne h.symm
    · exact hdiff_ne
    · exact absurd (ha_b.trans hb_b.symm) hk₀_ne
  have hcum_ne : cumulConjDiff P a (k₀ + 1) (x₀ : UnitAddCircle) ≠
      cumulConjDiff P b (k₀ + 1) (x₀ : UnitAddCircle) := by
    rw [cumulConjDiff_succ, cumulConjDiff_succ, cumulConjDiff_congr P hk₀_eq,
      SmoothCircleDiff.mul_apply, SmoothCircleDiff.mul_apply]
    exact fun h ↦ hstage_ne ((cumulConjDiff P b k₀).injective h)
  have hfix_tail : ∀ (c : ℕ → Bool) (r : ℕ),
      cumulConjDiff P c (k₀ + 1 + r) (x₀ : UnitAddCircle) =
        cumulConjDiff P c (k₀ + 1) (x₀ : UnitAddCircle) := by
    intro c r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Nat.add_succ, cumulConjDiff_succ, SmoothCircleDiff.mul_apply]
      obtain ⟨d_div, hd_div⟩ := P.q_dvd_of_le (by omega : k₀ + 1 ≤ k₀ + 1 + r)
      have hx₀_div : (x₀ : UnitAddCircle) =
          ((((m * d_div : ℕ) : ℤ) : ℝ) / (P.q (k₀ + 1 + r) : ℝ) : ℝ) := by
        congr 1; dsimp only [x₀, q'] at hq'_pos ⊢
        have hd_pos : (0 : ℝ) < d_div := by
          have h1 : 0 < P.q (k₀ + 1 + r) := P.one_le_q _
          rw [hd_div] at h1
          exact_mod_cast Nat.pos_of_mul_pos_left h1
        rw [hd_div]; push_cast; field_simp [hq'_pos.ne', hd_pos.ne']
      have hfix := (stageConjDiff_fix_div_int (P.one_le_scale (k₀ + 1 + r))
        (Nat.succ_pos (k₀ + 1 + r)) (P.twenty_le_q (k₀ + 1 + r))
        (c (k₀ + 1 + r)) ((m * d_div : ℕ) : ℤ)).1
      rw [AbCScaleDenom.stageDiff_def, hx₀_div, hfix, ← hx₀_div, ih]
  have hSpecA := limitConjHomeo_spec P hα a (hhat a)
  have hSpecB := limitConjHomeo_spec P hα b (hhat b)
  let H_a := limitConjHomeo P hα a (hhat a)
  let H_b := limitConjHomeo P hα b (hhat b)
  have hHa_eq_Hb : H_a = H_b := hSpecB.2.2.2.1 H_a hSpecA.2.1 (by rw [hSpecA.2.2.1, hab_T])
  have hval_eq : ∀ (c : ℕ → Bool) (hHc : Tendsto (abcHatDiff P α c) atTop (𝓝 (T c))),
      limitConjHomeo P hα c hHc (x₀ : UnitAddCircle) =
        cumulConjDiff P c (k₀ + 1) (x₀ : UnitAddCircle) := by
    intro c hHc
    have ht_c : Tendsto (fun r : ℕ ↦ cumulConjContMap P c (r + (k₀ + 1)) (x₀ : UnitAddCircle))
        atTop (𝓝 (limitConjHomeo P hα c hHc (x₀ : UnitAddCircle))) :=
      tendsto_apply_of_tendsto_continuousMap
        ((limitConjHomeo_spec P hα c hHc).2.2.2.2.1.comp (tendsto_add_atTop_nat (k₀ + 1)))
        (x₀ : UnitAddCircle)
    have hconst : (fun r : ℕ ↦ cumulConjContMap P c (r + (k₀ + 1)) (x₀ : UnitAddCircle)) =
        fun _ ↦ cumulConjDiff P c (k₀ + 1) (x₀ : UnitAddCircle) :=
      funext fun r ↦ by rw [add_comm]; exact hfix_tail c r
    rw [hconst] at ht_c
    exact tendsto_nhds_unique ht_c tendsto_const_nhds
  have heval_ab : cumulConjDiff P a (k₀ + 1) (x₀ : UnitAddCircle) =
      cumulConjDiff P b (k₀ + 1) (x₀ : UnitAddCircle) := by
    rw [← hval_eq a (hhat a), ← hval_eq b (hhat b)]
    exact congrArg (fun h : UnitAddCircle ≃ₜ UnitAddCircle ↦ h (x₀ : UnitAddCircle)) hHa_eq_Hb
  exact hcum_ne heval_ab

/-- If `a i = b i` for all `i ≥ N`, then `cumulConjDiff P a (N + m) * (cumulConjDiff P b (N + m))⁻¹`
stabilizes at `cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹` (`(R1)`, line 670). -/
theorem cumulConjDiff_mul_inv_eq_of_tail_eq (P : AbCScaleDenom) {a b : ℕ → Bool} {N : ℕ}
    (hab : ∀ n ≥ N, a n = b n) (m : ℕ) :
    cumulConjDiff P a (N + m) * (cumulConjDiff P b (N + m))⁻¹ =
      cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, cumulConjDiff_succ, cumulConjDiff_succ, mul_inv_rev,
      hab (N + m) (Nat.le_add_right N m)]
    calc cumulConjDiff P a (N + m) * P.stageDiff (N + m) (b (N + m)) *
            ((P.stageDiff (N + m) (b (N + m)))⁻¹ * (cumulConjDiff P b (N + m))⁻¹)
        = cumulConjDiff P a (N + m) * (cumulConjDiff P b (N + m))⁻¹ := by group
      _ = cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹ := ih

/-- **Property `(R1)` (§5, lines 668–676)**: if $\mathbf{a}\, E_0\, \mathbf{b}$, then
$T_{\mathbf{a}}$ and $T_{\mathbf{b}}$ are $C^\infty$-conjugate
(`AreConjugateIn smoothOrientPresDiffeos`). -/
theorem abc_areConjugateIn_smooth_of_eZero (P : AbCScaleDenom) (α : ℝ)
    {T : (ℕ → Bool) → SmoothCircleDiff}
    (hhat : ∀ a : ℕ → Bool, Tendsto (abcHatDiff P α a) atTop (𝓝 (T a)))
    {a b : ℕ → Bool} (he0 : TauCeti.eZero a b) :
    AreConjugateIn smoothOrientPresDiffeos (T a) (T b) := by
  obtain ⟨N, hab⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp he0)
  let G : SmoothCircleDiff := cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹
  rw [areConjugateIn_iff]
  refine ⟨G.toHomeomorph, (mem_smoothOrientPresDiffeos_iff _).mpr ⟨G, rfl⟩, ?_⟩
  ext x
  simp only [comp_apply]
  have hsymm_G : G.toHomeomorph.symm x = G⁻¹ x := rfl
  have happ_G : ∀ y : UnitAddCircle, G.toHomeomorph y = G y := fun _ ↦ rfl
  rw [hsymm_G, happ_G]
  have hstage : ∀ m : ℕ, G (abcHatDiff P α b (N + m) (G⁻¹ x)) = abcHatDiff P α a (N + m) x := by
    intro m
    have hG_eq : G = cumulConjDiff P a (N + m) * (cumulConjDiff P b (N + m))⁻¹ :=
      (cumulConjDiff_mul_inv_eq_of_tail_eq P hab m).symm
    change (G * abcHatDiff P α b (N + m) * G⁻¹) x = abcHatDiff P α a (N + m) x
    rw [hG_eq, abcHatDiff_def, abcHatDiff_def]
    congr 1; group
  have hlhs : Tendsto (fun m : ℕ ↦ G (abcHatDiff P α b (m + N) (G⁻¹ x)))
      atTop (𝓝 (G (T b (G⁻¹ x)))) :=
    (G.toHomeomorph.continuous.tendsto _).comp
      ((tendsto_eval_of_tendsto_smoothCircleDiff (hhat b) (G⁻¹ x)).comp (tendsto_add_atTop_nat N))
  have hrhs : Tendsto (fun m : ℕ ↦ abcHatDiff P α a (m + N) x) atTop (𝓝 (T a x)) :=
    (tendsto_eval_of_tendsto_smoothCircleDiff (hhat a) x).comp (tendsto_add_atTop_nat N)
  have hfun : (fun m : ℕ ↦ G (abcHatDiff P α b (m + N) (G⁻¹ x))) =
      fun m : ℕ ↦ abcHatDiff P α a (m + N) x :=
    funext fun m ↦ by rw [add_comm]; exact hstage m
  rw [hfun] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Explicit conjugacy formula
$G_{\mathbf{b}, \mathbf{a}} = H_{\mathbf{a}} \circ H_{\mathbf{b}}^{-1} = H_{\mathbf{a}, N} \circ
H_{\mathbf{b}, N}^{-1} \in \mathcal{H}^\infty$ when $a_n = b_n$ for all $n \ge N$
(`NoInvariantCircleDiffeos.tex` line 674). -/
theorem limitConjHomeo_comp_symm_eq_of_tail_eq (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    {T : (ℕ → Bool) → SmoothCircleDiff}
    (hhat : ∀ a : ℕ → Bool, Tendsto (abcHatDiff P α a) atTop (𝓝 (T a)))
    {a b : ℕ → Bool} {N : ℕ} (hab : ∀ n ≥ N, a n = b n) :
    (limitConjHomeo P hα b (hhat b)).symm.trans (limitConjHomeo P hα a (hhat a)) =
      (cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹).toHomeomorph := by
  let H_a := limitConjHomeo P hα a (hhat a)
  let H_b := limitConjHomeo P hα b (hhat b)
  let H_aC : C(UnitAddCircle, UnitAddCircle) := ⟨⇑H_a, H_a.continuous⟩
  let G : SmoothCircleDiff := cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹
  ext x
  simp only [Homeomorph.trans_apply]
  have ht1 : Tendsto (fun m : ℕ ↦ cumulConjContMap P a (m + N)
      (cumulConjInvContMap P b (m + N) x)) atTop (𝓝 (H_aC (H_b.symm x))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd1 : Tendsto (fun m ↦ dist (cumulConjContMap P a (m + N)) H_aC) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp
        ((limitConjHomeo_spec P hα a (hhat a)).2.2.2.2.1.comp (tendsto_add_atTop_nat N))
    have hd2 : Tendsto (fun m ↦ dist (H_aC (cumulConjInvContMap P b (m + N) x))
        (H_aC (H_b.symm x))) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp <| (H_aC.continuous.tendsto _).comp <|
        tendsto_apply_of_tendsto_continuousMap
          ((limitConjHomeo_spec P hα b (hhat b)).2.2.2.2.2.1.comp (tendsto_add_atTop_nat N)) x
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) (by simpa using hd1.add hd2)
    exact (dist_triangle _ (H_aC (cumulConjInvContMap P b (m + N) x)) _).trans
      (add_le_add (ContinuousMap.dist_apply_le_dist _) le_rfl)
  have hconst : (fun m : ℕ ↦ cumulConjContMap P a (m + N) (cumulConjInvContMap P b (m + N) x)) =
      fun _ ↦ G.toHomeomorph x := funext fun m ↦ by
    rw [add_comm]
    change (cumulConjDiff P a (N + m) * (cumulConjDiff P b (N + m))⁻¹) x = G x
    rw [cumulConjDiff_mul_inv_eq_of_tail_eq P hab m]
  rw [hconst] at ht1
  exact tendsto_nhds_unique ht1 tendsto_const_nhds

end RealLiftsInjectivityAndR1

end Papers.arxiv_2209_02137
