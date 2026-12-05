module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00347.AngleConsensus
public import Papers.arxiv_2202_00347.ControllerModel
public import Papers.arxiv_2202_00347.Estimator
public import Papers.arxiv_2202_00347.Preliminaries
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-Time Enclosing Controller Stability and Repaired Theorem 4

Formalizes Section V.A of Liang Zhang, *"Finite-time enclosing control for multiple moving
targets: a continuous estimator approach"* (`arXiv:2202.00347`, `contineous_main.tex:571–595`):
radial finite-time settling (`estRadiusErr_finiteTime_zero`), strict CCW cyclic order predicates,
and repaired finite-time enclosing stability (`enclosingController_finiteTime_postT2`,
`enclosingController_finiteTime_equal_init_radii`, and
`enclosingController_finiteTime_hetero_margin`). Literal Theorem 4 Case-1 counterexamples and the
coupled non-vacuity witness live in `Papers.arxiv_2202_00347.ControllerWitnesses`.

## Source correspondence

* `contineous_main.tex` (`arXiv:2202.00347`, Section V.A):
  - Radial Lyapunov stability and $T_2$ (`585–592`): `estRadiusLyapunov`,
    `estRadius_lower_bound`, `estRadiusErr_finiteTime_zero`, `estRadiusErr_eq_of_eq_init`.
  - Theorem 4 (, `573–595`):
    `enclosingController_finiteTime_postT2`, `enclosingController_finiteTime_postT2_of_odd`,
    `enclosingController_finiteTime_equal_init_radii`,
    `enclosingController_finiteTime_hetero_margin`.

## Source note

* In `contineous_main.tex:588–589`, substituting $\sum_i z_i^2 = 2 V_2$ drops
  $2^{(\alpha_2+1)/(2\alpha_2)} > 1$ in $\dot{V}_2 \le -k_z (2V_2)^{(\alpha_2+1)/(2\alpha_2)}$,
  leaving the printed $T_2$ upper bound strictly conservative and valid.
* Theorem 4 omits (i) strict CCW cyclic order (`IsStrictCyclicCCWOrder`) at $T_2$ (reversed order
  yields $\delta_i \equiv 1$, see `theorem4_reversed_order_counterexample`), and (ii) preservation
  of cyclic order on $[0, T_2]$ for heterogeneous initial radii (otherwise overtaking occurs before
  $T_2$, see `theorem4_overtaking_counterexample`). With cyclic order at $T_2$, equal initial
  radii, or the $[0, T_2]$ drift margin, Theorem 4 holds under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter Set Topology

/-! ### 1. Radial Error Channel (`z_i = ρ'_i - ρ_d`) -/

/-- Radial Lyapunov candidate $V_z = \frac{1}{2} \sum_{i=1}^n z_i^2$ from the proof of Theorem 4
(`contineous_main.tex:585`). -/
noncomputable def estRadiusLyapunov {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, estRadiusErr P pF r i ^ 2

theorem estRadiusLyapunov_def {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) :
    estRadiusLyapunov P pF r = (1 / 2 : ℝ) * ∑ i : Fin n, estRadiusErr P pF r i ^ 2 := by
  rfl

@[simp]
theorem estRadiusLyapunov_apply {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) :
    estRadiusLyapunov P pF r = (1 / 2 : ℝ) * ∑ i : Fin n, estRadiusErr P pF r i ^ 2 := by
  rfl

theorem estRadiusLyapunov_nonneg {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) :
    0 ≤ estRadiusLyapunov P pF r := by
  rw [estRadiusLyapunov_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem estRadiusLyapunov_eq_zero_iff {n : ℕ} (P : SpacingPattern n) (pF r : Fin n → Vec2) :
    estRadiusLyapunov P pF r = 0 ↔ ∀ i : Fin n, estRadiusErr P pF r i = 0 := by
  rw [estRadiusLyapunov_apply, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

private lemma exists_first_exit_le {n : ℕ} {f : ℝ → Fin n → ℝ} {t₀ T m : ℝ}
    (hcont : ContinuousOn f (Ici t₀)) (hm₀ : ∀ j : Fin n, m < f t₀ j)
    (ht : t₀ ≤ T) (hex : ∃ i : Fin n, f T i ≤ m) :
    ∃ tstar ∈ Ioc t₀ T, ∃ j₁ : Fin n,
      (∀ s ∈ Ico t₀ tstar, ∀ j : Fin n, m < f s j) ∧
      (∀ j : Fin n, m ≤ f tstar j) ∧ f tstar j₁ = m := by
  obtain ⟨i, hi_le⟩ := hex
  let Z : Set ℝ := ⋃ j : Fin n, {s ∈ Icc t₀ T | f s j ≤ m}
  have hZ_closed : IsClosed Z := isClosed_iUnion_of_finite fun j ↦
    (((continuous_apply j).comp_continuousOn hcont).mono
      Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_bdd : BddBelow Z := ⟨t₀, fun _ hs ↦ (Set.mem_iUnion.mp hs).choose_spec.1.1⟩
  let tstar : ℝ := sInf Z
  have htstar_mem : tstar ∈ Z :=
    hZ_closed.csInf_mem ⟨T, Set.mem_iUnion.mpr ⟨i, ⟨ht, le_rfl⟩, hi_le⟩⟩ hZ_bdd
  obtain ⟨j₁, htstar_Icc, hj₁_le⟩ := Set.mem_iUnion.mp htstar_mem
  have htstar_gt : t₀ < tstar := lt_of_le_of_ne htstar_Icc.1 fun h ↦ by
    have h0 : f t₀ j₁ ≤ m := h ▸ hj₁_le
    linarith [hm₀ j₁]
  have h_gt_before : ∀ s ∈ Ico t₀ tstar, ∀ j : Fin n, m < f s j := fun s hs j ↦ by
    by_contra hs_le
    exact (not_le_of_gt hs.2) (csInf_le hZ_bdd (Set.mem_iUnion.mpr
      ⟨j, ⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, not_lt.mp hs_le⟩))
  have h_ge_tstar : ∀ j : Fin n, m ≤ f tstar j := fun j ↦ by
    have hc_at : ContinuousWithinAt (fun s ↦ f s j) (Ico t₀ tstar) tstar :=
      (((continuous_apply j).comp_continuousOn hcont) tstar htstar_Icc.1).mono fun _ hs ↦ hs.1
    have hne : (𝓝[Ico t₀ tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_gt]; infer_instance
    exact ge_of_tendsto hc_at
      (eventually_nhdsWithin_of_forall fun s hs ↦ (h_gt_before s hs j).le)
  exact ⟨tstar, ⟨htstar_gt, htstar_Icc.2⟩, j₁, h_gt_before, h_ge_tstar,
    le_antisymm hj₁_le (h_ge_tstar j₁)⟩

private lemma absurd_first_exit_pos_deriv {g : ℝ → ℝ} {t₀ tstar m d : ℝ}
    (htstar : t₀ < tstar) (hgt : ∀ s ∈ Ico t₀ tstar, m < g s) (heq : g tstar = m)
    (hderiv : HasDerivAt g d tstar) (hd : 0 < d) : False := by
  have hev_pos : ∀ᶠ s in 𝓝[<] tstar, 0 < slope g tstar s :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono tstar fun _ h ↦ ne_of_lt h)).eventually (Ioi_mem_nhds hd)
  have hev_Ico : ∀ᶠ s in 𝓝[<] tstar, s ∈ Ico t₀ tstar := Ico_mem_nhdsLT htstar
  obtain ⟨s, hs_Ico, hs_slope⟩ := (hev_Ico.and hev_pos).exists
  rw [slope_def_field] at hs_slope
  have hs_sub : s - tstar < 0 := sub_neg.mpr hs_Ico.2
  have hdiff : g s - g tstar < 0 := by
    by_contra hnn
    exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos (not_lt.mp hnn) hs_sub.le)) hs_slope
  linarith [hgt s hs_Ico]

private lemma scalar_signedPow_lower_bound {z : ℝ → ℝ} {k p : ℝ} (hk : 0 < k)
    (hcont : ContinuousOn z (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt z (-k * ODE.signedPow p (z t)) t) :
    ∀ t ≥ 0, min 0 (z 0) ≤ z t := by
  intro t ht
  by_contra hlt
  have hlt' : z t < min 0 (z 0) := not_le.mp hlt
  let m : ℝ := (min 0 (z 0) + z t) / 2
  have hm_lt0 : m < 0 := by dsimp [m]; linarith [min_le_left 0 (z 0)]
  have hm_ltz0 : m < z 0 := by dsimp [m]; linarith [min_le_right 0 (z 0)]
  have hzt_ltm : z t < m := by dsimp [m]; linarith
  obtain ⟨tstar, ⟨htstar_pos, _⟩, _, h_gt_before, _, hztstar_eq⟩ :=
    exists_first_exit_le (f := fun s (_ : Fin 1) ↦ z s)
      (continuousOn_pi.mpr fun _ ↦ hcont) (fun _ ↦ hm_ltz0) ht ⟨0, hzt_ltm.le⟩
  have hd_pos : 0 < -k * ODE.signedPow p (z tstar) := by
    have hsp_neg : ODE.signedPow p (z tstar) < 0 :=
      (ODE.signedPow_neg_iff p (z tstar)).mpr (hztstar_eq ▸ hm_lt0)
    nlinarith
  exact absurd_first_exit_pos_deriv htstar_pos (fun s hs ↦ h_gt_before s hs 0) hztstar_eq
    (hderiv tstar htstar_pos) hd_pos

private lemma continuousOn_estRadiusErr {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (i : Fin n) :
    ContinuousOn (fun t ↦ estRadiusErr P (pF t) (r t) i) (Ici 0) := by
  simp_rw [estRadiusErr_apply, estRadius_apply]
  exact (hcl.continuousOn_estRelPos i).norm.sub continuousOn_const

/-- **Invariant radial bounds**: along `IsEnclosingClosedLoop` with `0 < k_z`, `0 < α₂`, each
estimated radius stays within `[min ρ_d (ρ'_i 0), max ρ_d (ρ'_i 0)]` for all `t ≥ 0`. -/
theorem estRadius_lower_bound {n : ℕ} [NeZero n] {P : SpacingPattern n} {k_z α₂ k_δ α₃ : ℝ}
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (hk : 0 < k_z) (_hα₂ : 0 < α₂) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    min P.desiredRadius (estRadius (pF 0) (r 0) i) ≤ estRadius (pF t) (r t) i ∧
      estRadius (pF t) (r t) i ≤ max P.desiredRadius (estRadius (pF 0) (r 0) i) := by
  let z : ℝ → ℝ := fun s ↦ estRadiusErr P (pF s) (r s) i
  have hcont : ContinuousOn z (Ici 0) := continuousOn_estRadiusErr hcl i
  have hderiv : ∀ s > 0, HasDerivAt z (-k_z * ODE.signedPow (1 / α₂) (z s)) s := fun s hs ↦ by
    simpa [z, enclosingRadialCtrl_apply] using hasDerivAt_estRadiusErr hcl i hs
  have hlow : min 0 (z 0) ≤ z t :=
    scalar_signedPow_lower_bound (p := 1 / α₂) hk hcont hderiv t ht
  have hup_neg : min 0 (-z 0) ≤ -z t := by
    refine scalar_signedPow_lower_bound (p := 1 / α₂) hk hcont.neg (fun s hs ↦ ?_) t ht
    simpa [ODE.signedPow_neg, mul_neg, neg_neg] using (hderiv s hs).neg
  have hup : z t ≤ max 0 (z 0) := by
    have hmax : min 0 (-z 0) = -max 0 (z 0) := by rw [min_def, max_def]; split_ifs <;> linarith
    linarith
  have hz_eq : ∀ s : ℝ, estRadius (pF s) (r s) i = P.desiredRadius + z s := fun s ↦ by
    simp [z, estRadiusErr_apply]
  rw [hz_eq 0, hz_eq t]
  rcases le_total (z 0) 0 with hz0 | hz0
  · rw [min_eq_right hz0] at hlow; rw [max_eq_left hz0] at hup
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left hz0] at hlow; rw [max_eq_right hz0] at hup
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- **Per-agent radial finite-time settling**: along `IsEnclosingClosedLoop` with `0 < k_z`,
`1 < α₂`, each `estRadiusErr P (pF t) (r t) i` vanishes identically for
`t ≥ |z_i 0| ^ (1 - 1 / α₂) / (k_z * (1 - 1 / α₂))`. -/
theorem estRadiusErr_finiteTime_zero_per_agent {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (hk : 0 < k_z) (hα₂ : 1 < α₂)
    (i : Fin n) :
    ∀ t ≥ |estRadiusErr P (pF 0) (r 0) i| ^ (1 - 1 / α₂) / (k_z * (1 - 1 / α₂)),
      estRadiusErr P (pF t) (r t) i = 0 := by
  let z : ℝ → ℝ := fun s ↦ estRadiusErr P (pF s) (r s) i
  have hα₀ : 0 < α₂ := by linarith
  let α : ℝ := (1 + 1 / α₂) / 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 := by dsimp [α]; linarith [(div_lt_one hα₀).mpr hα₂]
  have hdec := prelim_lyapunov_finiteTime_decay (E := ℝ) (V := fun u : ℝ ↦ u ^ 2)
    (v' := fun s ↦ -2 * k_z * |z s| ^ (1 + 1 / α₂)) (x := z) (by linarith : 0 < 2 * k_z)
    hα_pos hα_lt sq_nonneg (fun _ hu ↦ sq_pos_of_ne_zero hu)
    ((continuousOn_estRadiusErr hcl i).pow 2) (fun s hs _ ↦ by
      have hdz : HasDerivAt z (-k_z * ODE.signedPow (1 / α₂) (z s)) s := by
        simpa [z, enclosingRadialCtrl_apply] using hasDerivAt_estRadiusErr hcl i hs
      have hne : (1 / α₂ : ℝ) ≠ -1 := by have h : (0 : ℝ) < 1 / α₂ := one_div_pos.mpr hα₀; linarith
      have hd_eq : 2 * z s * (-k_z * ODE.signedPow (1 / α₂) (z s)) =
          -2 * k_z * |z s| ^ (1 + 1 / α₂) := by
        rw [show 2 * z s * (-k_z * ODE.signedPow (1 / α₂) (z s)) =
          -2 * k_z * (z s * ODE.signedPow (1 / α₂) (z s)) by ring,
          ODE.mul_signedPow_eq_abs_rpow hne, add_comm]
      have hsq_pow : (z s ^ 2) ^ α = |z s| ^ (1 + 1 / α₂) := by
        rw [← sq_abs (z s), ← Real.rpow_natCast |z s| 2, ← Real.rpow_mul (abs_nonneg _),
          show ((2 : ℕ) : ℝ) * α = 1 + 1 / α₂ by dsimp [α]; ring]
      exact ⟨(hdz.fun_pow 2).congr_deriv (by simpa using hd_eq), by rw [hsq_pow]; linarith⟩)
  have hT_eq : (z 0 ^ 2) ^ (1 - α) / (2 * k_z * (1 - α)) =
      |z 0| ^ (1 - 1 / α₂) / (k_z * (1 - 1 / α₂)) := by
    rw [← sq_abs (z 0), ← Real.rpow_natCast |z 0| 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * (1 - α) = 1 - 1 / α₂ by dsimp [α]; ring,
      show 2 * k_z * (1 - α) = k_z * (1 - 1 / α₂) by dsimp [α]; ring]
  exact hT_eq ▸ hdec.1

/-- **Collective radial finite-time settling**: along `IsEnclosingClosedLoop` with `0 < k_z`,
`1 < α₂`, all radial errors `estRadiusErr P (pF t) (r t) i` vanish identically for
`t ≥ T₂ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))`, matching Theorem 4's
`T₂` upper bound (`contineous_main.tex:592`). -/
theorem estRadiusErr_finiteTime_zero {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) (hk : 0 < k_z) (hα₂ : 1 < α₂) :
    let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
    ∀ t ≥ T₂, ∀ i : Fin n, estRadiusErr P (pF t) (r t) i = 0 := by
  intro V_z T₂
  let z : ℝ → Fin n → ℝ := fun s i ↦ estRadiusErr P (pF s) (r s) i
  let V : (Fin n → ℝ) → ℝ := fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin n, w i ^ 2
  have hα₀ : 0 < α₂ := by linarith
  let α : ℝ := (α₂ + 1) / (2 * α₂)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; linarith
  have hV_nonneg : ∀ w : Fin n → ℝ, 0 ≤ V w := fun w ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hV_pos : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < V w := fun w hw ↦
    lt_of_le_of_ne (hV_nonneg w) fun h ↦ hw (funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by dsimp [V] at h; linarith) i
        (Finset.mem_univ i)))
  have hv_cont : ContinuousOn (fun s ↦ V (z s)) (Ici 0) := by
    refine continuousOn_const.mul ?_
    have hgen : ∀ s : Finset (Fin n), ContinuousOn (fun t ↦ ∑ i ∈ s, z t i ^ 2) (Ici 0) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact ((continuousOn_estRadiusErr hcl a).pow 2).add ih
    exact hgen Finset.univ
  have hdec := prelim_lyapunov_finiteTime_decay (E := Fin n → ℝ) (V := V)
    (v' := fun s ↦ -k_z * ∑ i : Fin n, |z s i| ^ (1 + 1 / α₂)) (x := z)
    hk hα_pos hα_lt hV_nonneg hV_pos hv_cont (fun s hs _ ↦ by
      have hterm : ∀ i : Fin n, HasDerivAt (fun u ↦ z u i ^ 2)
          (2 * z s i * (-k_z * ODE.signedPow (1 / α₂) (z s i))) s := fun i ↦ by
        have hdz : HasDerivAt (fun u ↦ z u i) (-k_z * ODE.signedPow (1 / α₂) (z s i)) s := by
          simpa [z, enclosingRadialCtrl_apply] using hasDerivAt_estRadiusErr hcl i hs
        exact (hdz.fun_pow 2).congr_deriv (by simp)
      have hV_d : HasDerivAt (fun u ↦ V (z u))
          ((1 / 2 : ℝ) * ∑ i : Fin n, 2 * z s i * (-k_z * ODE.signedPow (1 / α₂) (z s i))) s :=
        (HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (1 / 2 : ℝ)
      have hne : (1 / α₂ : ℝ) ≠ -1 := by have h : (0 : ℝ) < 1 / α₂ := one_div_pos.mpr hα₀; linarith
      have hd_eq : (1 / 2 : ℝ) * ∑ i : Fin n, 2 * z s i * (-k_z * ODE.signedPow (1 / α₂) (z s i)) =
          -k_z * ∑ i : Fin n, |z s i| ^ (1 + 1 / α₂) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show (1 / 2 : ℝ) * (2 * z s i * (-k_z * ODE.signedPow (1 / α₂) (z s i))) =
            -k_z * (z s i * ODE.signedPow (1 / α₂) (z s i)) by ring,
            ODE.mul_signedPow_eq_abs_rpow hne, add_comm]
      have hpow_term : ∀ i : Fin n, |z s i| ^ (1 + 1 / α₂) = |z s i ^ 2| ^ α := fun i ↦ by
        rw [abs_of_nonneg (sq_nonneg (z s i)), ← sq_abs (z s i), ← Real.rpow_natCast |z s i| 2,
          ← Real.rpow_mul (abs_nonneg _),
          show ((2 : ℕ) : ℝ) * α = 1 + 1 / α₂ by dsimp [α]; field_simp [hα₀.ne']]
      have hsum_abs : ∑ i : Fin n, |z s i ^ 2| = 2 * V (z s) := by
        dsimp [V]
        simp_rw [show ∀ i : Fin n, |z s i ^ 2| = z s i ^ 2 from fun i ↦ abs_of_nonneg (sq_nonneg _)]
        ring
      have hV_pow_le : V (z s) ^ α ≤ (2 * V (z s)) ^ α := by
        rw [Real.mul_rpow (by norm_num) (hV_nonneg (z s))]
        exact le_mul_of_one_le_left (Real.rpow_nonneg (hV_nonneg (z s)) _)
          (Real.one_le_rpow (by norm_num) hα_pos.le)
      have hineq : V (z s) ^ α ≤ ∑ i : Fin n, |z s i| ^ (1 + 1 / α₂) := by
        simp_rw [hpow_term]; rw [← hsum_abs] at hV_pow_le
        exact hV_pow_le.trans (summationFraction_lower (fun i : Fin n ↦ z s i ^ 2) hα_pos hα_lt)
      exact ⟨hV_d.congr_deriv hd_eq, by nlinarith⟩)
  have hT_eq : V (z 0) ^ (1 - α) / (k_z * (1 - α)) = T₂ := by
    have hsub : 1 - α = (α₂ - 1) / (2 * α₂) := by dsimp [α]; field_simp [hα₀.ne']; ring
    have hne1 : α₂ - 1 ≠ 0 := by linarith
    rw [show V (z 0) = V_z from rfl, hsub]; dsimp [T₂]
    rw [div_eq_mul_inv, mul_comm (2 * α₂ / (k_z * (α₂ - 1))) (V_z ^ ((α₂ - 1) / (2 * α₂)))]
    congr 1; field_simp [hk.ne', hα₀.ne', hne1]
  rw [hT_eq] at hdec
  exact fun t ht i ↦ congrFun (hdec.1 t ht) i

/-- **Forward uniqueness for equal initial radii**: if `0 ≤ k_z`, `0 < α₂`, and
`estRadiusErr P (pF 0) (r 0) i = estRadiusErr P (pF 0) (r 0) j`, then
`estRadius (pF t) (r t) i = estRadius (pF t) (r t) j` for all `t ≥ 0`. -/
theorem estRadiusErr_eq_of_eq_init {n : ℕ} [NeZero n] {P : SpacingPattern n} {k_z α₂ k_δ α₃ : ℝ}
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (hk : 0 ≤ k_z) (hα₂ : 0 < α₂) {i j : Fin n}
    (heq : estRadiusErr P (pF 0) (r 0) i = estRadiusErr P (pF 0) (r 0) j) :
    ∀ t ≥ 0, estRadius (pF t) (r t) i = estRadius (pF t) (r t) j := by
  let z_i : ℝ → ℝ := fun s ↦ estRadiusErr P (pF s) (r s) i
  let z_j : ℝ → ℝ := fun s ↦ estRadiusErr P (pF s) (r s) j
  let w : ℝ → ℝ := fun s ↦ (z_i s - z_j s) ^ 2
  have hw_cont : ContinuousOn w (Ici 0) :=
    ((continuousOn_estRadiusErr hcl i).sub (continuousOn_estRadiusErr hcl j)).pow 2
  have hw_deriv : ∀ s > 0, HasDerivAt w (2 * (z_i s - z_j s) *
      (-k_z * (ODE.signedPow (1 / α₂) (z_i s) - ODE.signedPow (1 / α₂) (z_j s)))) s :=
    fun s hs ↦ by
      have hdi : HasDerivAt z_i (-k_z * ODE.signedPow (1 / α₂) (z_i s)) s := by
        simpa [z_i, enclosingRadialCtrl_apply] using hasDerivAt_estRadiusErr hcl i hs
      have hdj : HasDerivAt z_j (-k_z * ODE.signedPow (1 / α₂) (z_j s)) s := by
        simpa [z_j, enclosingRadialCtrl_apply] using hasDerivAt_estRadiusErr hcl j hs
      exact ((hdi.fun_sub hdj).fun_pow 2).congr_deriv (by simp; ring)
  have hw_anti : AntitoneOn w (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hw_cont
      (fun s hs ↦ by
        rw [interior_Ici] at hs; exact (hw_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hw_deriv s hs).deriv]
        have hmono := (ODE.strictMono_signedPow (one_div_pos.mpr hα₂)).monotone
        have hprod : 0 ≤ (z_i s - z_j s) *
            (ODE.signedPow (1 / α₂) (z_i s) - ODE.signedPow (1 / α₂) (z_j s)) := by
          rcases le_total (z_j s) (z_i s) with hle | hle
          · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hle))
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hle))
        nlinarith)
  intro t ht
  have hw_le : w t ≤ w 0 := hw_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hw0 : w 0 = 0 := by dsimp [w, z_i, z_j]; rw [heq, sub_self, zero_pow two_ne_zero]
  have herr_eq : estRadiusErr P (pF t) (r t) i = estRadiusErr P (pF t) (r t) j :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hw_le.trans_eq hw0) (sq_nonneg _)))
  simp only [estRadiusErr_apply] at herr_eq
  linarith

/-! ### 2. Cyclic CCW Order and Repaired Theorem 4 -/

/-- Strict counterclockwise cyclic ordering of planar angles `θ : Fin n → ℝ`: every consecutive
wrapped included angle is strictly positive and all wrapped included angles sum to `2 * π`. -/
def IsStrictCyclicCCWOrder {n : ℕ} [NeZero n] (θ : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < includedAngle θ i) ∧ ∑ i : Fin n, includedAngle θ i = 2 * Real.pi

theorem isStrictCyclicCCWOrder_def {n : ℕ} [NeZero n] (θ : Fin n → ℝ) :
    IsStrictCyclicCCWOrder θ =
      ((∀ i : Fin n, 0 < includedAngle θ i) ∧ ∑ i : Fin n, includedAngle θ i = 2 * Real.pi) := by
  rfl

@[simp, grind =]
theorem isStrictCyclicCCWOrder_iff {n : ℕ} [NeZero n] {θ : Fin n → ℝ} :
    IsStrictCyclicCCWOrder θ ↔
      (∀ i : Fin n, 0 < includedAngle θ i) ∧ ∑ i : Fin n, includedAngle θ i = 2 * Real.pi := by
  rfl

/-- Strict cyclic CCW ordering requires at least two followers (`2 ≤ n`). -/
theorem two_le_of_isStrictCyclicCCWOrder {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hord : IsStrictCyclicCCWOrder θ) : 2 ≤ n := by
  by_contra hn
  have hn1 : n = 1 := by have := NeZero.pos n; omega
  subst hn1
  have hc : cyclicNext (0 : Fin 1) = 0 := Subsingleton.elim _ _
  have h0 : includedAngle θ 0 = 0 := by
    rw [includedAngle_def, hc, sub_self, angleWrapOffset_of_nonneg le_rfl, add_zero]
  linarith [(isStrictCyclicCCWOrder_iff.mp hord).1 0]

private lemma cyclicNext_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    cyclicNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (1 : Fin n).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [cyclicNext_apply, Fin.val_add, h1] at hv
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

/-- Under strict cyclic CCW ordering, each wrapped included angle is strictly less than `2 * π`. -/
theorem includedAngle_lt_two_pi_of_isStrictCyclicCCWOrder {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hord : IsStrictCyclicCCWOrder θ) (i : Fin n) :
    includedAngle θ i < 2 * Real.pi := by
  have hne := cyclicNext_ne_self (two_le_of_isStrictCyclicCCWOrder hord) i
  have hpair : includedAngle θ i + includedAngle θ (cyclicNext i) =
      ∑ j ∈ ({i, cyclicNext i} : Finset (Fin n)), includedAngle θ j := by
    rw [Finset.sum_pair hne.symm]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, cyclicNext i})
    fun j _ _ ↦ ((isStrictCyclicCCWOrder_iff.mp hord).1 j).le
  linarith [(isStrictCyclicCCWOrder_iff.mp hord).1 (cyclicNext i),
    (isStrictCyclicCCWOrder_iff.mp hord).2]

/-- Strictly increasing angular sequences with span `< 2 * π` satisfy `IsStrictCyclicCCWOrder`. -/
theorem isStrictCyclicCCWOrder_of_strictMono {n : ℕ} [NeZero n] (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ) (hspan : θ ⟨n - 1, by omega⟩ - θ ⟨0, by omega⟩ < 2 * Real.pi) :
    IsStrictCyclicCCWOrder θ := by
  refine (isStrictCyclicCCWOrder_iff).mpr ⟨fun i ↦ ?_,
    sum_includedAngle_eq_two_pi_of_strictMono hn hmono⟩
  have h1mod : (1 : Fin n).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hi : i.1 = n - 1
  · have hcn : cyclicNext i = ⟨0, by omega⟩ := by
      ext
      rw [cyclicNext_apply, Fin.val_add, h1mod, hi, Nat.sub_add_cancel (by omega : 1 ≤ n),
        Nat.mod_self]
    have hlt : θ (cyclicNext i) < θ i := by
      rw [hcn]; exact hmono (Fin.lt_def.mpr (by simp [hi]; omega))
    have hθi : θ i = θ ⟨n - 1, by omega⟩ := congrArg θ (Fin.ext hi)
    rw [includedAngle_def, angleWrapOffset_of_neg (sub_neg.mpr hlt), hcn, hθi]
    linarith
  · have hnext_val : (cyclicNext i).1 = i.1 + 1 := by
      rw [cyclicNext_apply, Fin.val_add, h1mod]; exact Nat.mod_eq_of_lt (by omega)
    have hlt : θ i < θ (cyclicNext i) := hmono (Fin.lt_def.mpr (by rw [hnext_val]; omega))
    rw [includedAngle_def, angleWrapOffset_of_nonneg (sub_nonneg.mpr hlt.le)]
    linarith

/-- Strictly increasing sequences in `(-π, π]` satisfy `IsStrictCyclicCCWOrder`. -/
theorem isStrictCyclicCCWOrder_of_strictMono_Ioc {n : ℕ} [NeZero n] (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ) (hIoc : ∀ i : Fin n, θ i ∈ Set.Ioc (-Real.pi) Real.pi) :
    IsStrictCyclicCCWOrder θ :=
  isStrictCyclicCCWOrder_of_strictMono hn hmono
    (by linarith [(hIoc ⟨0, by omega⟩).1, (hIoc ⟨n - 1, by omega⟩).2])

private def cyclicWalk {n : ℕ} [NeZero n] (i₀ : Fin n) : ℕ → Fin n
  | 0 => i₀
  | k + 1 => cyclicNext (cyclicWalk i₀ k)

private lemma cyclicWalk_val {n : ℕ} [NeZero n] (i₀ : Fin n) (k : ℕ) :
    (cyclicWalk i₀ k).val = (i₀.val + k) % n := by
  induction k with
  | zero => simp [cyclicWalk, Nat.mod_eq_of_lt i₀.isLt]
  | succ k ih =>
    simp only [cyclicWalk, cyclicNext_apply, Fin.val_add, Fin.val_one']
    rw [ih, ← Nat.add_mod, Nat.add_assoc]

private lemma exists_cyclicWalk_lt {n : ℕ} [NeZero n] (i₀ j₀ : Fin n) :
    ∃ m : ℕ, m < n ∧ cyclicWalk i₀ m = j₀ := by
  let m : ℕ := if i₀.val ≤ j₀.val then j₀.val - i₀.val else n - i₀.val + j₀.val
  refine ⟨m, by dsimp [m]; split_ifs <;> omega, ?_⟩
  ext; rw [cyclicWalk_val]; dsimp [m]; split_ifs with h
  · rw [show i₀.val + (j₀.val - i₀.val) = j₀.val by omega, Nat.mod_eq_of_lt j₀.isLt]
  · rw [show i₀.val + (n - i₀.val + j₀.val) = n + j₀.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt j₀.isLt]

private lemma exists_lifted_includedAngles {n : ℕ} [NeZero n] (hn : 2 ≤ n) {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF t₀) (r t₀))) :
    ∃ (θ : Fin n → ℝ → ℝ) (k : Fin n → ℤ),
      (∀ j : Fin n, IsAngleLiftOn (fun s ↦ estRelPos (pF s) (r s) j) (Ici 0) (θ j)) ∧
      (∀ i : Fin n, ContinuousOn
        (fun t ↦ θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)) (Ici 0)) ∧
      (∀ i : Fin n, θ (cyclicNext i) t₀ - θ i t₀ + (k i : ℝ) * (2 * Real.pi) =
        estIncludedAngle (pF t₀) (r t₀) i) ∧
      (∀ t : ℝ, ∑ i : Fin n, (θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)) =
        2 * Real.pi) ∧
      (∀ t ≥ 0, (∀ j : Fin n, 0 < θ (cyclicNext j) t - θ j t + (k j : ℝ) * (2 * Real.pi)) →
        (∀ i : Fin n, estIncludedAngle (pF t) (r t) i =
          θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)) ∧
          IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) := by
  have hlift_ex : ∀ j : Fin n, ∃ θj : ℝ → ℝ,
      IsAngleLiftOn (fun s ↦ estRelPos (pF s) (r s) j) (Ici 0) θj := fun j ↦
    exists_isAngleLift_Ici (hcl.continuousOn_estRelPos j) fun s hs ↦ hcl.estRelPos_ne_zero j hs
  let θ : Fin n → ℝ → ℝ := fun j ↦ Classical.choose (hlift_ex j)
  have hlift : ∀ j : Fin n, IsAngleLiftOn (fun s ↦ estRelPos (pF s) (r s) j) (Ici 0) (θ j) :=
    fun j ↦ Classical.choose_spec (hlift_ex j)
  have hk_ex : ∀ i : Fin n, ∃ ki : ℤ,
      estIncludedAngle (pF t₀) (r t₀) i = θ (cyclicNext i) t₀ - θ i t₀ + (ki : ℝ) * (2 * Real.pi) :=
    fun i ↦ by
      obtain ⟨mi, hmi⟩ := exists_int_eq_add_of_cos_sin_eq (hcl.estRelPos_ne_zero i ht₀)
        ((isAngleLiftOn_iff.mp (hlift i)).2 t₀ ht₀)
      obtain ⟨mn, hmn⟩ := exists_int_eq_add_of_cos_sin_eq
        (hcl.estRelPos_ne_zero (cyclicNext i) ht₀)
        ((isAngleLiftOn_iff.mp (hlift (cyclicNext i))).2 t₀ ht₀)
      rw [estIncludedAngle_apply, includedAngle_def, angleWrapOffset_def]
      split_ifs
      · exact ⟨mi - mn, by simp only [estRelAngle_apply]; push_cast; linarith⟩
      · exact ⟨mi - mn + 1, by simp only [estRelAngle_apply]; push_cast; linarith⟩
  let k : Fin n → ℤ := fun i ↦ Classical.choose (hk_ex i)
  have hk_eq : ∀ i : Fin n,
      θ (cyclicNext i) t₀ - θ i t₀ + (k i : ℝ) * (2 * Real.pi) =
        estIncludedAngle (pF t₀) (r t₀) i := fun i ↦ (Classical.choose_spec (hk_ex i)).symm
  have htel : ∀ t : ℝ, ∑ i : Fin n, (θ (cyclicNext i) t - θ i t) = 0 := fun t ↦ by
    have hperm : ∑ i : Fin n, θ (cyclicNext i) t = ∑ i : Fin n, θ i t :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i ↦ θ i t
    rw [Finset.sum_sub_distrib, hperm, sub_self]
  have hsum_k : ∑ i : Fin n, (k i : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
    have hsum0 : ∑ i : Fin n, (θ (cyclicNext i) t₀ - θ i t₀ + (k i : ℝ) * (2 * Real.pi)) =
        2 * Real.pi := by
      simp_rw [fun i ↦ (hk_eq i).trans (estIncludedAngle_apply _ _ i)]
      exact (isStrictCyclicCCWOrder_iff.mp hord₀).2
    rwa [Finset.sum_add_distrib, htel t₀, zero_add] at hsum0
  have hsum_all : ∀ t : ℝ, ∑ i : Fin n,
      (θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)) = 2 * Real.pi := fun t ↦ by
    rw [Finset.sum_add_distrib, htel t, zero_add, hsum_k]
  refine ⟨θ, k, hlift, fun i ↦ (((isAngleLiftOn_iff.mp (hlift (cyclicNext i))).1).sub
    ((isAngleLiftOn_iff.mp (hlift i)).1)).add continuousOn_const, hk_eq, hsum_all,
    fun t ht hpos ↦ ?_⟩
  have hlt : ∀ i : Fin n, θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi) < 2 * Real.pi :=
    fun i ↦ by
      have hpair : (θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)) +
          (θ (cyclicNext (cyclicNext i)) t - θ (cyclicNext i) t +
            (k (cyclicNext i) : ℝ) * (2 * Real.pi)) =
          ∑ j ∈ ({i, cyclicNext i} : Finset (Fin n)),
            (θ (cyclicNext j) t - θ j t + (k j : ℝ) * (2 * Real.pi)) :=
        by rw [Finset.sum_pair (cyclicNext_ne_self hn i).symm]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, cyclicNext i})
        fun j _ _ ↦ (hpos j).le
      linarith [hpos (cyclicNext i), hsum_all t]
  have hinc : ∀ i : Fin n,
      estIncludedAngle (pF t) (r t) i = θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi) :=
    fun i ↦ by
      have heq := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) i
        (hcl.estRelPos_ne_zero i ht) (hcl.estRelPos_ne_zero (cyclicNext i) ht)
        ((isAngleLiftOn_iff.mp (hlift i)).2 t ht)
        ((isAngleLiftOn_iff.mp (hlift (cyclicNext i))).2 t ht) ⟨hpos i, hlt i⟩
      rw [estIncludedAngle_apply, estRelAngle_def, heq]
  exact ⟨hinc, (isStrictCyclicCCWOrder_iff).mpr
    ⟨fun i ↦ by rw [← estIncludedAngle_apply, hinc i]; exact hpos i,
     by simp_rw [← estIncludedAngle_apply, hinc]; exact hsum_all t⟩⟩

private lemma uniform_radii_post_t0_barrier {n : ℕ} [NeZero n] (hn : 2 ≤ n) {P : SpacingPattern n}
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_z α₂ k_δ α₃ : ℝ} (hkδ : 0 < k_δ) (hα₃ : 0 < α₃) {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF t₀) (r t₀))) (ρ_c : ℝ → ℝ)
    (hρ_pos : ∀ t ≥ t₀, 0 < ρ_c t)
    (hρ_eq : ∀ t ≥ t₀, ∀ i : Fin n, estRadius (pF t) (r t) i = ρ_c t) :
    (∀ t ≥ t₀, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      ContinuousOn (fun t ↦ estAngleErr P (pF t) (r t)) (Ici t₀) ∧
      (∀ t > t₀, ∀ i : Fin n,
        HasDerivAt (fun s ↦ estAngleErr P (pF s) (r s) i)
          (angleConsensusField k_δ α₃ P.desiredAngles (fun _ ↦ ρ_c t)
            (estAngleErr P (pF t) (r t)) i) t) ∧
      ∑ i : Fin n, P.desiredAngles i * ρ_c t₀ * estAngleErr P (pF t₀) (r t₀) i = 0 := by
  obtain ⟨θ, k, hlift, hΔ_cont, hΔ₀, hΔ_sum, hΔ_to_ord⟩ :=
    exists_lifted_includedAngles hn hcl ht₀ hord₀
  let Δθ : Fin n → ℝ → ℝ := fun i t ↦ θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)
  have hΔ_sum' : ∀ t : ℝ, ∑ i : Fin n, Δθ i t = 2 * Real.pi := hΔ_sum
  have hΔ₀' : ∀ i : Fin n, Δθ i t₀ = estIncludedAngle (pF t₀) (r t₀) i := hΔ₀
  let δtilde : ℝ → Fin n → ℝ := fun t i ↦ Δθ i t / P.desiredAngles i - 1
  have hsum_δ : ∀ t : ℝ, ∑ i : Fin n, P.desiredAngles i * δtilde t i = 0 := fun t ↦ by
    have hterm : ∀ i : Fin n, P.desiredAngles i * δtilde t i = Δθ i t - P.desiredAngles i :=
      fun i ↦ by dsimp [δtilde]; rw [mul_sub, mul_div_cancel₀ _ (ha_pos i).ne', mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, hΔ_sum' t, ha_sum, sub_self]
  have hδ₀_gt : ∀ i : Fin n, -1 < δtilde t₀ i := fun i ↦ by
    have hpos : 0 < Δθ i t₀ / P.desiredAngles i := by
      rw [hΔ₀' i, estIncludedAngle_apply]
      exact div_pos ((isStrictCyclicCCWOrder_iff.mp hord₀).1 i) (ha_pos i)
    dsimp [δtilde]; linarith
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (δtilde t₀)
  let m : ℝ := (δmin - 1) / 2
  have hδmin_le : δmin ≤ 0 := by
    by_contra hpos
    have hsum_pos : 0 < ∑ i : Fin n, P.desiredAngles i * δtilde t₀ i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (ha_pos i)
        ((not_le.mp hpos).trans_le (Finset.inf'_le _ (Finset.mem_univ i)))) Finset.univ_nonempty
    linarith [hsum_δ t₀]
  have hδmin_gt : -1 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ₀_gt i
  have hm_gt : -1 < m := by dsimp [m]; linarith
  have hm_lt : m < 0 := by dsimp [m]; linarith
  have hm₀ : ∀ i : Fin n, m < δtilde t₀ i := fun i ↦
    lt_of_lt_of_le (by dsimp [m]; linarith) (Finset.inf'_le _ (Finset.mem_univ i))
  have hδ_cont : ContinuousOn δtilde (Ici 0) :=
    continuousOn_pi.mpr fun i ↦ ((hΔ_cont i).div_const _).sub continuousOn_const
  have hbar : ∀ t ≥ t₀, ∀ i : Fin n, m < δtilde t i := by
    intro t ht i
    by_contra hle
    obtain ⟨tstar, ⟨htstar_gt, _⟩, j₁, h_gt_before, h_ge_tstar, hj₁_eq⟩ :=
      exists_first_exit_le (hδ_cont.mono (Ici_subset_Ici.mpr ht₀)) hm₀ ht ⟨i, not_lt.mp hle⟩
    have htstar_pos : 0 < tstar := ht₀.trans_lt htstar_gt
    have hΔ_pos_tstar : ∀ j : Fin n, 0 < Δθ j tstar := fun j ↦ by
      have hm_le : -1 < δtilde tstar j := hm_gt.trans_le (h_ge_tstar j)
      exact (div_pos_iff_of_pos_right (ha_pos j)).mp (by dsimp [δtilde] at hm_le; linarith)
    have herr_tstar : ∀ j : Fin n, estAngleErr P (pF tstar) (r tstar) j = δtilde tstar j :=
      fun j ↦ by rw [estAngleErr_apply, (hΔ_to_ord tstar htstar_pos.le hΔ_pos_tstar).1 j]
    have hex_gt : ∃ j₂ : Fin n, m < δtilde tstar j₂ := by
      by_contra hall; push Not at hall
      have hall_eq : ∀ j : Fin n, δtilde tstar j = m := fun j ↦ le_antisymm (hall j) (h_ge_tstar j)
      have hneg_sum : ∑ j : Fin n, P.desiredAngles j * δtilde tstar j < 0 := by
        simp_rw [hall_eq, ← Finset.sum_mul]
        exact mul_neg_of_pos_of_neg
          (Finset.sum_pos (fun j _ ↦ ha_pos j) Finset.univ_nonempty) hm_lt
      linarith [hsum_δ tstar]
    obtain ⟨j₂, hj₂_gt⟩ := hex_gt
    obtain ⟨mdist, _, hwalk_mdist⟩ := exists_cyclicWalk_lt j₁ j₂
    classical
    let Q : ℕ → Prop := fun s ↦ m < δtilde tstar (cyclicWalk j₁ s)
    have hex_k : ∃ s : ℕ, Q s := ⟨mdist, by dsimp [Q]; rwa [hwalk_mdist]⟩
    let kstar : ℕ := Nat.find hex_k
    have hkstar_spec : m < δtilde tstar (cyclicWalk j₁ kstar) := Nat.find_spec hex_k
    have hkstar_pos : 0 < kstar := by
      by_contra hk0
      have h0 : kstar = 0 := by omega
      rw [h0] at hkstar_spec; change m < δtilde tstar j₁ at hkstar_spec; linarith [hj₁_eq]
    let i₀ : Fin n := cyclicWalk j₁ (kstar - 1)
    have hi₀_eq : δtilde tstar i₀ = m :=
      le_antisymm (not_lt.mp (Nat.find_min hex_k (by omega))) (h_ge_tstar i₀)
    have hnext_gt : m < δtilde tstar (cyclicNext i₀) := by
      change m < δtilde tstar (cyclicWalk j₁ ((kstar - 1) + 1))
      rw [Nat.sub_add_cancel hkstar_pos]; exact hkstar_spec
    have hder := (((hasDerivAt_angleLift_of_closedLoop hcl hlift (cyclicNext i₀) htstar_pos).sub
      (hasDerivAt_angleLift_of_closedLoop hcl hlift i₀ htstar_pos)).add_const
        ((k i₀ : ℝ) * (2 * Real.pi))).div_const (P.desiredAngles i₀) |>.sub_const 1
    have hder_eq : ((enclosingAngularCtrl k_δ α₃ P.desiredAngularVel
          (estAngleErr P (pF tstar) (r tstar) (cyclicNext i₀)) /
          estRadius (pF tstar) (r tstar) (cyclicNext i₀) -
        enclosingAngularCtrl k_δ α₃ P.desiredAngularVel
          (estAngleErr P (pF tstar) (r tstar) i₀) /
          estRadius (pF tstar) (r tstar) i₀) / P.desiredAngles i₀) =
        (k_δ / (P.desiredAngles i₀ * ρ_c tstar)) *
          (ODE.signedPow (1 / α₃) (δtilde tstar (cyclicNext i₀)) -
            ODE.signedPow (1 / α₃) (δtilde tstar i₀)) := by
      rw [herr_tstar (cyclicNext i₀), herr_tstar i₀, hρ_eq tstar htstar_gt.le (cyclicNext i₀),
        hρ_eq tstar htstar_gt.le i₀, enclosingAngularCtrl_apply, enclosingAngularCtrl_apply]
      field_simp [(ha_pos i₀).ne', (hρ_pos tstar htstar_gt.le).ne']; ring
    have hsp_lt := ODE.strictMono_signedPow (one_div_pos.mpr hα₃) (hi₀_eq.symm ▸ hnext_gt)
    have hd_pos : 0 < (k_δ / (P.desiredAngles i₀ * ρ_c tstar)) *
        (ODE.signedPow (1 / α₃) (δtilde tstar (cyclicNext i₀)) -
          ODE.signedPow (1 / α₃) (δtilde tstar i₀)) :=
      mul_pos (div_pos hkδ (mul_pos (ha_pos i₀) (hρ_pos tstar htstar_gt.le))) (sub_pos.mpr hsp_lt)
    exact absurd_first_exit_pos_deriv htstar_gt (fun s hs ↦ h_gt_before s hs i₀) hi₀_eq
      (hder.congr_deriv hder_eq) hd_pos
  have h_all : ∀ t ≥ t₀,
      (∀ i : Fin n, estIncludedAngle (pF t) (r t) i = Δθ i t) ∧
        IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t)) := fun t ht ↦
    hΔ_to_ord t (ht₀.trans ht) fun j ↦ by
      have hm_lt_j : -1 < δtilde t j := hm_gt.trans (hbar t ht j)
      exact (div_pos_iff_of_pos_right (ha_pos j)).mp (by dsimp [δtilde] at hm_lt_j; linarith)
  have herr_eq_δ : ∀ t ∈ Ici t₀, estAngleErr P (pF t) (r t) = δtilde t := fun t ht ↦ by
    ext i; rw [estAngleErr_apply, (h_all t ht).1 i]
  refine ⟨fun t ht ↦ (h_all t ht).2,
    (hδ_cont.mono (Ici_subset_Ici.mpr ht₀)).congr herr_eq_δ, fun t ht i ↦ ?_, ?_⟩
  · have hpos_inc : 0 < estIncludedAngle (pF t) (r t) i := by
      rw [estIncludedAngle_apply]; exact (isStrictCyclicCCWOrder_iff.mp (h_all t ht.le).2).1 i
    have hder := hasDerivAt_estAngleErr hcl i (ht₀.trans_lt ht) hpos_inc
    have hρ_fun : estRadius (pF t) (r t) = fun _ ↦ ρ_c t := funext (hρ_eq t ht.le)
    rwa [hρ_fun, exactAngleErrDeriv_eq_angleConsensusField_of_uniform_radii P k_δ α₃ (ρ_c t)
      (hρ_pos t ht.le).ne' (fun j ↦ (ha_pos j).ne')] at hder
  · calc ∑ i : Fin n, P.desiredAngles i * ρ_c t₀ * estAngleErr P (pF t₀) (r t₀) i
        = ρ_c t₀ * ∑ i : Fin n, P.desiredAngles i * δtilde t₀ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun (herr_eq_δ t₀ le_rfl) i]; ring
      _ = 0 := by rw [hsum_δ t₀, mul_zero]

private lemma t2_nonneg {k_z α₂ V_z : ℝ} (hkz : 0 < k_z) (hα₂ : 1 < α₂) (hV : 0 ≤ V_z) :
    0 ≤ (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂)) := by
  have h1 : 0 < α₂ := by linarith
  have h2 : 0 < α₂ - 1 := by linarith
  positivity

/-- **Repaired Theorem 4 (, post-$T_2$)**:
if the estimated polar angles are strictly CCW cyclic ordered at the radial settling time $T_2$,
then radial errors vanish for $t \ge T_2$, strict cyclic CCW ordering persists for all $t \ge T_2$,
and included-angle errors vanish in finite time $T_3 \ge T_2$. -/
theorem enclosingController_finiteTime_postT2 {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_z α₂ k_δ α₃ : ℝ} (hkz : 0 < k_z) (hα₂ : 1 < α₂) (hkδ : 0 < k_δ) (hα₃ : 1 < α₃)
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (hord :
      let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
      let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
      IsStrictCyclicCCWOrder (estRelAngle (pF T₂) (r T₂))) :
    let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
    (∀ t ≥ T₂, ∀ i : Fin n, estRadiusErr P (pF t) (r t) i = 0) ∧
      (∀ t ≥ T₂, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      ∃ T₃ ≥ T₂, ∀ t ≥ T₃, ∀ i : Fin n, estAngleErr P (pF t) (r t) i = 0 := by
  intro V_z T₂
  have hT₂_nonneg : 0 ≤ T₂ := t2_nonneg hkz hα₂ (estRadiusLyapunov_nonneg P (pF 0) (r 0))
  have hz_zero : ∀ t ≥ T₂, ∀ i : Fin n, estRadiusErr P (pF t) (r t) i = 0 :=
    estRadiusErr_finiteTime_zero hcl hkz hα₂
  have hρ_eq : ∀ t ≥ T₂, ∀ i : Fin n, estRadius (pF t) (r t) i = P.desiredRadius := fun t ht i ↦ by
    have hz := hz_zero t ht i; rw [estRadiusErr_apply] at hz; linarith
  obtain ⟨hord_post, hcont_post, hderiv_post, hsum_post⟩ := uniform_radii_post_t0_barrier hn ha_pos
    ha_sum hkδ (by linarith) hcl hT₂_nonneg hord (fun _ ↦ P.desiredRadius) (fun _ _ ↦ hρd) hρ_eq
  obtain ⟨c, hc_pos, hdec⟩ := angleConsensus_lyapunov_finiteTime_decay hkδ hα₃ ha_pos (fun _ ↦ hρd)
  let δ : ℝ → Fin n → ℝ := fun s ↦ estAngleErr P (pF (T₂ + s)) (r (T₂ + s))
  have hδ_cont : ContinuousOn δ (Ici 0) := hcont_post.comp
    (continuous_const.add continuous_id).continuousOn fun s (hs : 0 ≤ s) ↦ show T₂ ≤ T₂ + s by
      linarith
  have hδ_deriv : ∀ s > 0, ∀ i : Fin n, HasDerivAt (fun u ↦ δ u i)
      (angleConsensusField k_δ α₃ P.desiredAngles (fun _ ↦ P.desiredRadius) (δ s) i) s :=
    fun s hs i ↦ by
      have hcomp := (hderiv_post (T₂ + s) (by linarith) i).comp s
        (by simpa using (hasDerivAt_id s).const_add T₂)
      rwa [mul_one] at hcomp
  have hdec_res := (hdec δ hδ_cont hδ_deriv (by simpa [δ, add_zero] using hsum_post)).1
  let ΔT : ℝ := weightedAngleLyapunov k_δ α₃ P.desiredAngles (fun _ ↦ P.desiredRadius) (δ 0) ^
      ((α₃ - 1) / (α₃ + 1)) / (c * ((α₃ - 1) / (α₃ + 1)))
  have hΔT_nonneg : 0 ≤ ΔT := div_nonneg
    (Real.rpow_nonneg (weightedAngleLyapunov_nonneg hkδ (by linarith)
      (fun i ↦ (ha_pos i).le) (fun _ ↦ hρd.le) (δ 0)) _)
    (mul_pos hc_pos (div_pos (by linarith) (by linarith))).le
  refine ⟨hz_zero, hord_post, T₂ + ΔT, by linarith, fun t ht i ↦ ?_⟩
  simpa [δ, add_sub_cancel] using congrFun (hdec_res (t - T₂) (by linarith)) i

/-- Odd-exponent corollary of `enclosingController_finiteTime_postT2` matching Theorem 4's
parameterization `α₂ = p₂ / q₂`, `α₃ = p₃ / q₃`. -/
theorem enclosingController_finiteTime_postT2_of_odd {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_z k_δ : ℝ} (hkz : 0 < k_z) (hkδ : 0 < k_δ) {p₂ q₂ p₃ q₃ : ℕ}
    (_hp₂ : Odd p₂) (_hq₂ : Odd q₂) (hq₂_pos : 0 < q₂) (hpq₂ : q₂ < p₂)
    (_hp₃ : Odd p₃) (_hq₃ : Odd q₃) (hq₃_pos : 0 < q₃) (hpq₃ : q₃ < p₃)
    {pF r rDot : ℝ → Fin n → Vec2}
    (hcl : IsEnclosingClosedLoop P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) pF r rDot)
    (hord :
      let α₂ : ℝ := (p₂ : ℝ) / q₂
      let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
      let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
      IsStrictCyclicCCWOrder (estRelAngle (pF T₂) (r T₂))) :
    let α₂ : ℝ := (p₂ : ℝ) / q₂
    let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
    (∀ t ≥ T₂, ∀ i : Fin n, estRadiusErr P (pF t) (r t) i = 0) ∧
      (∀ t ≥ T₂, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      ∃ T₃ ≥ T₂, ∀ t ≥ T₃, ∀ i : Fin n, estAngleErr P (pF t) (r t) i = 0 :=
  enclosingController_finiteTime_postT2 hn hρd ha_pos ha_sum hkz
    ((one_lt_div (by exact_mod_cast hq₂_pos)).mpr (by exact_mod_cast hpq₂))
    hkδ ((one_lt_div (by exact_mod_cast hq₃_pos)).mpr (by exact_mod_cast hpq₃)) hcl hord

/-- **Repaired Theorem 4 (equal initial radii)**: if all followers start with equal positive
estimated radius `ρ₀ > 0` and strict cyclic CCW angular order, then cyclic order persists for all
`t ≥ 0`, radial errors vanish for `t ≥ T₂`, and included-angle errors vanish in finite time
`T₃ ≥ 0`. -/
theorem enclosingController_finiteTime_equal_init_radii {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_z α₂ k_δ α₃ : ℝ} (hkz : 0 < k_z) (hα₂ : 1 < α₂) (hkδ : 0 < k_δ) (hα₃ : 1 < α₃)
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_eq : ∀ i : Fin n, estRadius (pF 0) (r 0) i = ρ₀)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0))) :
    let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
    (∀ t ≥ 0, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      (∀ t ≥ T₂, ∀ i : Fin n, |estRadius (pF t) (r t) i - P.desiredRadius| = 0) ∧
      ∃ T₃ ≥ 0, ∀ t ≥ T₃, ∀ i : Fin n,
        |estIncludedAngle (pF t) (r t) i - P.desiredAngles i| = 0 := by
  intro V_z T₂
  have hρ_eq : ∀ t ≥ 0, ∀ i : Fin n, estRadius (pF t) (r t) i = estRadius (pF t) (r t) 0 :=
    fun t ht i ↦ estRadiusErr_eq_of_eq_init hcl hkz.le (by linarith)
      (by simp only [estRadiusErr_apply, hρ₀_eq i, hρ₀_eq 0]) t ht
  have hρ_pos : ∀ t ≥ 0, 0 < estRadius (pF t) (r t) 0 := fun t ht ↦ by
    have hbd := (estRadius_lower_bound hcl hkz (by linarith) 0 ht).1
    rw [hρ₀_eq 0] at hbd; exact lt_of_lt_of_le (lt_min hρd hρ₀_pos) hbd
  obtain ⟨hord_all, _, _, _⟩ := uniform_radii_post_t0_barrier hn ha_pos ha_sum hkδ (by linarith)
    hcl le_rfl hord₀ (fun t ↦ estRadius (pF t) (r t) 0) hρ_pos hρ_eq
  have hT₂_nonneg : 0 ≤ T₂ := t2_nonneg hkz hα₂ (estRadiusLyapunov_nonneg P (pF 0) (r 0))
  obtain ⟨hz_zero, _, T₃, hT₃_ge, hδ_zero⟩ := enclosingController_finiteTime_postT2 hn hρd ha_pos
    ha_sum hkz hα₂ hkδ hα₃ hcl (hord_all T₂ hT₂_nonneg)
  refine ⟨hord_all, fun t ht i ↦ ?_, T₃, hT₂_nonneg.trans hT₃_ge, fun t ht i ↦ ?_⟩
  · have hz := hz_zero t ht i; rw [estRadiusErr_apply] at hz; rw [hz, abs_zero]
  · have hδ := hδ_zero t ht i
    rw [estAngleErr_apply, sub_eq_zero, div_eq_one_iff_eq (ha_pos i).ne'] at hδ
    rw [hδ, sub_self, abs_zero]

/-- **Repaired Theorem 4 (heterogeneous initial radii with angular-drift margin)**: if initial
angles are strictly CCW cyclic ordered and the `[0, T₂]` angular-drift bound satisfies
`T₂ * (2 * k_δ * M_δ ^ (1 / α₃) / ρ_min + |w_d| * (ρ_max - ρ_min) / ρ_min ^ 2) < θ_min`, then
strict cyclic CCW ordering persists for all `t ≥ 0` and both `z` and `δ` settle to `0` in finite
time. -/
theorem enclosingController_finiteTime_hetero_margin {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_z α₂ k_δ α₃ : ℝ} (hkz : 0 < k_z) (hα₂ : 1 < α₂) (hkδ : 0 < k_δ) (hα₃ : 1 < α₃)
    {pF r rDot : ℝ → Fin n → Vec2} (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)))
    (hmargin :
      let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
      let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
      let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
      let M_δ : ℝ := 2 * Real.pi / a_min - 1
      let ρ_min : ℝ := min P.desiredRadius
        (Finset.univ.inf' Finset.univ_nonempty (estRadius (pF 0) (r 0)))
      let ρ_max : ℝ := max P.desiredRadius
        (Finset.univ.sup' Finset.univ_nonempty (estRadius (pF 0) (r 0)))
      let θ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (estIncludedAngle (pF 0) (r 0))
      T₂ * (2 * k_δ * M_δ ^ (1 / α₃) / ρ_min +
        |P.desiredAngularVel| * (ρ_max - ρ_min) / ρ_min ^ 2) < θ_min) :
    let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
    (∀ t ≥ 0, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      (∀ t ≥ T₂, ∀ i : Fin n, estRadiusErr P (pF t) (r t) i = 0) ∧
      ∃ T₃ ≥ T₂, ∀ t ≥ T₃, ∀ i : Fin n, estAngleErr P (pF t) (r t) i = 0 := by
  intro V_z T₂
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
  let M_δ : ℝ := 2 * Real.pi / a_min - 1
  let ρ_min : ℝ := min P.desiredRadius
    (Finset.univ.inf' Finset.univ_nonempty (estRadius (pF 0) (r 0)))
  let ρ_max : ℝ := max P.desiredRadius
    (Finset.univ.sup' Finset.univ_nonempty (estRadius (pF 0) (r 0)))
  let θ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (estIncludedAngle (pF 0) (r 0))
  let B : ℝ := 2 * k_δ * M_δ ^ (1 / α₃) / ρ_min +
    |P.desiredAngularVel| * (ρ_max - ρ_min) / ρ_min ^ 2
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos i
  have ha_min_le_pi : a_min ≤ Real.pi := by
    have hsum_le : ∑ _i : Fin n, a_min ≤ ∑ i : Fin n, P.desiredAngles i :=
      Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha_sum] at hsum_le
    have h2 : (2 : ℝ) * a_min ≤ (n : ℝ) * a_min :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha_min_pos.le
    linarith
  have hM_ge : 1 ≤ M_δ := by
    dsimp [M_δ]; linarith [(le_div_iff₀ ha_min_pos).mpr (by linarith : 2 * a_min ≤ 2 * Real.pi)]
  have hM_nonneg : 0 ≤ M_δ := by linarith
  have hρ_min_pos : 0 < ρ_min := lt_min hρd ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    (estRadius_pos_iff (pF 0) (r 0) i).mpr (hcl.estRelPos_ne_zero i le_rfl))
  have hρ_sub : 0 ≤ ρ_max - ρ_min := sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  have hρ_bd : ∀ t ≥ 0, ∀ i : Fin n,
      ρ_min ≤ estRadius (pF t) (r t) i ∧ estRadius (pF t) (r t) i ≤ ρ_max := fun t ht i ↦ by
    have hbd := estRadius_lower_bound hcl hkz (by linarith) i ht
    exact ⟨(min_le_min_left P.desiredRadius (Finset.inf'_le _ (Finset.mem_univ i))).trans hbd.1,
      hbd.2.trans (max_le_max_left P.desiredRadius (Finset.le_sup' _ (Finset.mem_univ i)))⟩
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hT₂_nonneg : 0 ≤ T₂ := t2_nonneg hkz hα₂ (estRadiusLyapunov_nonneg P (pF 0) (r 0))
  obtain ⟨θ, k, hlift, hΔ_cont, hΔ₀, _, hΔ_to_ord⟩ :=
    exists_lifted_includedAngles hn hcl le_rfl hord₀
  let Δθ : Fin n → ℝ → ℝ := fun i t ↦ θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi)
  have hΔ₀' : ∀ i : Fin n, Δθ i 0 = estIncludedAngle (pF 0) (r 0) i := hΔ₀
  have hΔ_pos_Icc : ∀ t ∈ Icc (0 : ℝ) T₂, ∀ i : Fin n, 0 < Δθ i t := by
    intro t ht i
    by_contra hle
    have hm₀ : ∀ j : Fin n, 0 < Δθ j 0 := fun j ↦ by
      rw [hΔ₀' j, estIncludedAngle_apply]; exact (isStrictCyclicCCWOrder_iff.mp hord₀).1 j
    obtain ⟨tstar, ⟨htstar_pos, htstar_le⟩, j₁, h_gt_before, _, hj₁_eq⟩ :=
      exists_first_exit_le (f := fun s j ↦ Δθ j s) (continuousOn_pi.mpr hΔ_cont) hm₀ ht.1
        ⟨i, not_lt.mp hle⟩
    let f' : ℝ → ℝ := fun s ↦
      enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P (pF s) (r s) (cyclicNext j₁)) /
          estRadius (pF s) (r s) (cyclicNext j₁) -
        enclosingAngularCtrl k_δ α₃ P.desiredAngularVel (estAngleErr P (pF s) (r s) j₁) /
          estRadius (pF s) (r s) j₁
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Δθ j₁) f' htstar_pos
      ((hΔ_cont j₁).mono Icc_subset_Ici_self)
      (fun s hs ↦ ((hasDerivAt_angleLift_of_closedLoop hcl hlift (cyclicNext j₁)
        hs.1).fun_sub (hasDerivAt_angleLift_of_closedLoop hcl hlift j₁ hs.1)).add_const
        ((k j₁ : ℝ) * (2 * Real.pi)))
    have hc_ord := hΔ_to_ord c hc.1.le (h_gt_before c ⟨hc.1.le, hc.2⟩)
    have hsp_bd : ∀ j : Fin n,
        |ODE.signedPow (1 / α₃) (estAngleErr P (pF c) (r c) j)| ≤ M_δ ^ (1 / α₃) := fun j ↦ by
      have hlt_2pi : estIncludedAngle (pF c) (r c) j < 2 * Real.pi := by
        rw [estIncludedAngle_apply]
        exact includedAngle_lt_two_pi_of_isStrictCyclicCCWOrder hc_ord.2 j
      have hpos_j : 0 < estIncludedAngle (pF c) (r c) j := by
        rw [estIncludedAngle_apply]; exact (isStrictCyclicCCWOrder_iff.mp hc_ord.2).1 j
      have hdiv_ub := (div_lt_div_of_pos_right hlt_2pi (ha_pos j)).trans_le
        (div_le_div_of_nonneg_left (by positivity) ha_min_pos
          (Finset.inf'_le _ (Finset.mem_univ j)))
      have hdiv_lb := div_pos hpos_j (ha_pos j)
      rw [ODE.abs_signedPow (by positivity : (1 / α₃ : ℝ) ≠ 0)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (by rw [estAngleErr_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    have hterm_bd : ∀ j : Fin n,
        |k_δ * ODE.signedPow (1 / α₃) (estAngleErr P (pF c) (r c) j) / estRadius (pF c) (r c) j| ≤
          k_δ * M_δ ^ (1 / α₃) / ρ_min := fun j ↦ by
      have hρj := (hρ_bd c hc.1.le j).1
      rw [abs_div, abs_of_pos (hρ_min_pos.trans_le hρj), abs_mul, abs_of_pos hkδ]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hsp_bd j) hkδ.le)
        hρ_min_pos hρj
    have hsplit : f' c =
        (k_δ * ODE.signedPow (1 / α₃) (estAngleErr P (pF c) (r c) (cyclicNext j₁)) /
            estRadius (pF c) (r c) (cyclicNext j₁) -
          k_δ * ODE.signedPow (1 / α₃) (estAngleErr P (pF c) (r c) j₁) /
            estRadius (pF c) (r c) j₁) +
        P.desiredAngularVel *
          ((estRadius (pF c) (r c) j₁ - estRadius (pF c) (r c) (cyclicNext j₁)) /
            (estRadius (pF c) (r c) (cyclicNext j₁) * estRadius (pF c) (r c) j₁)) := by
      dsimp [f']; rw [enclosingAngularCtrl_apply, enclosingAngularCtrl_apply]
      have hρ1 := (hρ_min_pos.trans_le (hρ_bd c hc.1.le (cyclicNext j₁)).1).ne'
      have hρ0 := (hρ_min_pos.trans_le (hρ_bd c hc.1.le j₁).1).ne'
      have halg : ∀ a b w ρ₁ ρ₀ : ℝ, ρ₁ ≠ 0 → ρ₀ ≠ 0 →
          (a + w) / ρ₁ - (b + w) / ρ₀ = (a / ρ₁ - b / ρ₀) + w * ((ρ₀ - ρ₁) / (ρ₁ * ρ₀)) :=
        fun a b w ρ₁ ρ₀ h1 h0 ↦ by field_simp [h1, h0]; ring
      exact halg _ _ _ _ _ hρ1 hρ0
    have hwd_bd :
        |P.desiredAngularVel *
          ((estRadius (pF c) (r c) j₁ - estRadius (pF c) (r c) (cyclicNext j₁)) /
            (estRadius (pF c) (r c) (cyclicNext j₁) * estRadius (pF c) (r c) j₁))| ≤
          |P.desiredAngularVel| * (ρ_max - ρ_min) / ρ_min ^ 2 := by
      have hbd0 := hρ_bd c hc.1.le j₁; have hbd1 := hρ_bd c hc.1.le (cyclicNext j₁)
      have hden : ρ_min ^ 2 ≤
          estRadius (pF c) (r c) (cyclicNext j₁) * estRadius (pF c) (r c) j₁ := by
        nlinarith [hρ_min_pos]
      rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hρ_min_pos) hden),
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_pos_of_pos hρ_min_pos) hden) (abs_nonneg _)
    have hf'_abs : |f' c| ≤ B := by
      rw [hsplit]
      have h1 := (abs_sub _ _).trans (add_le_add (hterm_bd (cyclicNext j₁)) (hterm_bd j₁))
      have hsum_eq : k_δ * M_δ ^ (1 / α₃) / ρ_min + k_δ * M_δ ^ (1 / α₃) / ρ_min =
          2 * k_δ * M_δ ^ (1 / α₃) / ρ_min := by ring
      linarith [(abs_add_le _ _).trans (add_le_add (h1.trans_eq hsum_eq) hwd_bd)]
    have hΔ0_le : Δθ j₁ 0 = tstar * (-f' c) := by
      have h1 := hslope.symm; rw [hj₁_eq, zero_sub, sub_zero, div_eq_iff htstar_pos.ne'] at h1
      linarith
    have hθ_min_le : θ_min ≤ Δθ j₁ 0 := by
      rw [hΔ₀' j₁]; exact Finset.inf'_le _ (Finset.mem_univ j₁)
    have hcontra : θ_min ≤ T₂ * B := hθ_min_le.trans (hΔ0_le ▸
      ((mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hf'_abs) htstar_pos.le).trans
        (mul_le_mul_of_nonneg_right (htstar_le.trans ht.2) hB_nonneg)))
    linarith [hmargin]
  have hord_Icc : ∀ t ∈ Icc (0 : ℝ) T₂, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t)) :=
    fun t ht ↦ (hΔ_to_ord t ht.1 (hΔ_pos_Icc t ht)).2
  obtain ⟨hz_zero, hord_post, T₃, hT₃_ge, hδ_zero⟩ := enclosingController_finiteTime_postT2 hn hρd
    ha_pos ha_sum hkz hα₂ hkδ hα₃ hcl (hord_Icc T₂ ⟨hT₂_nonneg, le_rfl⟩)
  refine ⟨fun t ht ↦ ?_, hz_zero, T₃, hT₃_ge, hδ_zero⟩
  rcases le_or_gt t T₂ with hle | hgt
  · exact hord_Icc t ⟨ht, hle⟩
  · exact hord_post t hgt.le

end Papers.arxiv_2202_00347
