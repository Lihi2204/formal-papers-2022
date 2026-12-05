/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06119.TransformedCoordinates

import PaperLib.Analysis.ODE.AnalyticFlow
import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global Three-Dimensional Semiflows, `r`-Axis Convergence, and Orthant Dynamics

Bounded-cylinder trapping, global forward real-analytic semiflow `\Phi^t` of `transformedField`,
invariant `r`-axis stable manifold convergence to the equilibrium, and global forward semiflow
`origSemiflow` on `nonnegOrthant3` for Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest
bimolecular mass-action system with a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.06119».exists_cylinder_trapping`: `r`-direction inward drift on bounded energy
  sublevels `{w | hamiltonianH κ ![w 0, w 1] ≤ L}`.
- `Papers.«arxiv-2210.06119».existsUnique_global_transformedSol`,
  `Papers.«arxiv-2210.06119».transformedSemiflow`,
  `Papers.«arxiv-2210.06119».transformedSemiflow_zero`,
  `Papers.«arxiv-2210.06119».hasDerivAt_transformedSemiflow`,
  `Papers.«arxiv-2210.06119».hasDerivWithinAt_transformedSemiflow_Ici`,
  `Papers.«arxiv-2210.06119».hasDerivAt_transformedSemiflow_of_pos`,
  `Papers.«arxiv-2210.06119».eqOn_Icc_transformedSemiflow`,
  `Papers.«arxiv-2210.06119».eqOn_Ici_transformedSemiflow`,
  `Papers.«arxiv-2210.06119».transformedSemiflow_add`,
  `Papers.«arxiv-2210.06119».transformedSemiflow_proj_planarFlow`,
  `Papers.«arxiv-2210.06119».analyticOnNhd_transformedSemiflow`.
- `Papers.«arxiv-2210.06119».transformedSemiflow_rAxis_coords`,
  `Papers.«arxiv-2210.06119».tendsto_transformedSemiflow_rAxis`,
  `Papers.«arxiv-2210.06119».tendsto_transformedSemiflow_zero_iff`.
- `Papers.«arxiv-2210.06119».existsUnique_global_origSol_nonneg`,
  `Papers.«arxiv-2210.06119».origSemiflow`,
  `Papers.«arxiv-2210.06119».origSemiflow_zero`,
  `Papers.«arxiv-2210.06119».origSemiflow_mem_nonnegOrthant3`,
  `Papers.«arxiv-2210.06119».hasDerivAt_origSemiflow`,
  `Papers.«arxiv-2210.06119».eqOn_Ici_origSemiflow`,
  `Papers.«arxiv-2210.06119».origSemiflow_add`,
  `Papers.«arxiv-2210.06119».origSemiflow_eq_coordPsiInv_transformedSemiflow`.

## Source correspondence

- `sections/3_analysis.tex`:
  - `r`-axis invariance and stable manifold convergence (`line 64`):
    `Papers.«arxiv-2210.06119».transformedSemiflow_rAxis_coords`,
    `Papers.«arxiv-2210.06119».tendsto_transformedSemiflow_rAxis`,
    `Papers.«arxiv-2210.06119».tendsto_transformedSemiflow_zero_iff`.
  - Bounded-cylinder trapping, global semiflow `\Phi^t`, joint analyticity, and `nonnegOrthant3`
    semiflow (`lines 75–81`): `Papers.«arxiv-2210.06119».exists_cylinder_trapping`,
    `Papers.«arxiv-2210.06119».transformedSemiflow`,
    `Papers.«arxiv-2210.06119».analyticOnNhd_transformedSemiflow`,
    `Papers.«arxiv-2210.06119».origSemiflow`,
    `Papers.«arxiv-2210.06119».origSemiflow_eq_coordPsiInv_transformedSemiflow`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped Topology

open ODE

namespace Papers.arxiv_2210_06119

/-- Bounded-cylinder trapping (`r`-direction inward drift): for any `L ≥ 0` and positive rates,
there exist `r_low < 0 < r_high` such that on the energy sublevel `{w | H(w_0, w_1) ≤ L}`,
`transformedField κ w 2 < 0` whenever `w 2 > r_high` and `0 < transformedField κ w 2` whenever
`w 2 < r_low`. -/
theorem exists_cylinder_trapping {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 ≤ L) :
    ∃ r_low r_high : ℝ, r_low < 0 ∧ 0 < r_high ∧
      (∀ w : Fin 3 → ℝ, hamiltonianH κ ![w 0, w 1] ≤ L → r_high < w 2 →
        transformedField κ w 2 < 0) ∧
      (∀ w : Fin 3 → ℝ, hamiltonianH κ ![w 0, w 1] ≤ L → w 2 < r_low →
        0 < transformedField κ w 2) := by
  have h0 := hκ 0; have h1 := hκ 1; have h3 := hκ 3; have ha := hopfAlpha_pos hκ
  let P : ℝ := Real.sqrt (2 * L / κ 1); let Q : ℝ := L / (2 * κ 3) + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hP_nn : 0 ≤ P := Real.sqrt_nonneg _
  have hbounds : ∀ w : Fin 3 → ℝ, hamiltonianH κ ![w 0, w 1] ≤ L → |w 0| ≤ P ∧ |w 1| ≤ Q := by
    intro w hw; simpa [max_eq_left hL, P, Q] using hamiltonianH_coord_bounds hκ hw
  let M : ℝ := κ 0 * P / hopfAlpha κ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hlog_nn : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
  let R : ℝ := Q + Real.log (M + 1) + 1; have hR_pos : 0 < R := by dsimp [R]; linarith
  have hαM : hopfAlpha κ * M = κ 0 * P + hopfAlpha κ := by dsimp [M]; field_simp [ha.ne']
  refine ⟨-R, R, neg_lt_zero.mpr hR_pos, hR_pos, ?_, ?_⟩
  · intro w hw hr; obtain ⟨hp, hq⟩ := hbounds w hw
    have hw1_ge : -Q ≤ w 1 := (abs_le.mp hq).1; have hw0_ge : -P ≤ w 0 := (abs_le.mp hp).1
    have hexp_neg : Real.exp (-w 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_pos : M + 1 < Real.exp (w 1 + w 2) :=
      (Real.exp_log (by linarith)).symm.trans_lt
        (Real.exp_lt_exp.mpr (by dsimp [R] at hr; linarith))
    have hmul := mul_lt_mul_of_pos_left (show M < Real.exp (w 1 + w 2) - Real.exp (-w 2) by
      linarith) ha
    simp only [transformedField_apply_two]; nlinarith
  · intro w hw hr; obtain ⟨hp, hq⟩ := hbounds w hw
    have hw1_le : w 1 ≤ Q := (abs_le.mp hq).2; have hw0_le : w 0 ≤ P := (abs_le.mp hp).2
    have hexp_pos : Real.exp (w 1 + w 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by dsimp [R] at hr; linarith)
    have hexp_neg : M + 1 < Real.exp (-w 2) :=
      (Real.exp_log (by linarith)).symm.trans_lt
        (Real.exp_lt_exp.mpr (by dsimp [R] at hr; linarith))
    have hmul := mul_lt_mul_of_pos_left (show M < Real.exp (-w 2) - Real.exp (w 1 + w 2) by
      linarith) ha
    simp only [transformedField_apply_two]; nlinarith

/-- Global forward existence and uniqueness for `transformedField κ` under positive rates. -/
theorem existsUnique_global_transformedSol {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (w₀ : Fin 3 → ℝ) :
    ∃ γ : ℝ → Fin 3 → ℝ,
      γ 0 = w₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (transformedField κ (γ t)) t) ∧
      ∀ δ : ℝ → Fin 3 → ℝ, δ 0 = w₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (transformedField κ (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let L : ℝ := hamiltonianH κ ![w₀ 0, w₀ 1]
  obtain ⟨r_low, r_high, _, _, hhigh, hlow⟩ :=
    exists_cylinder_trapping hκ (hamiltonianH_nonneg hκ ![w₀ 0, w₀ 1])
  let a : ℝ := min r_low (w₀ 2 - 1); let b : ℝ := max r_high (w₀ 2 + 1)
  have hw₀2_mem : w₀ 2 ∈ Icc a b := ⟨(min_le_right _ _).trans (by linarith),
    (by linarith : w₀ 2 ≤ w₀ 2 + 1).trans (le_max_right _ _)⟩
  let K : Set (Fin 3 → ℝ) := {w | hamiltonianH κ ![w 0, w 1] ≤ L ∧ w 2 ∈ Icc a b}
  have hK : IsCompact K := by
    let e : (Fin 3 → ℝ) ≃ₜ (Fin 2 → ℝ) × ℝ :=
      { toFun := fun w ↦ (![w 0, w 1], w 2)
        invFun := fun p ↦ ![p.1 0, p.1 1, p.2]
        left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
        continuous_toFun := by
          refine Continuous.prodMk (continuous_pi ?_) (continuous_apply 2)
          exact Fin.forall_fin_two.mpr ⟨continuous_apply 0, continuous_apply 1⟩
        continuous_invFun := continuous_pi fun i ↦ by
          fin_cases i
          · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
          · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
          · exact continuous_snd }
    have hpre : K = e ⁻¹' ({pq : Fin 2 → ℝ | hamiltonianH κ pq ≤ L} ×ˢ Icc a b) := by
      ext w; simp [K, e]
    rw [hpre, ← e.isCompact_image, e.image_preimage]
    exact (isCompact_hamiltonianH_sublevel hκ L).prod isCompact_Icc
  have htrap : ∀ (T : ℝ) (γ : ℝ → Fin 3 → ℝ), 0 < T → γ 0 = w₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧
        HasDerivWithinAt γ (transformedField κ (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ
    have hH_const : ∀ t ∈ Ico 0 T, hamiltonianH κ ![γ t 0, γ t 1] = L := fun t ht ↦ by
      have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ hamiltonianH κ ![γ r 0, γ r 1]) 0
          (Icc 0 t) s := fun s hs ↦ by
        have hc := hasDerivWithinAt_pi.mp
          ((hγ s (hsub hs)).2.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
        have hvec : HasDerivWithinAt (fun r ↦ (![γ r 0, γ r 1] : Fin 2 → ℝ))
            (planarField κ ![γ s 0, γ s 1]) (Icc 0 t) s :=
          hasDerivWithinAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hc 0, hc 1⟩)
        have hcomp := (hasFDerivAt_hamiltonianH κ ![γ s 0, γ s 1]).comp_hasDerivWithinAt s hvec
        exact hcomp.congr_deriv (by
          simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, planarField_apply_zero,
            planarField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring)
      have hdw : ∀ s ∈ interior (Icc 0 t),
          HasDerivWithinAt (fun r ↦ hamiltonianH κ ![γ r 0, γ r 1]) 0 (interior (Icc 0 t)) s :=
        fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset
      have hcont : ContinuousOn (fun r ↦ hamiltonianH κ ![γ r 0, γ r 1]) (Icc 0 t) :=
        fun s hs ↦ (hd s hs).continuousWithinAt
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont hdw
        (fun _ _ ↦ le_rfl)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont hdw
        (fun _ _ ↦ le_rfl)
      have heq : hamiltonianH κ ![γ t 0, γ t 1] = hamiltonianH κ ![γ 0 0, γ 0 1] :=
        le_antisymm (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
          (hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
      simpa [L, hγ0] using heq
    have hr_cont : ContinuousOn (fun s ↦ γ s 2) (Ico 0 T) := fun s hs ↦
      ((hasDerivWithinAt_pi.mp (hγ s hs).2 2).continuousWithinAt).mono Ico_subset_Ici_self
    have hr_d : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (fun r ↦ γ r 2) (transformedField κ (γ s) 2) (Ici s) s := fun s hs ↦
      (hasDerivWithinAt_pi.mp (hγ s hs).2 2).mono (Ici_subset_Ici.mpr hs.1)
    have hle_b : ∀ t ∈ Ico 0 T, γ t 2 ≤ b :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt hr_cont hr_d (by rw [hγ0]; exact hw₀2_mem.2)
        fun s hs hgt ↦ (hhigh (γ s) (hH_const s hs).le ((le_max_left _ _).trans_lt hgt)).le
    have hge_a : ∀ t ∈ Ico 0 T, a ≤ γ t 2 := fun t ht ↦ by
      have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := fun s ↦ -γ s 2) (B := -a)
        hr_cont.neg (fun s hs ↦ (hr_d s hs).neg)
        (show -γ 0 2 ≤ -a by rw [hγ0]; exact neg_le_neg hw₀2_mem.1)
        (fun s hs hgt ↦ neg_nonpos.mpr (hlow (γ s) (hH_const s hs).le
          (lt_of_lt_of_le (by linarith) (min_le_left _ _))).le) t ht
      linarith
    exact fun t ht ↦ ⟨(hH_const t ht).le, ⟨hge_a t ht, hle_b t ht⟩⟩
  have hcd1 : ContDiffOn ℝ 1 (transformedField κ) Set.univ :=
    ((contDiff_transformedField κ).of_le (by simp)).contDiffOn
  obtain ⟨γ, hγ0, hγ, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    hcd1 (mem_univ w₀) hK (subset_univ K) htrap
  exact ⟨γ, hγ0, fun t ht ↦ (hγ t ht).2.2,
    fun δ hδ0 hδ ↦ huniq δ hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)⟩

/-- Global forward semiflow `\Phi^t(p, q, r)` of `transformedField κ` for `t ≥ 0` (totalized to `0`
if `¬ ∀ i, 0 < κ i`). -/
noncomputable def transformedSemiflow (κ : Fin 4 → ℝ) (t : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if hκ : ∀ i, 0 < κ i then (existsUnique_global_transformedSol hκ w).choose t else 0

private lemma transformedSemiflow_eq_choose {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (w : Fin 3 → ℝ) :
    (fun s ↦ transformedSemiflow κ s w) = (existsUnique_global_transformedSol hκ w).choose := by
  ext s i; simp [transformedSemiflow, hκ]

/-- Initial condition `\Phi^0(w) = w` when `∀ i, 0 < κ i`. -/
@[simp] theorem transformedSemiflow_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (w : Fin 3 → ℝ) :
    transformedSemiflow κ 0 w = w := by
  rw [congrFun (transformedSemiflow_eq_choose hκ w) 0]
  exact (existsUnique_global_transformedSol hκ w).choose_spec.1

/-- Two-sided derivative of `t ↦ transformedSemiflow κ t w` at every `t ≥ 0`. -/
theorem hasDerivAt_transformedSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (w : Fin 3 → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ transformedSemiflow κ s w)
      (transformedField κ (transformedSemiflow κ t w)) t := by
  have hfun := transformedSemiflow_eq_choose hκ w
  rw [hfun, congrFun hfun t]; exact (existsUnique_global_transformedSol hκ w).choose_spec.2.1 t ht

/-- Derivative within `[0, ∞)` of `t ↦ transformedSemiflow κ t w` for `t ≥ 0`. -/
theorem hasDerivWithinAt_transformedSemiflow_Ici {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (w : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ transformedSemiflow κ s w)
      (transformedField κ (transformedSemiflow κ t w)) (Ici 0) t :=
  (hasDerivAt_transformedSemiflow hκ w ht).hasDerivWithinAt

/-- Derivative of `t ↦ transformedSemiflow κ t w` at every `t > 0`. -/
theorem hasDerivAt_transformedSemiflow_of_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (w : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ transformedSemiflow κ s w)
      (transformedField κ (transformedSemiflow κ t w)) t :=
  hasDerivAt_transformedSemiflow hκ w ht.le

/-- Uniqueness on `[0, T]` for forward solutions of `transformedField κ`. -/
theorem eqOn_Icc_transformedSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → Fin 3 → ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (transformedField κ (γ t)) (Icc 0 T) t)
    {w : Fin 3 → ℝ} (hγ0 : γ 0 = w) :
    EqOn γ (fun t ↦ transformedSemiflow κ t w) (Icc 0 T) :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (a := 0) (b := T) (t₀ := 0)
    ⟨le_rfl, hT⟩ (by rw [hγ0, transformedSemiflow_zero hκ]) hγ_cont
    (fun t ht ↦ (hasDerivAt_transformedSemiflow hκ w ht.1).continuousAt.continuousWithinAt)
    hγ_ode (fun t ht ↦ (hasDerivAt_transformedSemiflow hκ w ht.1).hasDerivWithinAt)
    (fun _ _ ↦ analyticAt_transformedField κ _)

/-- Uniqueness on `[0, ∞)` for forward solutions of `transformedField κ`. -/
theorem eqOn_Ici_transformedSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {w : Fin 3 → ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ0 : γ 0 = w)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (transformedField κ (γ t)) (Ici 0) t) :
    EqOn γ (fun t ↦ transformedSemiflow κ t w) (Ici 0) := by
  rw [transformedSemiflow_eq_choose hκ w]
  exact (existsUnique_global_transformedSol hκ w).choose_spec.2.2 γ hγ0 hγ

/-- Semigroup property `\Phi^{s + t}(w) = \Phi^s(\Phi^t(w))` for `0 ≤ s` and `0 ≤ t`. -/
theorem transformedSemiflow_add {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (w : Fin 3 → ℝ) :
    transformedSemiflow κ (s + t) w = transformedSemiflow κ s (transformedSemiflow κ t w) := by
  have hshift : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ transformedSemiflow κ (u + t) w)
        (transformedField κ (transformedSemiflow κ (r + t) w)) (Ici 0) r := fun r hr ↦ by
    simpa [Function.comp_def] using
      ((hasDerivAt_transformedSemiflow hκ w (add_nonneg hr ht)).scomp r
        ((hasDerivAt_id r).add_const t)).hasDerivWithinAt
  exact eqOn_Ici_transformedSemiflow hκ (by simp) hshift hs

/-- Projection of `transformedSemiflow κ` onto the first two coordinates equals `planarFlow κ` for
every `t ≥ 0`. -/
theorem transformedSemiflow_proj_planarFlow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {t : ℝ}
    (ht : 0 ≤ t) (w : Fin 3 → ℝ) :
    ![transformedSemiflow κ t w 0, transformedSemiflow κ t w 1] = planarFlow κ t ![w 0, w 1] := by
  let γ : ℝ → Fin 2 → ℝ := fun s ↦ ![transformedSemiflow κ s w 0, transformedSemiflow κ s w 1]
  have hγ_ode : ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (planarField κ (γ s)) (Icc 0 t) s :=
    fun s hs ↦ by
      have hc := hasDerivAt_pi.mp (hasDerivAt_transformedSemiflow hκ w hs.1)
      refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (hc 0).hasDerivWithinAt
      · exact (hc 1).hasDerivWithinAt
  exact eqOn_Icc_planarFlow hκ (a := 0) (b := t) (t₀ := 0) ⟨le_rfl, ht⟩
    (fun s hs ↦ (hγ_ode s hs).continuousWithinAt) hγ_ode
    (by ext i; fin_cases i <;> simp [γ, transformedSemiflow_zero hκ, planarFlow_zero hκ])
    ⟨ht, le_rfl⟩

/-- Joint real-analyticity of `(w, t) ↦ transformedSemiflow κ t w` on `ℝ³ × (0, ∞)`. -/
theorem analyticOnNhd_transformedSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    AnalyticOnNhd ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ transformedSemiflow κ p.2 p.1)
      (Set.univ ×ˢ Ioi 0) :=
  ODE.analyticOnNhd_semiflow_of_analyticOnNhd isOpen_univ (analyticOnNhd_transformedField κ)
    (fun w _ ↦ transformedSemiflow_zero hκ w)
    (fun w _ _ ht ↦ (hasDerivAt_transformedSemiflow hκ w ht).continuousAt.continuousWithinAt)
    (fun w _ _ ht ↦ ⟨mem_univ _, hasDerivWithinAt_transformedSemiflow_Ici hκ w ht⟩)

/-- Invariance of the `r`-axis `{p = 0, q = 0}` under `transformedSemiflow κ` (`0 ≤ t`). -/
theorem transformedSemiflow_rAxis_coords {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {t : ℝ}
    (ht : 0 ≤ t) (r₀ : ℝ) :
    transformedSemiflow κ t ![0, 0, r₀] 0 = 0 ∧ transformedSemiflow κ t ![0, 0, r₀] 1 = 0 := by
  have hproj := transformedSemiflow_proj_planarFlow hκ ht ![0, 0, r₀]
  have h0 : (![![0, 0, r₀] 0, ![0, 0, r₀] 1] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  rw [h0, planarFlow_zero_state hκ t] at hproj
  exact ⟨congrFun hproj 0, congrFun hproj 1⟩

/-- Convergence to `0` along the `r`-axis: for every `r₀ : ℝ`,
`transformedSemiflow κ t ![0, 0, r₀] → 0` as `t → ∞`. -/
theorem tendsto_transformedSemiflow_rAxis {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (r₀ : ℝ) :
    Tendsto (fun t ↦ transformedSemiflow κ t ![0, 0, r₀]) atTop (𝓝 0) := by
  have ha := hopfAlpha_pos hκ
  let r : ℝ → ℝ := fun t ↦ transformedSemiflow κ t ![0, 0, r₀] 2
  have hr_d : ∀ t ≥ 0, HasDerivAt r (hopfAlpha κ * (Real.exp (-r t) - Real.exp (r t))) t :=
    fun t ht ↦ by
      have hd := hasDerivAt_pi.mp (hasDerivAt_transformedSemiflow hκ ![0, 0, r₀] ht) 2
      obtain ⟨h0, h1⟩ := transformedSemiflow_rAxis_coords hκ ht r₀
      exact hd.congr_deriv (by
        simp only [r, transformedField_apply_two, h0, h1, mul_zero, zero_add])
  have hsinh_ineq (x : ℝ) : 2 * x ^ 2 ≤ x * (Real.exp x - Real.exp (-x)) := by
    let f : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
    have hf_d (u : ℝ) : HasDerivAt f (Real.exp u + Real.exp (-u) - 2) u :=
      (((Real.hasDerivAt_exp u).sub (hasDerivAt_neg u).exp).sub
        (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hf_mono : Monotone f := monotone_of_deriv_nonneg
      (fun u ↦ (hf_d u).differentiableAt) fun u ↦ by
        rw [(hf_d u).deriv]
        have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 := sq_nonneg _
        have hpos : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hneg : Real.exp (-u / 2) ^ 2 = Real.exp (-u) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hprod : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
          rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
        nlinarith
    have hf0 : f 0 = 0 := by simp [f]
    rcases le_or_gt 0 x with hx | hx
    · have hfx : 0 ≤ f x := hf0 ▸ hf_mono hx; dsimp [f] at hfx; nlinarith
    · have hfx : f x ≤ 0 := hf0 ▸ hf_mono hx.le; dsimp [f] at hfx; nlinarith
  let W : ℝ → ℝ := fun t ↦ r t ^ 2
  have hW_d : ∀ t ≥ 0, HasDerivAt W
      (2 * r t * (hopfAlpha κ * (Real.exp (-r t) - Real.exp (r t)))) t :=
    fun t ht ↦ (((hr_d t ht).mul (hr_d t ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ sq (r u))).congr_deriv (by ring)
  have hW_decay : ∀ t ≥ 0, W t ≤ W 0 * Real.exp (-4 * hopfAlpha κ * t) := fun t ht ↦ by
    let G : ℝ → ℝ := fun s ↦ W s * Real.exp (4 * hopfAlpha κ * s)
    have hG_anti : AntitoneOn G (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s hs ↦ ((hW_d s hs.1).continuousAt.mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt)
        (f' := fun s ↦ (2 * r s * (hopfAlpha κ * (Real.exp (-r s) - Real.exp (r s))) +
            4 * hopfAlpha κ * W s) * Real.exp (4 * hopfAlpha κ * s))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hlin : HasDerivAt (fun u ↦ 4 * hopfAlpha κ * u) (4 * hopfAlpha κ) s := by
            simpa using (hasDerivAt_id s).const_mul (4 * hopfAlpha κ)
          have hexp : HasDerivAt (fun u ↦ Real.exp (4 * hopfAlpha κ * u))
              (Real.exp (4 * hopfAlpha κ * s) * (4 * hopfAlpha κ)) s := hlin.exp
          exact (((hW_d s hs.1.le).mul hexp).congr_deriv (by ring)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
          have := hsinh_ineq (r s); dsimp [W]; nlinarith)
    have hle := hG_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp [G] at hle; simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-4 * hopfAlpha κ * t)).le
    rw [mul_assoc, ← Real.exp_add] at hmul
    simpa [show 4 * hopfAlpha κ * t + -4 * hopfAlpha κ * t = 0 by ring] using hmul
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hsq_tend : Tendsto W atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t ↦ sq_nonneg (r t))
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hW_decay t ht) ?_
      have hbot : Tendsto (fun t : ℝ ↦ (-4 * hopfAlpha κ) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (W 0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (W t)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [W, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  rw [tendsto_pi_nhds]
  intro i; fin_cases i
  · exact tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (transformedSemiflow_rAxis_coords hκ ht r₀).1.symm)
  · exact tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (transformedSemiflow_rAxis_coords hκ ht r₀).2.symm)
  · exact hr_tend

/-- Exact characterization of the stable manifold of `0` in `(p, q, r)` coordinates:
`transformedSemiflow κ t w → 0` as `t → ∞` if and only if `w 0 = 0 ∧ w 1 = 0`. -/
theorem tendsto_transformedSemiflow_zero_iff {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (w : Fin 3 → ℝ) :
    Tendsto (fun t ↦ transformedSemiflow κ t w) atTop (𝓝 0) ↔ w 0 = 0 ∧ w 1 = 0 := by
  refine ⟨fun htend ↦ ?_, fun ⟨hw0, hw1⟩ ↦ ?_⟩
  · have hH_cont : Continuous (fun z : Fin 3 → ℝ ↦ hamiltonianH κ ![z 0, z 1]) :=
      (continuous_hamiltonianH κ).comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_apply 0, continuous_apply 1⟩))
    have hH_tend : Tendsto (fun t ↦ hamiltonianH κ ![transformedSemiflow κ t w 0,
        transformedSemiflow κ t w 1]) atTop (𝓝 0) := by
      have h0 : (![(0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1] : Fin 2 → ℝ) = 0 := by
        ext i; fin_cases i <;> rfl
      have hcomp := (hH_cont.tendsto 0).comp htend
      rwa [h0, hamiltonianH_zero] at hcomp
    have hH_const : (fun t ↦ hamiltonianH κ ![transformedSemiflow κ t w 0,
        transformedSemiflow κ t w 1]) =ᶠ[atTop] fun _ ↦ hamiltonianH κ ![w 0, w 1] :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        dsimp only; rw [transformedSemiflow_proj_planarFlow hκ ht w, hamiltonianH_planarFlow hκ]
    have hpq0 : (![w 0, w 1] : Fin 2 → ℝ) = 0 := (hamiltonianH_eq_zero_iff hκ).mp
      (tendsto_nhds_unique (tendsto_const_nhds.congr' hH_const.symm) hH_tend)
    exact ⟨congrFun hpq0 0, congrFun hpq0 1⟩
  · have hw_eq : w = ![0, 0, w 2] := by ext i; fin_cases i <;> simp [hw0, hw1]
    rw [hw_eq]; exact tendsto_transformedSemiflow_rAxis hκ (w 2)

/-- Global forward existence and uniqueness on `[0, ∞)` in `nonnegOrthant3` for
`verticalHopfField κ` under positive rates and `κ 0 = κ 1 + κ 2`. -/
theorem existsUnique_global_origSol_nonneg {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    ∃ γ : ℝ → Fin 3 → ℝ,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ nonnegOrthant3 ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t) ∧
      ∀ δ : ℝ → Fin 3 → ℝ, δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (verticalHopfField κ (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  have h2 := hκ 2; have h3 := hκ 3
  have hcd1 : ContDiffOn ℝ 1 (verticalHopfField κ) Set.univ :=
    ((contDiff_verticalHopfField κ).of_le (by simp)).contDiffOn
  have hex : ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ), γ t ∈ nonnegOrthant3 ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t := by
    by_cases hxy : 0 < x₀ 0 ∧ 0 < x₀ 1
    · let γ : ℝ → Fin 3 → ℝ := fun t ↦ coordPsiInv κ (transformedSemiflow κ t (coordPsi κ x₀))
      have hγ0 : γ 0 = x₀ := by
        simp only [γ, transformedSemiflow_zero hκ]; exact coordPsiInv_coordPsi hκ hxy
      have hγ_ode : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (verticalHopfField κ (γ t)) t := fun t ht ↦
        hasDerivAt_coordPsiInv_comp hκ hcrit (hasDerivAt_transformedSemiflow hκ (coordPsi κ x₀) ht)
      have hγ_nn := nonnegOrthant3_along_verticalHopfField_Ici_zero (fun i ↦ (hκ i).le)
        (fun t ht ↦ (hγ_ode t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hγ_ode t ht.le) (hγ0.symm ▸ hx₀)
      exact ⟨γ, hγ0, fun t ht ↦ ⟨hγ_nn t ht, hγ_ode t ht⟩⟩
    · obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
        ODE.exists_maximalSolutionOn_open isOpen_univ hcd1 (mem_univ x₀)
      have hIci_sub : Ici (0 : ℝ) ⊆ J := by
        have hunb : ¬ BddAbove J := fun hbdd ↦ by
          have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
          rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
          have hb_pos : 0 < sSup J :=
            lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
          have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
            obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
            exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
          let B : ℝ := x₀ 0 + x₀ 1 + x₀ 2 + 2 * κ 3 * sSup J
          let K : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 ↦ Icc 0 B)
          have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
          have hγ_trap : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K := fun t ht ↦ by
            have hsub : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
            have hcont : ContinuousOn γ (Icc 0 t) :=
              fun s hs ↦ (hγ_sol s (hsub hs)).2.continuousAt.continuousWithinAt
            have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt γ (verticalHopfField κ (γ s)) s :=
              fun s hs ↦ (hγ_sol s (hsub (Ioo_subset_Icc_self hs))).2
            have hnn_Icc := nonnegOrthant3_along_verticalHopfField_Icc (fun i ↦ (hκ i).le) hcont
              hderiv (hγ0.symm ▸ hx₀)
            have hsum_le : γ t 0 + γ t 1 + γ t 2 ≤ x₀ 0 + x₀ 1 + x₀ 2 + 2 * κ 3 * t := by
              let F : ℝ → ℝ := fun s ↦ γ s 0 + γ s 1 + γ s 2 - 2 * κ 3 * s
              have hF_anti : AntitoneOn F (Icc 0 t) := by
                refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
                  (f' := fun s ↦ -2 * κ 2 * γ s 1 * γ s 2) ?_ ?_ ?_
                · have hc (i : Fin 3) : ContinuousOn (fun s ↦ γ s i) (Icc 0 t) :=
                    (continuous_apply i).comp_continuousOn hcont
                  exact (((hc 0).add (hc 1)).add (hc 2)).sub
                    (continuousOn_const.mul continuousOn_id)
                · intro s hs; rw [interior_Icc] at hs
                  have hd1 := hasDerivAt_sum_coords_verticalHopfField (hderiv s hs)
                  have hd2 : HasDerivAt (fun r : ℝ ↦ 2 * κ 3 * r) (2 * κ 3) s := by
                    simpa using (hasDerivAt_id s).const_mul (2 * κ 3)
                  exact ((hd1.sub hd2).congr_deriv (by ring)).hasDerivWithinAt
                · intro s hs; rw [interior_Icc] at hs
                  have hnn_s := hnn_Icc s (Ioo_subset_Icc_self hs)
                  have hmul : 0 ≤ 2 * κ 2 * γ s 1 * γ s 2 :=
                    mul_nonneg (mul_nonneg (by positivity) (hnn_s 1)) (hnn_s 2)
                  linarith
              have hle := hF_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
              dsimp [F] at hle; rw [hγ0, mul_zero, sub_zero] at hle; linarith
            have hnn_t := hnn_Icc t ⟨ht.1, le_rfl⟩
            have hsum_B : γ t 0 + γ t 1 + γ t 2 ≤ B := by dsimp [B]; nlinarith [ht.2]
            intro i _; refine ⟨hnn_t i, ?_⟩
            have h0t := hnn_t 0; have h1t := hnn_t 1; have h2t := hnn_t 2
            fin_cases i
            · change γ t 0 ≤ B; linarith
            · change γ t 1 ≤ B; linarith
            · change γ t 2 ≤ B; linarith
          obtain ⟨t, ht_Ioo, ht_notK⟩ :=
            (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
              (hescape hbdd K hK (subset_univ K))).exists
          exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
        intro t ht
        obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
        exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
      have hγ_ode : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (verticalHopfField κ (γ t)) t :=
        fun t ht ↦ (hγ_sol t (hIci_sub ht)).2
      have hγ_nn := nonnegOrthant3_along_verticalHopfField_Ici_zero (fun i ↦ (hκ i).le)
        (fun t ht ↦ (hγ_ode t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hγ_ode t ht.le) (hγ0.symm ▸ hx₀)
      exact ⟨γ, hγ0, fun t ht ↦ ⟨hγ_nn t ht, hγ_ode t ht⟩⟩
  obtain ⟨γ, hγ0, hγ⟩ := hex
  exact ⟨γ, hγ0, hγ, fun δ hδ0 hδ ↦
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hcd1
      (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)
      (fun t ht ↦ ⟨mem_univ _, (hγ t ht).2.hasDerivWithinAt⟩)
      (hδ0.trans hγ0.symm)⟩

/-- Global forward semiflow of `verticalHopfField κ` on `nonnegOrthant3` when `∀ i, 0 < κ i` and
`κ 0 = κ 1 + κ 2` (totalized to `0` otherwise). -/
noncomputable def origSemiflow (κ : Fin 4 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := by
  classical
  exact if hκ : ∀ i, 0 < κ i then
    if hcrit : κ 0 = κ 1 + κ 2 then
      if hx : x ∈ nonnegOrthant3 then
        (existsUnique_global_origSol_nonneg hκ hcrit hx).choose t
      else 0
    else 0
  else 0

private lemma origSemiflow_eq_choose {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) :
    (fun s ↦ origSemiflow κ s x) = (existsUnique_global_origSol_nonneg hκ hcrit hx).choose := by
  classical
  ext s i; simp [origSemiflow, hκ, hcrit, hx]

/-- Initial condition `origSemiflow κ 0 x = x` for `x ∈ nonnegOrthant3` at critical rates. -/
@[simp] theorem origSemiflow_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) : origSemiflow κ 0 x = x := by
  rw [congrFun (origSemiflow_eq_choose hκ hcrit hx) 0]
  exact (existsUnique_global_origSol_nonneg hκ hcrit hx).choose_spec.1

/-- Forward invariance of `nonnegOrthant3` under `origSemiflow κ` for `t ≥ 0`. -/
theorem origSemiflow_mem_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    origSemiflow κ t x ∈ nonnegOrthant3 := by
  rw [congrFun (origSemiflow_eq_choose hκ hcrit hx) t]
  exact ((existsUnique_global_origSol_nonneg hκ hcrit hx).choose_spec.2.1 t ht).1

/-- Differential equation satisfied by `t ↦ origSemiflow κ t x` for all `t ≥ 0`. -/
theorem hasDerivAt_origSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ origSemiflow κ s x) (verticalHopfField κ (origSemiflow κ t x)) t := by
  have hfun := origSemiflow_eq_choose hκ hcrit hx
  rw [hfun, congrFun hfun t]
  exact ((existsUnique_global_origSol_nonneg hκ hcrit hx).choose_spec.2.1 t ht).2

/-- Uniqueness on `[0, ∞)` for forward solutions of `verticalHopfField κ` starting in
`nonnegOrthant3`. -/
theorem eqOn_Ici_origSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) {δ : ℝ → Fin 3 → ℝ} (hδ0 : δ 0 = x)
    (hδ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (verticalHopfField κ (δ t)) (Ici 0) t) :
    EqOn δ (fun t ↦ origSemiflow κ t x) (Ici 0) := by
  rw [origSemiflow_eq_choose hκ hcrit hx]
  exact (existsUnique_global_origSol_nonneg hκ hcrit hx).choose_spec.2.2 δ hδ0 hδ

/-- Semigroup property `origSemiflow κ (s + t) x = origSemiflow κ s (origSemiflow κ t x)` for
`x ∈ nonnegOrthant3` and `0 ≤ s, 0 ≤ t`. -/
theorem origSemiflow_add {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    origSemiflow κ (s + t) x = origSemiflow κ s (origSemiflow κ t x) := by
  have hshift : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ origSemiflow κ (u + t) x)
        (verticalHopfField κ (origSemiflow κ (r + t) x)) (Ici 0) r := fun r hr ↦ by
    simpa [Function.comp_def] using
      ((hasDerivAt_origSemiflow hκ hcrit hx (add_nonneg hr ht)).scomp r
        ((hasDerivAt_id r).add_const t)).hasDerivWithinAt
  exact eqOn_Ici_origSemiflow hκ hcrit (origSemiflow_mem_nonnegOrthant3 hκ hcrit hx ht)
    (by simp) hshift hs

/-- Exact conjugacy between `origSemiflow κ` and `transformedSemiflow κ` for every
`x ∈ nonnegOrthant3 ∩ xyPosSet` and `t ≥ 0`. -/
theorem origSemiflow_eq_coordPsiInv_transformedSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx_nn : x ∈ nonnegOrthant3)
    (hx_xy : x ∈ xyPosSet) {t : ℝ} (ht : 0 ≤ t) :
    origSemiflow κ t x = coordPsiInv κ (transformedSemiflow κ t (coordPsi κ x)) := by
  let δ : ℝ → Fin 3 → ℝ := fun s ↦ coordPsiInv κ (transformedSemiflow κ s (coordPsi κ x))
  have hδ0 : δ 0 = x := by
    simp only [δ, transformedSemiflow_zero hκ]; exact coordPsiInv_coordPsi hκ hx_xy
  have hδ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt δ (verticalHopfField κ (δ s)) (Ici 0) s :=
    fun s hs ↦ (hasDerivAt_coordPsiInv_comp hκ hcrit
      (hasDerivAt_transformedSemiflow hκ (coordPsi κ x) hs)).hasDerivWithinAt
  exact (eqOn_Ici_origSemiflow hκ hcrit hx_nn hδ0 hδ ht).symm

end Papers.arxiv_2210_06119
