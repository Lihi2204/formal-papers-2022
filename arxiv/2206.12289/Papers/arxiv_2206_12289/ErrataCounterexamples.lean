module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Zagour, "Mathematical modeling of
   multilane vehicular traffic by discrete kinetic theory approach", arXiv:2206.12289 (v1),
   https://arxiv.org/abs/2206.12289, DOI: https://doi.org/10.1142/S0218202523500252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12289.GlobalWellPosedness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Documented Source Discrepancies (`arXiv:2206.12289v1`)

This module provides compiling Lean 4 counterexamples on genuine problem carriers for the four
discrepancies recorded in `README.md#formalization-notes`:

1. `caseIIIa_sum_eq_three_quarters`: in Section 3.3, Case III.a (`sn-article.tex`,
   Eqs. `\eqref{3.12}`–`\eqref{3.14}`, lines 356–385), the transition-table formulas for
   `1 < h = p < n` and `1 < r < L` sum to `1 - (1/2)(1 - α)(1 - L ρ⋆_r)(1 - L ρ⋆_{r-1})`, which
   equals `3/4 ≠ 1` at `α = 1/2` on an empty road (`ρ = 0`), violating normalization `\eqref{2.3}`
   and Assumption `(H1)`.
2. `zero_initial_horizon_bound_empty`: in Section 4.1 (`sn-article.tex`, line 650), the horizon
   upper bound `T < 1 / (4 C₁ ‖f₀‖₁)` has zero denominator at the admissible vacuum state
   `f₀ = 0` (`ρ₀ = 0 ∈ [0, 1]`), leaving no `T > 0` satisfying the unguarded inequality.
3. `exact_integrating_factor_identity` and `integrating_factor_missing_decay_counterexample`: in
   Section 4.1 (`sn-article.tex`, Eq. `\eqref{**}`, line 677), omitting `exp(-λ(t))` in front of
   the integral term overestimates the true integrating-factor identity
   `f_i^ℓ(t) = exp(-λ(t)) f_{i,0}^ℓ + exp(-λ(t)) ∫_0^t exp(λ(s)) G_i^ℓ(s) ds`
   on the concrete three-lane, six-velocity system `(section4_exampleKernel, section4_exampleInit)`.
4. `nonLipschitz_encounter_violates_lemma1`, `restricted_domain_H2_violates_positivity`, and
   `section4_exampleInit_and_singleCell_H2_domain`: in Section 4.1 (`sn-article.tex`, `(H1)`–`(H2)`,
   Lemma 1, and Theorem 1, lines 610–626), assuming only positivity and upper boundedness of `η^ℓ`
   on `[0, 1/L]` without Lipschitz regularity in `ρ` and without extending `(H1)`–`(H2)` to
   `[0, 1]^L` fails both Lemma 1's Lipschitz estimate
   `‖𝒥(f) - 𝒥(g)‖₁ ≤ C₁ (‖f‖₁ + ‖g‖₁) ‖f - g‖₁` (via `holderEncounter ρ = 1 + √|ρ - 1/6|`) and
   strict positivity on `[0, 1]` when `ρ_0 ∈ (1/L, 1]` (via `piecewiseOneThirdEncounter` at
   `ρ_0 = 0.6`).
-/

@[expose] public section

namespace Papers.arxiv_2206_12289

open Filter Topology MeasureTheory intervalIntegral

/-- Raw Case III.a transition table formula from `sn-article.tex`,
Eqs. `\eqref{3.12}`–`\eqref{3.14}` (lines 356–385) for `L = 3`, `n = 3`, candidate/field
velocity `h = p = 1` (0-indexed middle class `2` in 1-based indexing), and lane `r = 1`
(0-indexed middle lane `2` in 1-based indexing), evaluated at `α = 1/2` and zero density `ρ = 0`. -/
noncomputable def caseIIIaRawTable (ℓ i : Fin 3) : ℝ :=
  if ℓ = 1 then
    if i = 0 then 0
    else if i = 1 then 0
    else (1 / 2 : ℝ) * (1 / 2) * 1 * 1 * 0
  else if ℓ = 0 then
    if i = 0 then 0
    else if i = 1 then (1 / 2 : ℝ) * (1 / 2) * 1
    else 0
  else
    if i = 0 then 0
    else if i = 1 then (1 / 2 : ℝ) * (1 - 1 / 2) * 1
    else (1 / 2 : ℝ) * (1 / 2) * 1 * 1 * 1

/-- Counterexample 1: The raw Case III.a formulas `\eqref{3.12}`–`\eqref{3.14}` at `L = 3, n = 3`,
`r = 2, h = p = 2` (1-indexed), `α = 1/2`, and `ρ = 0` sum to `3/4 ≠ 1`, violating `\eqref{2.3}`
and Assumption `(H1)`. -/
theorem caseIIIa_sum_eq_three_quarters :
    (∑ ℓ : Fin 3, ∑ i : Fin 3, caseIIIaRawTable ℓ i) = 3 / 4 ∧
    (∑ ℓ : Fin 3, ∑ i : Fin 3, caseIIIaRawTable ℓ i) ≠ 1 := by
  have hsum : (∑ ℓ : Fin 3, ∑ i : Fin 3, caseIIIaRawTable ℓ i) = 3 / 4 := by
    simp only [Fin.sum_univ_three, caseIIIaRawTable]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- Counterexample 2: At the admissible vacuum initial state `f₀ = 0 : StateSpace 3 6`
(`IsNonneg 0` and `globalDensity 0 = 0 ∈ [0, 1]`), the unguarded horizon bound
`T < 1 / (4 C₁ ‖f₀‖₁)` from `sn-article.tex`, line 650 collapses to `T < 0`, so no `T > 0`
satisfies it, whereas `localTimeHorizon section4_exampleKernel (globalDensity 0) > 0`. -/
theorem zero_initial_horizon_bound_empty :
    IsNonneg (0 : StateSpace 3 6) ∧
    globalDensity (0 : StateSpace 3 6) ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ T : ℝ, 0 < T →
      ¬ T < 1 / (4 * collisionConst 3 6 section4_exampleKernel
        (2 * ‖(0 : StateSpace 3 6)‖) * ‖(0 : StateSpace 3 6)‖)) ∧
    0 < localTimeHorizon section4_exampleKernel (globalDensity (0 : StateSpace 3 6)) := by
  refine ⟨fun _ _ ↦ le_rfl, ?_, fun T hT hlt ↦ ?_,
    localTimeHorizon_pos section4_exampleKernel _⟩
  · simp [globalDensity_def, laneDensity_def]
  · simp only [norm_zero, mul_zero, div_zero] at hlt
    linarith

private lemma continuousOn_integral_Icc {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Set.Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have huIcc : ∀ (a b : ℝ), a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → Set.uIcc a b ⊆ Set.Icc 0 T := by
    intro a b ha hb z hz
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hz
      exact ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    · rw [Set.uIcc_of_ge hba] at hz
      exact ⟨hb.1.trans hz.1, hz.2.trans ha.2⟩
  have hint : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, IntervalIntegrable g volume a b :=
    fun a ha b hb ↦ (hg.mono (huIcc a b ha hb)).intervalIntegrable
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / B, div_pos hε hB, fun y hy hyx ↦ ?_⟩
  have hadj := integral_add_adjacent_intervals
    (hint 0 (Set.left_mem_Icc.mpr hT) x hx) (hint x hx y hy)
  have hsub : (∫ s in (0 : ℝ)..y, g s) - (∫ s in (0 : ℝ)..x, g s) = ∫ s in x..y, g s := by
    linarith
  rw [Real.dist_eq, hsub]
  have hbound : ‖∫ s in x..y, g s‖ ≤ B * |y - x| := by
    refine norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hsIcc : s ∈ Set.Icc 0 T := (Set.uIoc_subset_uIcc.trans (huIcc x y hx hy)) hs
    exact (hM s hsIcc).trans (le_max_left M 1)
  rw [Real.norm_eq_abs] at hbound
  rw [Real.dist_eq] at hyx
  calc |∫ s in x..y, g s| ≤ B * |y - x| := hbound
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hyx hB
    _ = ε := by field_simp [hB.ne']

private noncomputable def coordCLM {L n : ℕ} (p : Fin L × Fin n) : StateSpace L n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L × Fin n ↦ ℝ) p).comp
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin L × Fin n ↦ ℝ)).toContinuousLinearMap

/-- Exact integrating-factor identity for the local ODE `df_i^ℓ/dt + L_ℓ(t) f_i^ℓ(t) = G_i^ℓ(t)`:
`f_i^ℓ(t) = exp(-λ(t)) f_{i,0}^ℓ + exp(-λ(t)) ∫_0^t exp(λ(s)) G_i^ℓ(s) ds`, with the missing
`exp(-λ(t))` factor in front of the integral (`sn-article.tex`, Eq. `\eqref{**}`, line 677). -/
theorem exact_integrating_factor_identity {L n : ℕ} (K : HomogeneousKernel L n)
    {T : ℝ} (hT : 0 ≤ T) {f₀ : StateSpace L n} {f : ℝ → StateSpace L n}
    (hf : IsLocalHomogSolution K T f₀ f) (ℓ : Fin L) (i : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let rate : ℝ → ℝ := fun s ↦ homogLossRate K (f s) ℓ
    let lam : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, rate s
    f t (ℓ, i) = Real.exp (-lam t) * f₀ (ℓ, i) +
      Real.exp (-lam t) * ∫ s in (0 : ℝ)..t, Real.exp (lam s) * homogGain K (f s) (ℓ, i) := by
  intro rate lam
  have hrate_cont : ContinuousOn rate (Set.Icc 0 T) := by
    refine ContinuousOn.mul ?_ ?_
    · rw [Metric.continuousOn_iff]
      intro s hs ε hε
      let M := K.encounter_lip + 1
      have hM : 0 < M := by linarith [K.encounter_lip_nonneg]
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousOn_iff.mp hf.2.1 s hs (ε / M) (by positivity)
      refine ⟨δ, hδ, fun y hy hys ↦ ?_⟩
      rw [Real.dist_eq]
      have hρ1 := clampedDensityProfile_mem_Icc (f y) ℓ
      have hρ2 := clampedDensityProfile_mem_Icc (f s) ℓ
      calc |K.encounter ℓ (clampedDensityProfile (f y) ℓ) -
            K.encounter ℓ (clampedDensityProfile (f s) ℓ)|
          ≤ K.encounter_lip * |clampedDensityProfile (f y) ℓ -
              clampedDensityProfile (f s) ℓ| :=
            K.encounter_lipschitz ℓ _ _ hρ1.1 hρ1.2 hρ2.1 hρ2.2
        _ ≤ M * ‖f y - f s‖ := by
            have h1 := abs_clampedDensityProfile_sub_le (f y) (f s) ℓ
            have h2 : K.encounter_lip ≤ M := by simp [M]
            gcongr
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (@hδs y hy hys) hM
        _ = ε := by field_simp [hM.ne']
    · simp_rw [laneDensity_def]
      refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun j _ hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]
      exact ((PiLp.continuous_apply 1 _ (ℓ, j)).comp_continuousOn hf.2.1).add ih
  have hloss_cont : ContinuousOn (fun s ↦ homogLoss K (f s)) (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.2.1
    let R := max M 0
    have hR : 0 ≤ R := le_max_right _ _
    let C := 2 * (collisionConst L n K R * (2 * R)) + 1
    have hC : 0 < C := by
      have h1 := (collisionConst_pos L n K R).le
      positivity
    obtain ⟨δ, hδ, hδs⟩ := Metric.continuousOn_iff.mp hf.2.1 s hs (ε / C) (by positivity)
    refine ⟨δ, hδ, fun y hy hys ↦ ?_⟩
    have hyR : ‖f y‖ ≤ R := (hM y hy).trans (le_max_left _ 0)
    have hsR : ‖f s‖ ≤ R := (hM s hs).trans (le_max_left _ 0)
    have hsub : homogLoss K (f y) - homogLoss K (f s) =
        (homogGain K (f y) - homogGain K (f s)) -
        (homogCollision K (f y) - homogCollision K (f s)) := by
      simp only [homogCollision_def]
      abel
    rw [dist_eq_norm, hsub]
    calc ‖(homogGain K (f y) - homogGain K (f s)) -
          (homogCollision K (f y) - homogCollision K (f s))‖
        ≤ ‖homogGain K (f y) - homogGain K (f s)‖ +
            ‖homogCollision K (f y) - homogCollision K (f s)‖ := norm_sub_le _ _
      _ ≤ collisionConst L n K R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ +
            collisionConst L n K R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ := by
          have hg1 : ‖homogGain K (f y) - homogGain K (f s)‖ ≤
              collisionConst L n K R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ := by
            have h1 := homogGain_sub_norm_le K hyR hsR
            have h2 : max R 0 = R := max_eq_left hR
            rw [h2] at h1
            have hK := K.encounter_bound_pos.le
            have hKlip := K.encounter_lip_nonneg
            have hTlip := K.table_lip_nonneg
            have hnn : 0 ≤ (K.encounter_lip * R + K.encounter_bound) *
                (‖f y‖ + ‖f s‖) * ‖f y - f s‖ := by positivity
            have hsplit : collisionConst L n K R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ =
                ((K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
                  R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ +
                K.encounter_bound * (‖f y‖ + ‖f s‖) * ‖f y - f s‖) +
                (K.encounter_lip * R + K.encounter_bound) *
                  (‖f y‖ + ‖f s‖) * ‖f y - f s‖ := by
              rw [collisionConst_def, h2]
              ring
            linarith
          exact add_le_add hg1 (homogCollision_sub_norm_le K hyR hsR)
      _ ≤ C * ‖f y - f s‖ := by
          have hsum : ‖f y‖ + ‖f s‖ ≤ 2 * R := by linarith
          have hCp := (collisionConst_pos L n K R).le
          have hle : collisionConst L n K R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ +
              collisionConst L n K R * (‖f y‖ + ‖f s‖) * ‖f y - f s‖ ≤
              (2 * (collisionConst L n K R * (2 * R))) * ‖f y - f s‖ := by
            have : collisionConst L n K R * (‖f y‖ + ‖f s‖) ≤
                collisionConst L n K R * (2 * R) := by gcongr
            nlinarith [norm_nonneg (f y - f s)]
          have hle2 : 2 * (collisionConst L n K R * (2 * R)) ≤ C := by
            dsimp only [C]
            linarith
          exact hle.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _))
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (@hδs y hy hys) hC
      _ = ε := by field_simp [hC.ne']
  have hgain_cont : ContinuousOn (fun s ↦ homogGain K (f s) (ℓ, i)) (Set.Icc 0 T) := by
    have hsum_cont : ContinuousOn (fun s ↦ homogGain K (f s)) (Set.Icc 0 T) :=
      (((homogCollision_continuous K).comp_continuousOn hf.2.1).add hloss_cont).congr
        fun s _ ↦ by simp [homogCollision_def]
    exact (PiLp.continuous_apply 1 _ (ℓ, i)).comp_continuousOn hsum_cont
  have hrate_int : ∀ x ∈ Set.Icc 0 T, IntervalIntegrable rate volume 0 x := fun x hx ↦
    (hrate_cont.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hlam_cont : ContinuousOn lam (Set.Icc 0 T) :=
    continuousOn_integral_Icc hT hrate_cont
  let rhs : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (lam s) * homogGain K (f s) (ℓ, i)
  have hint_cont : ContinuousOn (fun s ↦ Real.exp (lam s) * homogGain K (f s) (ℓ, i))
      (Set.Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hlam_cont).mul hgain_cont
  have hrhs_int : ∀ x ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ Real.exp (lam s) * homogGain K (f s) (ℓ, i)) volume 0 x :=
    fun x hx ↦
      (hint_cont.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  let w : ℝ → ℝ := fun x ↦ Real.exp (lam x) * f x (ℓ, i) - rhs x
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp_continuousOn hlam_cont).mul
      ((PiLp.continuous_apply 1 _ (ℓ, i)).comp_continuousOn hf.2.1)).sub
      (continuousOn_integral_Icc hT hint_cont)
  have hw_deriv : ∀ x ∈ Set.Ioo 0 T, HasDerivAt w 0 x := by
    intro x hx
    have hnhds : Set.Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hlam_d : HasDerivAt lam (rate x) x :=
      intervalIntegral.integral_hasDerivAt_right (hrate_int x (Set.Ioo_subset_Icc_self hx))
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun y hy ↦ hrate_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)) x hx)
        (hrate_cont.continuousAt hnhds)
    have hf_d : HasDerivAt (fun y ↦ f y (ℓ, i)) (homogCollision K (f x) (ℓ, i)) x :=
      (coordCLM (ℓ, i)).hasFDerivAt.comp_hasDerivAt x
        ((hf.2.2 x (Set.Ioo_subset_Icc_self hx)).hasDerivAt hnhds)
    have hrhs_d : HasDerivAt rhs (Real.exp (lam x) * homogGain K (f x) (ℓ, i)) x :=
      intervalIntegral.integral_hasDerivAt_right (hrhs_int x (Set.Ioo_subset_Icc_self hx))
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun y hy ↦ hint_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)) x hx)
        (hint_cont.continuousAt hnhds)
    have hsub := ((hlam_d.exp).mul hf_d).sub hrhs_d
    convert hsub using 1
    simp only [homogCollision_def, PiLp.sub_apply, homogLoss_apply, rate]
    ring
  have hmono1 : MonotoneOn w (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hw_cont
      (fun x hx ↦ (hw_deriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hmono2 : MonotoneOn (fun x ↦ -w x) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hw_cont.neg
      (fun x hx ↦ (hw_deriv x (by rwa [interior_Icc] at hx)).neg.hasDerivWithinAt)
      (fun _ _ ↦ by simp)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
  have hle : w 0 ≤ w t := hmono1 h0 ht ht.1
  have hge : -w 0 ≤ -w t := hmono2 h0 ht ht.1
  have heq : w t = w 0 := by linarith
  have hw0 : w 0 = f₀ (ℓ, i) := by simp [w, lam, rhs, hf.1]
  rw [hw0] at heq
  have hmul : Real.exp (lam t) * f t (ℓ, i) = f₀ (ℓ, i) + rhs t := sub_eq_iff_eq_add.mp heq
  calc f t (ℓ, i)
      = Real.exp (-lam t) * (Real.exp (lam t) * f t (ℓ, i)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-lam t) * (f₀ (ℓ, i) + rhs t) := by rw [hmul]
    _ = Real.exp (-lam t) * f₀ (ℓ, i) + Real.exp (-lam t) * rhs t := mul_add _ _ _

/-- Counterexample 3: On the concrete three-lane, six-velocity system
`(section4_exampleKernel, section4_exampleInit)` (`L = 3, n = 6, ρ₀ = 0.6`), at any `t > 0`
the raw formula `exp(-λ(t)) f_{i,0}^ℓ + ∫_0^t exp(λ(s)) G_i^ℓ(s) ds` from `sn-article.tex`,
Eq. `\eqref{**}` (line 677) strictly exceeds `f_i^ℓ(t)` because `λ(t) > 0` and the gain integral
is strictly positive. -/
theorem integrating_factor_missing_decay_counterexample :
    ∃ f : ℝ → StateSpace 3 6,
      IsGlobalHomogSolution section4_exampleKernel section4_exampleInit f ∧
      ∀ t : ℝ, 0 < t →
        let rate : ℝ → ℝ := fun s ↦ homogLossRate section4_exampleKernel (f s) 0
        let lam : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, rate s
        f t (0, 0) < Real.exp (-lam t) * section4_exampleInit (0, 0) +
          ∫ s in (0 : ℝ)..t, Real.exp (lam s) * homogGain section4_exampleKernel (f s) (0, 0) := by
  have hρ₀ : globalDensity section4_exampleInit ∈ Set.Icc (0 : ℝ) 1 := by
    rw [section4_exampleInit_globalDensity]
    constructor <;> norm_num
  obtain ⟨f, hf, hprops, _⟩ :=
    existsUnique_global_solution section4_exampleKernel section4_exampleInit_nonneg hρ₀
  refine ⟨f, hf, fun t ht ↦ ?_⟩
  intro rate lam
  have hexact := exact_integrating_factor_identity section4_exampleKernel ht.le (hf.toLocal t) 0 0
    (Set.right_mem_Icc.mpr ht.le)
  dsimp only at hexact
  rw [hexact]
  have hrate_cont : ContinuousOn rate (Set.Icc 0 t) := by
    simp_rw [rate, homogLossRate_def, section4_exampleKernel_encounter, one_mul, laneDensity_def]
    refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun j _ hj ih ↦ ?_
    simp_rw [Finset.sum_insert hj]
    exact ((PiLp.continuous_apply 1 _ (0, j)).comp_continuousOn
      (hf.2.1.mono Set.Icc_subset_Ici_self)).add ih
  have hrate_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ rate s := by
    intro s hs
    simp only [rate, homogLossRate_def, section4_exampleKernel_encounter, one_mul, laneDensity_def]
    exact Finset.sum_nonneg fun j _ ↦ (hprops s hs.1).1 0 j
  have hrate0 : rate 0 = 0.3 := by
    have hf0 : f 0 = section4_exampleInit := hf.1
    simp only [rate, homogLossRate_def, section4_exampleKernel_encounter, one_mul, laneDensity_def,
      hf0, section4_exampleInit_apply]
    simp
    norm_num
  have hlam_pos : 0 < lam t := by
    obtain ⟨δ, hδ, hδ0⟩ := Metric.continuousOn_iff.mp hrate_cont 0
      (Set.left_mem_Icc.mpr ht.le) (0.15 : ℝ) (by norm_num)
    let b := min t (δ / 2)
    have hb_pos : 0 < b := lt_min ht (half_pos hδ)
    have hb_le_t : b ≤ t := min_le_left _ _
    have hpos_on : ∀ s ∈ Set.Ioo 0 b, 0 < rate s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le.trans hb_le_t⟩
      have hdist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [hs.2, min_le_right t (δ / 2)]
      have habs := @hδ0 s hsIcc hdist
      rw [Real.dist_eq, hrate0, abs_sub_lt_iff] at habs
      linarith
    have hint1 : IntervalIntegrable rate volume 0 b :=
      (hrate_cont.mono
        (Set.uIcc_of_le hb_pos.le ▸ Set.Icc_subset_Icc_right hb_le_t)).intervalIntegrable
    have hint2 : IntervalIntegrable rate volume b t :=
      (hrate_cont.mono
        (Set.uIcc_of_le hb_le_t ▸ Set.Icc_subset_Icc_left hb_pos.le)).intervalIntegrable
    have h1 : 0 < ∫ s in (0 : ℝ)..b, rate s :=
      intervalIntegral_pos_of_pos_on hint1 hpos_on hb_pos
    have h2 : 0 ≤ ∫ s in b..t, rate s :=
      integral_nonneg hb_le_t fun s hs ↦ hrate_nonneg s ⟨hb_pos.le.trans hs.1, hs.2⟩
    have hsplit : lam t = (∫ s in (0 : ℝ)..b, rate s) + (∫ s in b..t, rate s) :=
      (integral_add_adjacent_intervals hint1 hint2).symm
    linarith
  have hgain_eq : ∀ s : ℝ, homogGain section4_exampleKernel (f s) (0, 0) =
      (1 / 18 : ℝ) * ∑ r : Fin 3, (laneDensity (f s) r) ^ 2 := by
    intro s
    simp only [homogGain_apply, section4_exampleKernel_encounter, section4_exampleKernel_table,
      laneDensity_def, one_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, sq]
  have hgain_pos : ∀ s ∈ Set.Icc 0 t,
      0 < Real.exp (lam s) * homogGain section4_exampleKernel (f s) (0, 0) := by
    intro s hs
    refine mul_pos (Real.exp_pos _) ?_
    have hnonneg : IsNonneg (f s) := (hprops s hs.1).1
    have hmass : ‖f s‖ = 0.6 := by
      rw [(hprops s hs.1).2.1, section4_exampleInit_globalDensity]
    have hsum_lanes : laneDensity (f s) 0 + laneDensity (f s) 1 + laneDensity (f s) 2 = 0.6 := by
      have hgd : globalDensity (f s) = 0.6 := by
        rw [globalDensity_eq_norm_of_nonneg hnonneg, hmass]
      rw [globalDensity_def] at hgd
      simpa [Fin.sum_univ_three] using hgd
    have hsq_pos : 0 < ∑ r : Fin 3, (laneDensity (f s) r) ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (laneDensity (f s) 0 - laneDensity (f s) 1),
        sq_nonneg (laneDensity (f s) 1 - laneDensity (f s) 2),
        sq_nonneg (laneDensity (f s) 0 - laneDensity (f s) 2)]
    rw [hgain_eq]
    positivity
  have hgain_cont : ContinuousOn
      (fun s ↦ Real.exp (lam s) * homogGain section4_exampleKernel (f s) (0, 0))
      (Set.Icc 0 t) := by
    have hlam_c : ContinuousOn lam (Set.Icc 0 t) := continuousOn_integral_Icc ht.le hrate_cont
    have hg_c : ContinuousOn
        (fun s ↦ homogGain section4_exampleKernel (f s) (0, 0)) (Set.Icc 0 t) := by
      have heq : (fun s ↦ homogGain section4_exampleKernel (f s) (0, 0)) =
          fun s ↦ (1 / 18 : ℝ) * ∑ r : Fin 3, (laneDensity (f s) r) ^ 2 := funext hgain_eq
      rw [heq]
      refine continuousOn_const.mul ?_
      simp only [Fin.sum_univ_three]
      have hld : ∀ r : Fin 3, ContinuousOn (fun s ↦ laneDensity (f s) r) (Set.Icc 0 t) := by
        intro r
        simp_rw [laneDensity_def]
        refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun j _ hj ih ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact ((PiLp.continuous_apply 1 _ (r, j)).comp_continuousOn
          (hf.2.1.mono Set.Icc_subset_Ici_self)).add ih
      exact (((hld 0).mul (hld 0)).add (((hld 1).mul (hld 1)).add ((hld 2).mul (hld 2)))).congr
        fun s _ ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring
    exact (Real.continuous_exp.comp_continuousOn hlam_c).mul hg_c
  have hrhs_pos : 0 < ∫ s in (0 : ℝ)..t,
      Real.exp (lam s) * homogGain section4_exampleKernel (f s) (0, 0) :=
    intervalIntegral_pos_of_pos_on
      (hgain_cont.mono (Set.uIcc_of_le ht.le ▸ Set.Subset.rfl)).intervalIntegrable
      (fun s hs ↦ hgain_pos s (Set.Ioo_subset_Icc_self hs)) ht
  have hexp_lt : Real.exp (-lam t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith

/-- Continuous, strictly positive, bounded Hölder-`1/2` encounter rate
`η(ρ) = 1 + √|ρ - 1/6|` satisfying Assumption `(H2)` (`1 ≤ η(ρ) ≤ 2` on `[0, 1]`),
which fails to be Lipschitz continuous at `ρ = 1/6 ∈ [0, 1/3]`. -/
noncomputable def holderEncounter (ρ : ℝ) : ℝ :=
  1 + Real.sqrt |ρ - 1 / 6|

/-- Raw spatially homogeneous collision operator on `StateSpace 3 6` with encounter rate
`holderEncounter` and uniform transition table `𝒜 = 1 / 18` satisfying `(H1)` and `(H2)`. -/
noncomputable def rawHolderCollision (f : StateSpace 3 6) : StateSpace 3 6 :=
  WithLp.toLp 1 fun p : Fin 3 × Fin 6 ↦
    (∑ r : Fin 3, holderEncounter (laneDensity f r) *
      ∑ h : Fin 6, ∑ q : Fin 6, ((1 : ℝ) / 18) * f (r, h) * f (r, q)) -
      f p * (holderEncounter (laneDensity f p.1) * laneDensity f p.1)

private noncomputable def singleCellState (a : ℝ) : StateSpace 3 6 :=
  WithLp.toLp 1 fun p : Fin 3 × Fin 6 ↦ if p = (0, 0) then a else 0

private lemma singleCellState_norm {a : ℝ} (ha : 0 ≤ a) :
    ‖singleCellState a‖ = a := by
  rw [stateSpace_norm_eq_sum]
  simp [singleCellState, Fin.sum_univ_three, Fin.sum_univ_six, abs_of_nonneg ha]

private lemma singleCellState_laneDensity {a : ℝ} (r : Fin 3) :
    laneDensity (singleCellState a) r = if r = 0 then a else 0 := by
  rw [laneDensity_def]
  fin_cases r <;> simp [singleCellState]

private lemma rawHolderCollision_singleCell {a : ℝ} :
    rawHolderCollision (singleCellState a) (0, 0) =
      -((17 : ℝ) / 18) * holderEncounter a * a ^ 2 := by
  change (∑ r : Fin 3, holderEncounter (laneDensity (singleCellState a) r) *
      ∑ h : Fin 6, ∑ q : Fin 6,
        ((1 : ℝ) / 18) * singleCellState a (r, h) * singleCellState a (r, q)) -
      singleCellState a (0, 0) *
        (holderEncounter (laneDensity (singleCellState a) 0) *
          laneDensity (singleCellState a) 0) = _
  simp only [Fin.sum_univ_three, singleCellState_laneDensity, ↓reduceIte, one_ne_zero,
    Fin.reduceEq]
  simp [singleCellState]
  ring

/-- Counterexample 4: The continuous encounter rate `holderEncounter` (`1 ≤ η(ρ) ≤ 2` on `[0, 1]`)
paired with the uniform transition table `𝒜 = 1 / 18` satisfies every literal hypothesis of
`(H1)` and `(H2)` in `sn-article.tex` (lines 610–612), yet violates Lemma 1's Lipschitz estimate
`‖𝒥(f) - 𝒥(g)‖₁ ≤ C₁ (‖f‖₁ + ‖g‖₁) ‖f - g‖₁` (`sn-article.tex`, line 625) even on states
whose lane densities all lie in `[0, 1/3]`. -/
theorem nonLipschitz_encounter_violates_lemma1 :
    Continuous holderEncounter ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 1 ≤ holderEncounter ρ ∧ holderEncounter ρ ≤ 2) ∧
    ∀ C₁ : ℝ, 0 < C₁ → ∃ f g : StateSpace 3 6,
      IsNonneg f ∧ IsNonneg g ∧
      (∀ r : Fin 3, laneDensity f r ≤ 1 / 3 ∧ laneDensity g r ≤ 1 / 3) ∧
      C₁ * (‖f‖ + ‖g‖) * ‖f - g‖ < ‖rawHolderCollision f - rawHolderCollision g‖ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold holderEncounter
    exact continuous_const.add
      (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const)))
  · intro ρ hρ0 hρ1
    unfold holderEncounter
    have habs_nonneg : 0 ≤ |ρ - 1 / 6| := abs_nonneg _
    have habs_le : |ρ - 1 / 6| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hsqrt_le : Real.sqrt |ρ - 1 / 6| ≤ 1 := by
      calc Real.sqrt |ρ - 1 / 6| ≤ Real.sqrt 1 := Real.sqrt_le_sqrt habs_le
        _ = 1 := Real.sqrt_one
    exact ⟨by linarith [Real.sqrt_nonneg |ρ - 1 / 6|], by linarith⟩
  · intro C₁ hC₁
    let δ : ℝ := 17 / (648 * (C₁ + 1))
    have hδ : 0 < δ := by positivity
    let ε : ℝ := min (1 / 6) (δ ^ 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos hδ)
    have hε_le_sixth : ε ≤ 1 / 6 := min_le_left _ _
    have hε_le_sq : ε ≤ δ ^ 2 := min_le_right _ _
    refine ⟨singleCellState (1 / 6 + ε), singleCellState (1 / 6), ?_, ?_, ?_, ?_⟩
    · intro ℓ i
      change 0 ≤ if (ℓ, i) = (0, 0) then 1 / 6 + ε else 0
      split_ifs <;> linarith
    · intro ℓ i
      change 0 ≤ if (ℓ, i) = (0, 0) then (1 : ℝ) / 6 else 0
      split_ifs <;> norm_num
    · intro r
      fin_cases r
      · rw [singleCellState_laneDensity, singleCellState_laneDensity]
        simp
        constructor <;> linarith
      · simp [singleCellState_laneDensity]
      · simp [singleCellState_laneDensity]
    · have hf_norm : ‖singleCellState (1 / 6 + ε)‖ = 1 / 6 + ε :=
        singleCellState_norm (by linarith)
      have hg_norm : ‖singleCellState (1 / 6)‖ = 1 / 6 :=
        singleCellState_norm (by norm_num)
      have hdiff_eq : singleCellState (1 / 6 + ε) - singleCellState (1 / 6) =
          singleCellState ε := by
        ext p
        change (if p = (0, 0) then 1 / 6 + ε else 0) -
          (if p = (0, 0) then (1 : ℝ) / 6 else 0) = if p = (0, 0) then ε else 0
        split_ifs <;> ring
      have hdiff_norm : ‖singleCellState (1 / 6 + ε) - singleCellState (1 / 6)‖ = ε := by
        rw [hdiff_eq, singleCellState_norm hε_pos.le]
      have hsqrt_ε_le_δ : Real.sqrt ε ≤ δ := by
        calc Real.sqrt ε ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hε_le_sq
          _ = δ := Real.sqrt_sq hδ.le
      have hε_bound : ε ≤ δ * Real.sqrt ε := by
        calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
          _ ≤ δ * Real.sqrt ε :=
            mul_le_mul_of_nonneg_right hsqrt_ε_le_δ (Real.sqrt_nonneg ε)
      have hlhs : C₁ * (‖singleCellState (1 / 6 + ε)‖ + ‖singleCellState (1 / 6)‖) *
          ‖singleCellState (1 / 6 + ε) - singleCellState (1 / 6)‖ ≤
          (1 / 2) * C₁ * δ * Real.sqrt ε := by
        rw [hf_norm, hg_norm, hdiff_norm]
        have hsum : (1 / 6 + ε) + 1 / 6 ≤ 1 / 2 := by linarith
        calc C₁ * ((1 / 6 + ε) + 1 / 6) * ε
            ≤ C₁ * (1 / 2) * ε := by gcongr
          _ = (1 / 2) * C₁ * ε := by ring
          _ ≤ (1 / 2) * C₁ * (δ * Real.sqrt ε) := by
            have : 0 ≤ (1 / 2) * C₁ := by positivity
            gcongr
          _ = (1 / 2) * C₁ * δ * Real.sqrt ε := by ring
      have hcoord :
          (17 : ℝ) / 648 * Real.sqrt ε ≤
            |(rawHolderCollision (singleCellState (1 / 6 + ε)) -
              rawHolderCollision (singleCellState (1 / 6))) (0, 0)| := by
        change (17 : ℝ) / 648 * Real.sqrt ε ≤
          |rawHolderCollision (singleCellState (1 / 6 + ε)) (0, 0) -
            rawHolderCollision (singleCellState (1 / 6)) (0, 0)|
        rw [rawHolderCollision_singleCell, rawHolderCollision_singleCell]
        have he1 : holderEncounter (1 / 6 + ε) = 1 + Real.sqrt ε := by
          unfold holderEncounter
          have habs : |(1 / 6 + ε) - 1 / 6| = ε := by
            ring_nf
            exact abs_of_pos hε_pos
          rw [habs]
        have he2 : holderEncounter (1 / 6) = 1 := by
          unfold holderEncounter
          simp
        rw [he1, he2]
        have hpos_diff : (17 : ℝ) / 648 * Real.sqrt ε ≤
            (-((17 : ℝ) / 18) * 1 * (1 / 6) ^ 2) -
              (-((17 : ℝ) / 18) * (1 + Real.sqrt ε) * (1 / 6 + ε) ^ 2) := by
          nlinarith [sq_nonneg ε, Real.sqrt_nonneg ε]
        exact hpos_diff.trans (by rw [← neg_sub]; exact neg_le_abs _)
      have hrhs : (17 : ℝ) / 648 * Real.sqrt ε ≤
          ‖rawHolderCollision (singleCellState (1 / 6 + ε)) -
            rawHolderCollision (singleCellState (1 / 6))‖ :=
        hcoord.trans (stateSpace_abs_entry_le_norm _ 0 0)
      have hstrict : (1 / 2) * C₁ * δ * Real.sqrt ε < (17 : ℝ) / 648 * Real.sqrt ε := by
        have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
        have hcoeff : (1 / 2) * C₁ * δ < (17 : ℝ) / 648 := by
          have hfrac : C₁ / (C₁ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hid : (1 / 2) * C₁ * δ = (17 / 1296) * (C₁ / (C₁ + 1)) := by
            dsimp only [δ]
            field_simp [show (648 : ℝ) * (C₁ + 1) ≠ 0 by positivity, show C₁ + 1 ≠ 0 by positivity]
            ring
          rw [hid]
          nlinarith
        exact mul_lt_mul_of_pos_right hcoeff hsqrt_pos
      linarith

/-- Piecewise encounter rate equal to `1` on `(-∞, 1/3]` and `0` on `(1/3, ∞)`, satisfying
Assumption `(H2)` (`0 < η(ρ) ≤ 1`) on the restricted interval `[0, 1/L]` for `L = 3`, while
vanishing on `(1/3, 1]`. -/
noncomputable def piecewiseOneThirdEncounter (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 3 then 1 else 0

/-- Raw spatially homogeneous collision operator on `StateSpace 3 6` with encounter rate
`piecewiseOneThirdEncounter` and uniform transition table `𝒜 = 1 / 18`. -/
noncomputable def rawPiecewiseOneThirdCollision (f : StateSpace 3 6) : StateSpace 3 6 :=
  WithLp.toLp 1 fun p : Fin 3 × Fin 6 ↦
    (∑ r : Fin 3, piecewiseOneThirdEncounter (laneDensity f r) *
      ∑ h : Fin 6, ∑ q : Fin 6, ((1 : ℝ) / 18) * f (r, h) * f (r, q)) -
      f p * (piecewiseOneThirdEncounter (laneDensity f p.1) * laneDensity f p.1)

/-- Counterexample 4b: Restricting Assumption `(H2)` (`0 < η^ℓ[ρ_ℓ] ≤ C_η^ℓ`) to `0 ≤ ρ_ℓ ≤ 1/L`
(`sn-article.tex`, lines 610–612) while allowing total initial mass `ρ_0 ∈ [0, 1]` in Theorem 1
(`sn-article.tex`, line 615) is insufficient: for `L = 3`, `piecewiseOneThirdEncounter` satisfies
`(H2)` on `[0, 1/3]`, yet at the admissible single-lane state `f₀ = singleCellState 0.6`
(`globalDensity f₀ = 0.6 ∈ [0, 1]`, `laneDensity f₀ 0 = 0.6 > 1/3`),
`piecewiseOneThirdEncounter (laneDensity f₀ 0) = 0` and both the gain and loss rates of
`rawPiecewiseOneThirdCollision` collapse to `0`, whereas every kernel/encounter rate satisfying
`(H2)` on `[0, 1]` has strictly positive loss rate and gain at `f₀`. -/
theorem restricted_domain_H2_violates_positivity :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 3 →
      0 < piecewiseOneThirdEncounter ρ ∧ piecewiseOneThirdEncounter ρ ≤ 1) ∧
    ∃ f₀ : StateSpace 3 6,
      IsNonneg f₀ ∧
      globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      globalDensity f₀ = 0.6 ∧
      1 / 3 < laneDensity f₀ 0 ∧
      piecewiseOneThirdEncounter (laneDensity f₀ 0) = 0 ∧
      (∀ ℓ : Fin 3, piecewiseOneThirdEncounter (laneDensity f₀ ℓ) * laneDensity f₀ ℓ = 0) ∧
      (∀ _ : Fin 3, ∀ _ : Fin 6,
        (∑ r : Fin 3, piecewiseOneThirdEncounter (laneDensity f₀ r) *
          ∑ h : Fin 6, ∑ q : Fin 6, ((1 : ℝ) / 18) * f₀ (r, h) * f₀ (r, q)) = 0) ∧
      rawPiecewiseOneThirdCollision f₀ = 0 ∧
      (∀ K : HomogeneousKernel 3 6,
        0 < homogLossRate K f₀ 0 ∧
        0 < ∑ ℓ : Fin 3, ∑ i : Fin 6, homogGain K f₀ (ℓ, i)) ∧
      (∀ η : Fin 3 → ℝ → ℝ,
        (∀ r : Fin 3, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 < η r ρ) →
        ∀ _ : Fin 3, ∀ _ : Fin 6,
          0 < ∑ r : Fin 3, η r (laneDensity f₀ r) *
            ∑ h : Fin 6, ∑ q : Fin 6, ((1 : ℝ) / 18) * f₀ (r, h) * f₀ (r, q)) := by
  refine ⟨?_, singleCellState (0.6 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ _ hρ
    unfold piecewiseOneThirdEncounter
    split_ifs
    · exact ⟨zero_lt_one, le_rfl⟩
    · contradiction
  · intro ℓ i
    change 0 ≤ if (ℓ, i) = (0, 0) then (0.6 : ℝ) else 0
    split_ifs <;> norm_num
  · rw [globalDensity_def, Fin.sum_univ_three, singleCellState_laneDensity,
      singleCellState_laneDensity, singleCellState_laneDensity]
    simp only [↓reduceIte, one_ne_zero, Fin.reduceEq]
    constructor <;> norm_num
  · rw [globalDensity_def, Fin.sum_univ_three, singleCellState_laneDensity,
      singleCellState_laneDensity, singleCellState_laneDensity]
    simp only [↓reduceIte, one_ne_zero, Fin.reduceEq]
    norm_num
  · rw [singleCellState_laneDensity]
    simp only [↓reduceIte]
    norm_num
  · rw [singleCellState_laneDensity]
    simp only [↓reduceIte]
    unfold piecewiseOneThirdEncounter
    split_ifs <;> linarith
  · intro ℓ
    fin_cases ℓ <;> simp [singleCellState_laneDensity, piecewiseOneThirdEncounter]; norm_num
  · intro ℓ i
    simp only [Fin.sum_univ_three, singleCellState_laneDensity, ↓reduceIte, one_ne_zero,
      Fin.reduceEq]
    simp [piecewiseOneThirdEncounter, singleCellState]
    norm_num
  · ext ⟨ℓ, i⟩
    change (∑ r : Fin 3, piecewiseOneThirdEncounter (laneDensity (singleCellState 0.6) r) *
      ∑ h : Fin 6, ∑ q : Fin 6,
        ((1 : ℝ) / 18) * singleCellState 0.6 (r, h) * singleCellState 0.6 (r, q)) -
      singleCellState 0.6 (ℓ, i) *
        (piecewiseOneThirdEncounter (laneDensity (singleCellState 0.6) ℓ) *
          laneDensity (singleCellState 0.6) ℓ) = 0
    have hgain0 : (∑ r : Fin 3,
        piecewiseOneThirdEncounter (laneDensity (singleCellState 0.6) r) *
        ∑ h : Fin 6, ∑ q : Fin 6,
          ((1 : ℝ) / 18) * singleCellState 0.6 (r, h) * singleCellState 0.6 (r, q)) = 0 := by
      simp only [Fin.sum_univ_three, singleCellState_laneDensity, ↓reduceIte, one_ne_zero,
        Fin.reduceEq]
      simp [piecewiseOneThirdEncounter, singleCellState]
      norm_num
    have hloss0 : piecewiseOneThirdEncounter (laneDensity (singleCellState 0.6) ℓ) *
        laneDensity (singleCellState 0.6) ℓ = 0 := by
      fin_cases ℓ <;> simp [singleCellState_laneDensity, piecewiseOneThirdEncounter]; norm_num
    rw [hgain0, hloss0, mul_zero, sub_self]
  · intro K
    have hf₀_nonneg : IsNonneg (singleCellState (0.6 : ℝ)) := by
      intro ℓ i
      change 0 ≤ if (ℓ, i) = (0, 0) then (0.6 : ℝ) else 0
      split_ifs <;> norm_num
    have hnorm : ‖singleCellState (0.6 : ℝ)‖ ≤ 1 := by
      rw [singleCellState_norm (by norm_num)]
      norm_num
    have hclamp0 : clampedDensityProfile (singleCellState (0.6 : ℝ)) 0 = 0.6 := by
      rw [clampedDensityProfile_eq_laneDensity hf₀_nonneg hnorm 0, singleCellState_laneDensity]
      simp
    have hη_pos : 0 < K.encounter 0 0.6 := K.encounter_pos 0 0.6 (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [homogLossRate_def, hclamp0, singleCellState_laneDensity]
      simp only [↓reduceIte]
      exact mul_pos hη_pos (by norm_num)
    · have hterm : ∀ (ℓ : Fin 3) (i : Fin 6),
          homogGain K (singleCellState (0.6 : ℝ)) (ℓ, i) =
            K.encounter 0 0.6 * (0.36 * K.table 0 0 0 ℓ i
              (clampedDensityProfile (singleCellState (0.6 : ℝ)))) := by
        intro ℓ i
        rw [homogGain_apply]
        simp only [Fin.sum_univ_three, Fin.sum_univ_six, hclamp0]
        simp only [singleCellState, WithLp.ofLp_toLp, Prod.mk.injEq, Fin.reduceEq, one_ne_zero,
          and_false, and_true, ↓reduceIte, zero_mul, mul_zero, add_zero]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum1 := K.table_sum_one 0 0 0 (clampedDensityProfile (singleCellState (0.6 : ℝ)))
        (clampedDensityProfile_mem_Icc _)
      rw [hsum1]
      positivity
  · intro η hη ℓ i
    have hη_pos : 0 < η 0 0.6 := hη 0 0.6 (by norm_num) (by norm_num)
    simp only [Fin.sum_univ_three, Fin.sum_univ_six, singleCellState_laneDensity]
    simp only [singleCellState, WithLp.ofLp_toLp, Prod.mk.injEq, Fin.reduceEq, one_ne_zero,
      and_false, and_true, ↓reduceIte, zero_mul, mul_zero, add_zero]
    positivity

/-- Companion witness for Counterexample 4b (`sn-article.tex`, `(H1)`–`(H2)` and Theorem 1,
lines 610–615): `piecewiseOneThirdEncounter` satisfies `(H2)` on `[0, 1/3]` (`[0, 1/L]` for `L = 3`)
and stays strictly positive at `section4_exampleInit` (which has total density `0.6 ∈ [0, 1]` and
lane-`0` density `0.3 ∈ [0, 1/3]`), whereas concentrating the same admissible total mass `0.6` in
lane `0` (`singleCellState 0.6`) violates `(H2)`'s strict positivity `0 < η^ℓ[ρ_ℓ]`. -/
theorem section4_exampleInit_and_singleCell_H2_domain :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 3 →
      0 < piecewiseOneThirdEncounter ρ ∧ piecewiseOneThirdEncounter ρ ≤ 1) ∧
    IsNonneg section4_exampleInit ∧
    globalDensity section4_exampleInit ∈ Set.Icc (0 : ℝ) 1 ∧
    laneDensity section4_exampleInit 0 = 0.3 ∧
    0 < piecewiseOneThirdEncounter (laneDensity section4_exampleInit 0) ∧
    ∃ f₀ : StateSpace 3 6,
      IsNonneg f₀ ∧
      globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      laneDensity f₀ 0 = 0.6 ∧
      piecewiseOneThirdEncounter (laneDensity f₀ 0) = 0 := by
  have hH2_third := restricted_domain_H2_violates_positivity.1
  have hρ₀_ex : globalDensity section4_exampleInit ∈ Set.Icc (0 : ℝ) 1 := by
    rw [section4_exampleInit_globalDensity]
    constructor <;> norm_num
  have hlane0_ex : laneDensity section4_exampleInit 0 = 0.3 := by
    simp only [laneDensity_def, section4_exampleInit_apply, Fin.sum_univ_six, ↓reduceIte]
    norm_num
  refine ⟨hH2_third, section4_exampleInit_nonneg, hρ₀_ex, hlane0_ex, ?_,
    singleCellState (0.6 : ℝ), ?_, ?_, ?_, ?_⟩
  · rw [hlane0_ex]
    exact (hH2_third 0.3 (by norm_num) (by norm_num)).1
  · intro ℓ i
    change 0 ≤ if (ℓ, i) = (0, 0) then (0.6 : ℝ) else 0
    split_ifs <;> norm_num
  · rw [globalDensity_def, Fin.sum_univ_three, singleCellState_laneDensity,
      singleCellState_laneDensity, singleCellState_laneDensity]
    simp only [↓reduceIte, one_ne_zero, Fin.reduceEq]
    constructor <;> norm_num
  · rw [singleCellState_laneDensity]
    simp only [↓reduceIte]
  · rw [singleCellState_laneDensity]
    simp only [↓reduceIte]
    unfold piecewiseOneThirdEncounter
    split_ifs <;> linarith

end Papers.arxiv_2206_12289
