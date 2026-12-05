module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Outer Hyperbolic PDE Verification and Small-`u₀` Separable Formula

Formalization in Lean with standard Lean axioms of the multivariable outer PDE verification and
special separable small-`u₀` asymptotic formula in Section 2.2.1 of Ayensa-Jiménez, Doweidar,
Doblaré, and Gaffney (`arXiv:2210.14217`):
1. Parametric continuity and differentiability of characteristic integrals, showing that the
   explicit characteristic density `charDensitySol` solves `IsOuterHyperbolicSol α β`.
2. Logarithmic change-of-variables identities and `O(u₀²)` asymptotic formula (`u0approx`) for
   time-independent separable advection `α(t, x) = f(x)` with `β ≡ 1` and `u₀ ≪ 1`.

## Main declarations

* `isOuterHyperbolicSol_charDensitySol`: full chain-rule and parametric integral verification that
  `u(t, x) = charDensitySol (u₀ (G t x)) ...` solves `IsOuterHyperbolicSol α β I_t Ω_x`.
* `integral_deriv_comp_char_eq_log_div`, `integral_deriv_comp_char_eq_integral_div`,
  `exp_integral_one_sub_deriv_eq`, `charDensitySol_separable_small_u0_bound`,
  `charDensitySol_separable_small_u0_isBigO`, `charDensitySol_separable_small_u0_profile_isBigO`.

## Source correspondence

* `template_v1.2.tex`: Section 2.2.1 (`eq:u_sol_prev`, `eq:u_sol`,
  `u0approx`).

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

/-! ### 1. Outer hyperbolic PDE verification (Section 2.2.1, `eq:u_sol`) -/

section OuterPDEVerification

private lemma exists_tube_Icc_closedBall {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t₀ s₀ : ℝ}
    (hseg : ∀ η ∈ uIcc 0 t₀, (η, s₀) ∈ U) :
    ∃ r > 0, Icc (min 0 t₀ - r) (max 0 t₀ + r) ×ˢ Metric.closedBall s₀ r ⊆ U := by
  have hcomp : IsCompact (uIcc (0 : ℝ) t₀ ×ˢ {s₀}) := isCompact_uIcc.prod isCompact_singleton
  obtain ⟨R, hR_pos, hR_sub⟩ := hcomp.exists_thickening_subset_open hU
    fun ⟨η, s⟩ ⟨hη, hs⟩ ↦ by rcases hs with rfl; exact hseg η hη
  refine ⟨R / 2, half_pos hR_pos, fun ⟨η, s⟩ ⟨hη, hs⟩ ↦ hR_sub (Metric.mem_thickening_iff.mpr ?_)⟩
  have hs_dist : dist s s₀ < R := lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hR_pos)
  let η' := (projIcc (min 0 t₀) (max 0 t₀) min_le_max η : ℝ)
  refine ⟨(η', s₀), ⟨Subtype.mem _, mem_singleton s₀⟩, max_lt ?_ hs_dist⟩
  rw [Real.dist_eq]
  rcases lt_or_ge η (min 0 t₀) with h1 | h1
  · simp only [η', projIcc_of_le_left min_le_max h1.le, abs_of_neg (sub_neg.mpr h1)]
    linarith [hη.1, half_lt_self hR_pos]
  · rcases le_or_gt η (max 0 t₀) with h2 | h2
    · simp only [η', projIcc_of_mem min_le_max ⟨h1, h2⟩, sub_self, abs_zero]; exact hR_pos
    · simp only [η', projIcc_of_right_le min_le_max h2.le, abs_of_pos (sub_pos.mpr h2)]
      linarith [hη.2, half_lt_self hR_pos]

private lemma continuousOn_param_intervalIntegral {φ : ℝ → ℝ → ℝ} {I S : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : 0 ∈ I) (hS : IsOpen S)
    (hφ : ContinuousOn (Function.uncurry φ) (I ×ˢ S)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..q.1, φ η q.2) (I ×ˢ S) := by
  intro ⟨t₀, s₀⟩ ⟨ht₀, hs₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hK_sub⟩ := exists_tube_Icc_closedBall (hI.prod hS)
    fun η hη ↦ ⟨hIc.uIcc_subset h0 ht₀ hη, hs₀⟩
  let K_t : Set ℝ := Icc (min 0 t₀ - r) (max 0 t₀ + r)
  let K_s : Set ℝ := Metric.closedBall s₀ r
  have hK_comp : IsCompact (K_t ×ˢ K_s) := isCompact_Icc.prod (isCompact_closedBall s₀ r)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hφ.mono hK_sub)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM (0, s₀)
    ⟨⟨by linarith [min_le_left (0 : ℝ) t₀], by linarith [le_max_left (0 : ℝ) t₀]⟩,
      Metric.mem_closedBall_self hr_pos.le⟩)
  let T_len := max 0 t₀ - min 0 t₀ + 1
  have hT_pos : 0 < T_len := by linarith [min_le_max (a := (0 : ℝ)) (b := t₀)]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hφ.mono hK_sub))
    (ε / (2 * T_len)) (div_pos hε (by positivity))
  let δ := min (min δ₁ r) (min (ε / (2 * (M + 1))) 1)
  refine ⟨δ, lt_min (lt_min hδ₁_pos hr_pos) (lt_min (div_pos hε (by positivity)) one_pos),
    fun ⟨t, s⟩ _ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have hδ_r : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_ε : δ ≤ ε / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hs_K : s ∈ K_s := Metric.mem_closedBall.mpr (by rw [Real.dist_eq]; linarith [hdist.2])
  have ht_K : t ∈ K_t := ⟨by linarith [min_le_right (0 : ℝ) t₀, (abs_lt.mp hdist.1).1],
    by linarith [le_max_right (0 : ℝ) t₀, (abs_lt.mp hdist.1).2]⟩
  have hsub_0t : uIcc 0 t₀ ⊆ K_t := (convex_Icc _ _).ordConnected.uIcc_subset
    ⟨by linarith [min_le_left (0 : ℝ) t₀], by linarith [le_max_left (0 : ℝ) t₀]⟩
    ⟨by linarith [min_le_right (0 : ℝ) t₀], by linarith [le_max_right (0 : ℝ) t₀]⟩
  have hsub_tt₀ : uIcc t₀ t ⊆ K_t := (convex_Icc _ _).ordConnected.uIcc_subset
    ⟨by linarith [min_le_right (0 : ℝ) t₀], by linarith [le_max_right (0 : ℝ) t₀]⟩ ht_K
  have hint : ∀ {a b : ℝ} {s' : ℝ}, uIcc a b ⊆ K_t → s' ∈ K_s →
      IntervalIntegrable (fun η ↦ φ η s') volume a b := fun hsub hs' ↦
    ((hφ.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ ⟨hsub hη, hs'⟩).intervalIntegrable
  have hint1 := hint hsub_0t hs_K
  have hint2 := hint hsub_tt₀ hs_K
  have hint0 := hint hsub_0t (Metric.mem_closedBall_self hr_pos.le)
  have hI1 : ‖∫ η in (0 : ℝ)..t₀, (φ η s - φ η s₀)‖ ≤ ε / 2 := by
    have hbound : ∀ η ∈ uIoc (0 : ℝ) t₀, ‖φ η s - φ η s₀‖ ≤ ε / (2 * T_len) := fun η hη ↦
      (hδ₁ (η, s) ⟨hsub_0t (uIoc_subset_uIcc hη), hs_K⟩ (η, s₀)
        ⟨hsub_0t (uIoc_subset_uIcc hη), Metric.mem_closedBall_self hr_pos.le⟩ (by
          rw [dist_prod_same_left, Real.dist_eq]; exact lt_of_lt_of_le hdist.2 hδ_δ₁)).le
    have hlen : |t₀ - 0| ≤ T_len := by
      rw [sub_zero]; rcases abs_cases t₀ with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [le_max_left (0 : ℝ) t₀, le_max_right (0 : ℝ) t₀,
          min_le_left (0 : ℝ) t₀, min_le_right (0 : ℝ) t₀]
    calc ‖∫ η in (0 : ℝ)..t₀, (φ η s - φ η s₀)‖ ≤ ε / (2 * T_len) * |t₀ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ ε / (2 * T_len) * T_len := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = ε / 2 := by field_simp [hT_pos.ne']
  have hI2 : ‖∫ η in t₀..t, φ η s‖ < ε / 2 := by
    calc ‖∫ η in t₀..t, φ η s‖ ≤ M * |t - t₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun η hη ↦ hM (η, s) ⟨hsub_tt₀ (uIoc_subset_uIcc hη), hs_K⟩
      _ ≤ (M + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist.1 hδ_ε) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : M + 1 ≠ 0)]
  rw [Real.dist_eq, show (∫ η in (0 : ℝ)..t, φ η s) - ∫ η in (0 : ℝ)..t₀, φ η s₀ =
      ((∫ η in (0 : ℝ)..t₀, φ η s) - ∫ η in (0 : ℝ)..t₀, φ η s₀) + ∫ η in t₀..t, φ η s by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring,
    ← intervalIntegral.integral_sub hint1 hint0, ← Real.norm_eq_abs]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

private lemma hasFDerivAt_param_intervalIntegral {φ : ℝ → ℝ → ℝ} {t₀ s₀ B : ℝ}
    {I S : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : 0 ∈ I) (ht₀ : t₀ ∈ I)
    (hS : IsOpen S) (hs₀ : s₀ ∈ S) (hφ : ContinuousOn (Function.uncurry φ) (I ×ˢ S))
    (h_s : HasDerivAt (fun s ↦ ∫ η in (0 : ℝ)..t₀, φ η s) B s₀) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..q.1, φ η q.2)
      ((φ t₀ s₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t₀, s₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (hφ.continuousAt ((hI.prod hS).mem_nhds (⟨ht₀, hs₀⟩ : (t₀, s₀) ∈ I ×ˢ S)))
    (c / 2) (half_pos hc)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp h_s).bound (half_pos hc))
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp hS s₀ hs₀
  let δ := min (min δ₁ (δ₂ / 2)) (min r₁ r₂)
  refine ⟨δ, lt_min (lt_min hδ₁_pos (half_pos hδ₂_pos)) (lt_min hr₁ hr₂), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hnorm_fst : ‖h.1‖ < δ := lt_of_le_of_lt (norm_fst_le h) hh
  have hnorm_snd : ‖h.2‖ < δ := lt_of_le_of_lt (norm_snd_le h) hh
  have ht_mem : t₀ + h.1 ∈ I := hsub₁ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hnorm_fst ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_mem : s₀ + h.2 ∈ S := hsub₂ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hnorm_snd ((min_le_right _ _).trans (min_le_right _ _)))
  have hint1 : IntervalIntegrable (fun η ↦ φ η (s₀ + h.2)) volume 0 t₀ :=
    ((hφ.mono (Set.prod_mono (hIc.uIcc_subset h0 ht₀) (singleton_subset_iff.mpr hs_mem))).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ Set.mk_mem_prod hη (Set.mem_singleton _)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun η ↦ φ η (s₀ + h.2)) volume t₀ (t₀ + h.1) :=
    ((hφ.mono (Set.prod_mono (hIc.uIcc_subset ht₀ ht_mem) (singleton_subset_iff.mpr hs_mem))).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ Set.mk_mem_prod hη (Set.mem_singleton _)).intervalIntegrable
  have h_err1 : ‖(∫ η in (0 : ℝ)..t₀, φ η (s₀ + h.2)) -
      (∫ η in (0 : ℝ)..t₀, φ η s₀) - B * h.2‖ ≤ c / 2 * ‖h‖ := by
    have h1 := hδ₁ (y := h.2) (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le hnorm_snd ((min_le_left _ _).trans (min_le_left _ _)))
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm h.2 B] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_snd_le h) (half_pos hc).le)
  have h_err2 : ‖(∫ η in t₀..(t₀ + h.1), φ η (s₀ + h.2)) - φ t₀ s₀ * h.1‖ ≤ c / 2 * ‖h‖ := by
    rw [show (∫ η in t₀..(t₀ + h.1), φ η (s₀ + h.2)) - φ t₀ s₀ * h.1 =
        ∫ η in t₀..(t₀ + h.1), (φ η (s₀ + h.2) - φ t₀ s₀) by
      rw [intervalIntegral.integral_sub hint2 (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm]]
    have hbound : ∀ η ∈ uIoc t₀ (t₀ + h.1), ‖φ η (s₀ + h.2) - φ t₀ s₀‖ ≤ c / 2 := fun η hη ↦ by
      have hη' := uIoc_subset_uIcc hη
      have hle : |η - t₀| ≤ |h.1| := by
        rcases le_total 0 h.1 with hh1 | hh1
        · rw [uIcc_of_le (by linarith)] at hη'
          rw [abs_of_nonneg (sub_nonneg.mpr hη'.1), abs_of_nonneg hh1]; linarith [hη'.2]
        · rw [uIcc_of_ge (by linarith)] at hη'
          rw [abs_of_nonpos (sub_nonpos.mpr hη'.2), abs_of_nonpos hh1]; linarith [hη'.1]
      have hδ₂_half : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hdist_pt : dist (η, s₀ + h.2) (t₀, s₀) < δ₂ := max_lt
        (by
          rw [Real.dist_eq]
          exact lt_of_le_of_lt hle (lt_of_lt_of_le hnorm_fst
            (hδ₂_half.trans (half_le_self hδ₂_pos.le))))
        (by
          dsimp only
          rw [dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hnorm_snd (hδ₂_half.trans (half_le_self hδ₂_pos.le)))
      simpa [Real.dist_eq, Function.uncurry_apply_pair] using (hδ₂ hdist_pt).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [add_sub_cancel_left] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (norm_fst_le h) (half_pos hc).le)
  simp only [Prod.fst_add, Prod.snd_add, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [show (∫ η in (0 : ℝ)..(t₀ + h.1), φ η (s₀ + h.2)) - (∫ η in (0 : ℝ)..t₀, φ η s₀) -
      (φ t₀ s₀ * h.1 + B * h.2) =
      ((∫ η in (0 : ℝ)..t₀, φ η (s₀ + h.2)) - (∫ η in (0 : ℝ)..t₀, φ η s₀) - B * h.2) +
        ((∫ η in t₀..(t₀ + h.1), φ η (s₀ + h.2)) - φ t₀ s₀ * h.1) by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring]
  exact ((norm_add_le _ _).trans (add_le_add h_err1 h_err2)).trans (by rw [← add_mul, add_halves])

private lemma hasDerivAt_integral_of_continuousOn_deriv_s {φ φ_s : ℝ → ℝ → ℝ}
    {I S : Set ℝ} (_hI : IsOpen I) (hIc : I.OrdConnected) (h0 : 0 ∈ I) (hS : IsOpen S)
    (hφ : ContinuousOn (Function.uncurry φ) (I ×ˢ S))
    (hφ_s : ContinuousOn (Function.uncurry φ_s) (I ×ˢ S))
    (hder : ∀ η ∈ I, ∀ s ∈ S, HasDerivAt (fun s' ↦ φ η s') (φ_s η s) s)
    {t₀ s₀ : ℝ} (ht₀ : t₀ ∈ I) (hs₀ : s₀ ∈ S) :
    HasDerivAt (fun s ↦ ∫ η in (0 : ℝ)..t₀, φ η s) (∫ η in (0 : ℝ)..t₀, φ_s η s₀) s₀ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hS s₀ hs₀
  let s_nbhd : Set ℝ := Metric.closedBall s₀ (r / 2)
  have hcomp : IsCompact (uIcc (0 : ℝ) t₀ ×ˢ s_nbhd) :=
    isCompact_uIcc.prod (isCompact_closedBall s₀ (r / 2))
  have hsub_prod : uIcc (0 : ℝ) t₀ ×ˢ s_nbhd ⊆ I ×ˢ S := fun ⟨η, s⟩ ⟨hη, hs⟩ ↦
    ⟨hIc.uIcc_subset h0 ht₀ hη,
      hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hr_pos))⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hφ_s.mono hsub_prod)
  have hmem : s_nbhd ∈ 𝓝 s₀ := Metric.closedBall_mem_nhds s₀ (half_pos hr_pos)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s η ↦ φ η s) (F' := fun s η ↦ φ_s η s) (bound := fun _ ↦ M)
    hmem ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := M) (μ := volume)) ?_).2
  · filter_upwards [hmem] with s hs
    exact ((hφ.mono hsub_prod).comp (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ ⟨uIoc_subset_uIcc hη, hs⟩).aestronglyMeasurable measurableSet_uIoc
  · exact ((hφ.mono hsub_prod).comp (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ ⟨hη, Metric.mem_closedBall_self (half_pos hr_pos).le⟩).intervalIntegrable
  · exact ((hφ_s.mono hsub_prod).comp (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ ⟨uIoc_subset_uIcc hη,
        Metric.mem_closedBall_self (half_pos hr_pos).le⟩).aestronglyMeasurable measurableSet_uIoc
  · exact ae_of_all _ fun η hη s hs ↦ hM (η, s) ⟨uIoc_subset_uIcc hη, hs⟩
  · exact ae_of_all _ fun η hη s hs ↦ hder η (hIc.uIcc_subset h0 ht₀ (uIoc_subset_uIcc hη)) s
      (hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hr_pos)))

private lemma differentiableAt_charDensitySol_param {u₀ : ℝ → ℝ} {p q : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) U)
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) U)
    {t₀ s₀ : ℝ} (hseg : ∀ η ∈ uIcc 0 t₀, (η, s₀) ∈ U)
    (hu₀ : DifferentiableAt ℝ u₀ s₀)
    (hden : 1 + u₀ s₀ * ∫ η in (0 : ℝ)..t₀, q η s₀ * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ s₀) ≠ 0) :
    DifferentiableAt ℝ (fun a : ℝ × ℝ ↦
      charDensitySol (u₀ a.2) (fun η ↦ p η a.2) (fun η ↦ q η a.2) a.1) (t₀, s₀) := by
  obtain ⟨r, hr_pos, hK_sub⟩ := exists_tube_Icc_closedBall hU hseg
  let I : Set ℝ := Ioo (min 0 t₀ - r) (max 0 t₀ + r)
  let S : Set ℝ := Metric.ball s₀ r
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_ord : I.OrdConnected := (convex_Ioo _ _).ordConnected
  have h0I : 0 ∈ I := ⟨by linarith [min_le_left (0 : ℝ) t₀], by linarith [le_max_left (0 : ℝ) t₀]⟩
  have ht₀I : t₀ ∈ I :=
    ⟨by linarith [min_le_right (0 : ℝ) t₀], by linarith [le_max_right (0 : ℝ) t₀]⟩
  have hS_open : IsOpen S := Metric.isOpen_ball
  have hs₀S : s₀ ∈ S := Metric.mem_ball_self hr_pos
  have hIS_open : IsOpen (I ×ˢ S) := hI_open.prod hS_open
  have hIS_sub : I ×ˢ S ⊆ U := fun ⟨η, s⟩ ⟨hη, hs⟩ ↦
    hK_sub ⟨⟨hη.1.le, hη.2.le⟩, Metric.ball_subset_closedBall hs⟩
  have hp_cd : ContDiffOn ℝ 1 (Function.uncurry p) (I ×ˢ S) := hp.mono hIS_sub
  have hq_cd : ContDiffOn ℝ 1 (Function.uncurry q) (I ×ˢ S) := hq.mono hIS_sub
  let P : ℝ → ℝ → ℝ := fun η s ↦ ∫ ξ in (0 : ℝ)..η, p ξ s
  have hP_cont : ContinuousOn (Function.uncurry P) (I ×ˢ S) :=
    continuousOn_param_intervalIntegral hI_open hI_ord h0I hS_open hp_cd.continuousOn
  let p_s : ℝ → ℝ → ℝ := fun η s ↦ deriv (fun s' ↦ p η s') s
  let q_s : ℝ → ℝ → ℝ := fun η s ↦ deriv (fun s' ↦ q η s') s
  have h_deriv_s : ∀ {φ : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (Function.uncurry φ) (I ×ˢ S) →
      (∀ η ∈ I, ∀ s ∈ S, HasDerivAt (fun s' ↦ φ η s') (deriv (fun s' ↦ φ η s') s) s) ∧
        ContinuousOn (Function.uncurry fun η s ↦ deriv (fun s' ↦ φ η s') s) (I ×ˢ S) := by
    intro φ hφ_cd
    refine ⟨fun η hη s hs ↦ ?_, ?_⟩
    · have hd := (hφ_cd.differentiableOn one_ne_zero (η, s) ⟨hη, hs⟩).differentiableAt
        (hIS_open.mem_nhds ⟨hη, hs⟩)
      exact (hd.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s η).prodMk (hasDerivAt_id' s))).differentiableAt.hasDerivAt
    · have hfd := (hφ_cd.continuousOn_fderivWithin hIS_open.uniqueDiffOn le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      refine hfd.congr fun ⟨η, s⟩ hmem ↦ ?_
      simp only [Function.uncurry_apply_pair, fderivWithin_of_isOpen hIS_open hmem]
      have hd := (hφ_cd.differentiableOn one_ne_zero (η, s) hmem).differentiableAt
        (hIS_open.mem_nhds hmem)
      simpa [Function.comp_def] using (hd.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s η).prodMk (hasDerivAt_id' s))).deriv
  obtain ⟨hp_der, hp_s_cont⟩ := h_deriv_s hp_cd
  obtain ⟨hq_der, hq_s_cont⟩ := h_deriv_s hq_cd
  let P_s : ℝ → ℝ → ℝ := fun η s ↦ ∫ ξ in (0 : ℝ)..η, p_s ξ s
  have hP_s_cont : ContinuousOn (Function.uncurry P_s) (I ×ˢ S) :=
    continuousOn_param_intervalIntegral hI_open hI_ord h0I hS_open hp_s_cont
  have hP_fderiv : DifferentiableAt ℝ (Function.uncurry P) (t₀, s₀) :=
    (hasFDerivAt_param_intervalIntegral hI_open hI_ord h0I ht₀I hS_open hs₀S hp_cd.continuousOn
      (hasDerivAt_integral_of_continuousOn_deriv_s hI_open hI_ord h0I hS_open hp_cd.continuousOn
        hp_s_cont hp_der ht₀I hs₀S)).differentiableAt
  let g : ℝ → ℝ → ℝ := fun η s ↦ q η s * Real.exp (P η s)
  let g_s : ℝ → ℝ → ℝ := fun η s ↦ q_s η s * Real.exp (P η s) + q η s * (Real.exp (P η s) * P_s η s)
  have hg_cont : ContinuousOn (Function.uncurry g) (I ×ˢ S) :=
    hq_cd.continuousOn.mul (Real.continuous_exp.comp_continuousOn hP_cont)
  have hg_s_cont : ContinuousOn (Function.uncurry g_s) (I ×ˢ S) :=
    (hq_s_cont.mul (Real.continuous_exp.comp_continuousOn hP_cont)).add
      (hq_cd.continuousOn.mul ((Real.continuous_exp.comp_continuousOn hP_cont).mul hP_s_cont))
  have hg_der : ∀ η ∈ I, ∀ s ∈ S, HasDerivAt (fun s' ↦ g η s') (g_s η s) s := fun η hη s hs ↦
    (hq_der η hη s hs).fun_mul (hasDerivAt_integral_of_continuousOn_deriv_s hI_open hI_ord h0I
      hS_open hp_cd.continuousOn hp_s_cont hp_der hη hs).exp
  have hQ_fderiv : DifferentiableAt ℝ (fun a : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..a.1, g η a.2) (t₀, s₀) :=
    (hasFDerivAt_param_intervalIntegral hI_open hI_ord h0I ht₀I hS_open hs₀S hg_cont
      (hasDerivAt_integral_of_continuousOn_deriv_s hI_open hI_ord h0I hS_open hg_cont hg_s_cont
        hg_der ht₀I hs₀S)).differentiableAt
  have hu₀_prod : DifferentiableAt ℝ (fun a : ℝ × ℝ ↦ u₀ a.2) (t₀, s₀) :=
    hu₀.comp (t₀, s₀) differentiableAt_snd
  have hnum : DifferentiableAt ℝ (fun a : ℝ × ℝ ↦ u₀ a.2 * Real.exp (P a.1 a.2)) (t₀, s₀) :=
    hu₀_prod.fun_mul (Real.differentiableAt_exp.comp (t₀, s₀) hP_fderiv)
  have hden_d : DifferentiableAt ℝ
      (fun a : ℝ × ℝ ↦ 1 + u₀ a.2 * ∫ η in (0 : ℝ)..a.1, g η a.2) (t₀, s₀) :=
    (differentiableAt_const (1 : ℝ)).fun_add (hu₀_prod.fun_mul hQ_fderiv)
  simp_rw [charDensitySol_apply, div_eq_mul_inv]
  exact hnum.fun_mul (hden_d.fun_inv hden)

private lemma hasDerivAt_fst_pair {F : ℝ → ℝ → ℝ} {t₀ s₀ : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (t₀, s₀)) :
    HasDerivAt (fun τ ↦ F τ s₀) (fderiv ℝ (Function.uncurry F) (t₀, s₀) (1, 0)) t₀ := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    hF.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ s₀))

private lemma hasDerivAt_snd_pair {F : ℝ → ℝ → ℝ} {t₀ s₀ : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (t₀, s₀)) :
    HasDerivAt (F t₀) (fderiv ℝ (Function.uncurry F) (t₀, s₀) (0, 1)) s₀ := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    hF.hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_const s₀ t₀).prodMk (hasDerivAt_id' s₀))

/-- **Outer hyperbolic PDE verification (`eq:eq_governing_simp`)**: the characteristic
density profile `u_outer(t, x)` solves `IsOuterHyperbolicSol α β I_t Ω_x`. -/
theorem isOuterHyperbolicSol_charDensitySol
    {α β F G H : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {I_t Ω_x : Set ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hp_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2) - H a.1 a.2) U)
    (hq_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2)) U)
    (hseg : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ η ∈ uIcc (0 : ℝ) t, (η, G t x) ∈ U)
    (hFG : ∀ t ∈ I_t, ∀ x ∈ Ω_x, F t (G t x) = x)
    (hGF : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ᶠ τ in 𝓝 t, G τ (F τ (G t x)) = G t x)
    (hF_ode : ∀ t ∈ I_t, ∀ x ∈ Ω_x, HasDerivAt (fun τ ↦ F τ (G t x)) (α t x) t)
    (hG_diff : ∀ t ∈ I_t, ∀ x ∈ Ω_x, DifferentiableAt ℝ (Function.uncurry G) (t, x))
    (hα_diff : ∀ t ∈ I_t, ∀ x ∈ Ω_x, DifferentiableAt ℝ (α t) x)
    (hH_eq : ∀ t ∈ I_t, ∀ x ∈ Ω_x, H t (G t x) = deriv (α t) x)
    (hu₀_diff : ∀ t ∈ I_t, ∀ x ∈ Ω_x, DifferentiableAt ℝ u₀ (G t x))
    (hden : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      1 + u₀ (G t x) * ∫ η in (0 : ℝ)..t,
        β η (F η (G t x)) * Real.exp (∫ ξ in (0 : ℝ)..η, (β ξ (F ξ (G t x)) - H ξ (G t x))) ≠ 0) :
    IsOuterHyperbolicSol α β I_t Ω_x (fun t x ↦
      charDensitySol (u₀ (G t x)) (fun η ↦ β η (F η (G t x)) - H η (G t x))
        (fun η ↦ β η (F η (G t x))) t) := by
  let p : ℝ → ℝ → ℝ := fun η s ↦ β η (F η s) - H η s
  let q : ℝ → ℝ → ℝ := fun η s ↦ β η (F η s)
  let W : ℝ → ℝ → ℝ := fun t s ↦ charDensitySol (u₀ s) (fun η ↦ p η s) (fun η ↦ q η s) t
  let u_outer : ℝ → ℝ → ℝ := fun t x ↦ W t (G t x)
  rw [isOuterHyperbolicSol_iff_expanded hα_diff]
  intro t ht x hx
  set s₀ := G t x
  have hW_diff : DifferentiableAt ℝ (Function.uncurry W) (t, s₀) :=
    differentiableAt_charDensitySol_param (u₀ := u₀) (p := p) (q := q)
      hU hp_cd hq_cd (hseg t ht x hx) (hu₀_diff t ht x hx) (hden t ht x hx)
  have hGt := hasDerivAt_fst_pair (hG_diff t ht x hx)
  have hGx := hasDerivAt_snd_pair (hG_diff t ht x hx)
  have hG_transport : deriv (fun τ ↦ G τ x) t + α t x * deriv (G t) x = 0 := by
    have hG_at : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (t, x))
        (t, F t s₀) := by rw [hFG t ht x hx]; exact (hG_diff t ht x hx).hasFDerivAt
    have hcomp : HasDerivAt (fun τ ↦ G τ (F τ s₀))
        (fderiv ℝ (Function.uncurry G) (t, x) (1, α t x)) t := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hG_at.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hF_ode t ht x hx))
    have hconst : HasDerivAt (fun τ ↦ G τ (F τ s₀)) 0 t :=
      (hasDerivAt_const t s₀).congr_of_eventuallyEq (hGF t ht x hx)
    have hlin : fderiv ℝ (Function.uncurry G) (t, x) (1, α t x) =
        deriv (fun τ ↦ G τ x) t + α t x * deriv (G t) x := by
      rw [show ((1 : ℝ), α t x) = (1, 0) + α t x • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, smul_eq_mul, hGt.deriv, hGx.deriv]
    linarith [hcomp.unique hconst, hlin]
  have hWt := hasDerivAt_fst_pair hW_diff
  have hWs := hasDerivAt_snd_pair hW_diff
  have hu_t_deriv : HasDerivAt (fun τ ↦ u_outer τ x)
      (deriv (fun τ ↦ W τ s₀) t + deriv (W t) s₀ * deriv (fun τ ↦ G τ x) t) t := by
    have hcomp : HasDerivAt (fun τ ↦ u_outer τ x)
        (fderiv ℝ (Function.uncurry W) (t, s₀) (1, deriv (fun τ ↦ G τ x) t)) t := by
      simpa only [u_outer, Function.comp_def, Function.uncurry_apply_pair] using
        hW_diff.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk hGt.differentiableAt.hasDerivAt)
    refine hcomp.congr_deriv ?_
    rw [show ((1 : ℝ), deriv (fun τ ↦ G τ x) t) =
        (1, 0) + deriv (fun τ ↦ G τ x) t • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hWt.deriv, hWs.deriv]; ring
  have hu_x_deriv : HasDerivAt (u_outer t) (deriv (W t) s₀ * deriv (G t) x) x := by
    simpa only [u_outer, Function.comp_def] using
      hWs.differentiableAt.hasDerivAt.comp x hGx.differentiableAt.hasDerivAt
  obtain ⟨r, hr_pos, hK_sub⟩ := exists_tube_Icc_closedBall hU (hseg t ht x hx)
  let I_loc : Set ℝ := Ioo (min 0 t - r) (max 0 t + r)
  have h0I : 0 ∈ I_loc :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  have htI : t ∈ I_loc :=
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  have hp_cont : ContinuousOn (fun η ↦ p η s₀) I_loc :=
    hp_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ hK_sub ⟨⟨hη.1.le, hη.2.le⟩, Metric.mem_closedBall_self hr_pos.le⟩
  have hq_cont : ContinuousOn (fun η ↦ q η s₀) I_loc :=
    hq_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun η hη ↦ hK_sub ⟨⟨hη.1.le, hη.2.le⟩, Metric.mem_closedBall_self hr_pos.le⟩
  have hWt_eq : deriv (fun τ ↦ W τ s₀) t = W t s₀ * (p t s₀ - q t s₀ * W t s₀) :=
    (hasDerivAt_charDensitySol isOpen_Ioo (convex_Ioo _ _).ordConnected h0I hp_cont hq_cont htI
      (hden t ht x hx)).deriv
  refine ⟨hu_t_deriv.differentiableAt, hu_x_deriv.differentiableAt, ?_⟩
  rw [hu_t_deriv.deriv, hu_x_deriv.deriv, hWt_eq,
    show p t s₀ = β t x - deriv (α t) x by simp only [p, s₀, hFG t ht x hx, hH_eq t ht x hx],
    show q t s₀ = β t x by simp only [q, s₀, hFG t ht x hx]]
  calc W t s₀ * ((β t x - deriv (α t) x) - β t x * W t s₀) +
        deriv (W t) s₀ * deriv (fun τ ↦ G τ x) t +
        α t x * (deriv (W t) s₀ * deriv (G t) x) + deriv (α t) x * W t s₀
      = β t x * W t s₀ * (1 - W t s₀) +
          deriv (W t) s₀ * (deriv (fun τ ↦ G τ x) t + α t x * deriv (G t) x) := by ring
    _ = β t x * W t s₀ * (1 - W t s₀) := by rw [hG_transport, mul_zero, add_zero]

end OuterPDEVerification

/-! ### 2. Special separable small-`u₀` formula (Section 2.2.1, `u0approx`) -/

section SmallInitialSeparableFormula

/-- Along a time-independent separable characteristic `F'(η) = f(F(η))` with `F(0) = s`,
`F(t) = x`, and `f` differentiable and nonvanishing, `∫₀ᵗ f'(F(η)) dη = log(f(x) / f(s))`. -/
theorem integral_deriv_comp_char_eq_log_div {f F_curve : ℝ → ℝ} {s x t : ℝ}
    (hF0 : F_curve 0 = s) (hFt : F_curve t = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt F_curve (f (F_curve η)) η)
    (hf_diff : ∀ η ∈ uIcc (0 : ℝ) t, DifferentiableAt ℝ f (F_curve η))
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, f (F_curve η) ≠ 0)
    (hf'_int : IntervalIntegrable (fun η ↦ deriv f (F_curve η)) volume 0 t) :
    ∫ η in (0 : ℝ)..t, deriv f (F_curve η) = Real.log (f x / f s) := by
  have hlog : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun σ ↦ Real.log (f (F_curve σ))) (deriv f (F_curve η)) η := fun η hη ↦ by
    have hlg := ((hf_diff η hη).hasDerivAt.comp η (hF_deriv η hη)).log (hf_nz η hη)
    refine hlg.congr_deriv ?_; simp only [Function.comp_def]; field_simp [hf_nz η hη]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hf'_int
  rw [hF0, hFt] at hftc
  rw [hftc, Real.log_div (hFt ▸ hf_nz t right_mem_uIcc) (hF0 ▸ hf_nz 0 left_mem_uIcc)]

/-- Change-of-variables equivalence `∫₀ᵗ f'(F(η)) dη = ∫_s^x (f'(X) / f(X)) dX`. -/
theorem integral_deriv_comp_char_eq_integral_div {f F_curve : ℝ → ℝ} {s x t : ℝ}
    (hF0 : F_curve 0 = s) (hFt : F_curve t = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt F_curve (f (F_curve η)) η)
    (hf_cont : ContinuousOn f (F_curve '' uIcc 0 t))
    (hf'_cont : ContinuousOn (deriv f) (F_curve '' uIcc 0 t))
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, f (F_curve η) ≠ 0) :
    ∫ η in (0 : ℝ)..t, deriv f (F_curve η) = ∫ X in s..x, deriv f X / f X := by
  have hF'_cont : ContinuousOn (fun η ↦ f (F_curve η)) (uIcc 0 t) :=
    hf_cont.comp (fun η hη ↦ (hF_deriv η hη).continuousAt.continuousWithinAt)
      (mapsTo_image F_curve (uIcc 0 t))
  have hg_cont : ContinuousOn (fun X ↦ deriv f X / f X) (F_curve '' uIcc 0 t) :=
    hf'_cont.div hf_cont fun X hX ↦ by rcases hX with ⟨η, hη, rfl⟩; exact hf_nz η hη
  have hsub := intervalIntegral.integral_comp_mul_deriv' hF_deriv hF'_cont hg_cont
  rw [hF0, hFt] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  simp only [Function.comp_def]; field_simp [hf_nz η hη]

/-- Exact exponential identity `exp(∫₀ᵗ (1 - f'(F(η))) dη) = exp(t) * (f(s) / f(x))`. -/
theorem exp_integral_one_sub_deriv_eq {f F_curve : ℝ → ℝ} {s x t : ℝ}
    (hF0 : F_curve 0 = s) (hFt : F_curve t = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt F_curve (f (F_curve η)) η)
    (hf_diff : ∀ η ∈ uIcc (0 : ℝ) t, DifferentiableAt ℝ f (F_curve η))
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, f (F_curve η) ≠ 0)
    (hf'_int : IntervalIntegrable (fun η ↦ deriv f (F_curve η)) volume 0 t) :
    Real.exp (∫ η in (0 : ℝ)..t, (1 - deriv f (F_curve η))) =
      Real.exp t * (f s / f x) := by
  have hf_comp_cont : ContinuousOn (fun η ↦ f (F_curve η)) (uIcc 0 t) := fun η hη ↦
    (hf_diff η hη).continuousAt.continuousWithinAt.comp
      (hF_deriv η hη).continuousAt.continuousWithinAt (mapsTo_univ _ _)
  have hs_nz : f s ≠ 0 := hF0 ▸ hf_nz 0 left_mem_uIcc
  have hx_nz : f x ≠ 0 := hFt ▸ hf_nz t right_mem_uIcc
  have hsame_sign : 0 < f x / f s := by
    by_contra hle
    have hmul_neg : f s * f x < 0 := by
      have hneg := lt_of_le_of_ne (not_lt.mp hle) (div_ne_zero hx_nz hs_nz)
      have hsq : f x / f s * (f s * f s) = f s * f x := by field_simp [hs_nz]
      rw [← hsq]; exact mul_neg_of_neg_of_pos hneg (mul_self_pos.mpr hs_nz)
    have h0_mem : (0 : ℝ) ∈ Icc (min (f (F_curve 0)) (f (F_curve t)))
        (max (f (F_curve 0)) (f (F_curve t))) := by
      rw [hF0, hFt]
      rcases le_total (f s) (f x) with h | h
      · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
      · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith
    obtain ⟨η₀, hη₀, hfz⟩ := intermediate_value_uIcc hf_comp_cont h0_mem
    exact hf_nz η₀ hη₀ hfz
  have hsub := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) hf'_int
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    integral_deriv_comp_char_eq_log_div hF0 hFt hF_deriv hf_diff hf_nz hf'_int] at hsub
  rw [hsub, Real.exp_sub, Real.exp_log hsame_sign]; field_simp [hs_nz, hx_nz]

/-- Explicit `O(u₀²)` error estimate for the special separable solution (`u0approx`). -/
theorem charDensitySol_separable_small_u0_bound {f F_curve : ℝ → ℝ} {s x t u₀ : ℝ}
    (hF0 : F_curve 0 = s) (hFt : F_curve t = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt F_curve (f (F_curve η)) η)
    (hf_diff : ∀ η ∈ uIcc (0 : ℝ) t, DifferentiableAt ℝ f (F_curve η))
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, f (F_curve η) ≠ 0)
    (hf'_int : IntervalIntegrable (fun η ↦ deriv f (F_curve η)) volume 0 t)
    (hsmall : |u₀ * ∫ η in (0 : ℝ)..t,
      Real.exp (∫ ξ in (0 : ℝ)..η, (1 - deriv f (F_curve ξ)))| ≤ 1 / 2) :
    |charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
        u₀ * Real.exp t * (f s / f x)| ≤
      2 * |Real.exp t * (f s / f x) *
        ∫ η in (0 : ℝ)..t, Real.exp (∫ ξ in (0 : ℝ)..η, (1 - deriv f (F_curve ξ)))| * u₀ ^ 2 := by
  let E : ℝ := Real.exp (∫ η in (0 : ℝ)..t, (1 - deriv f (F_curve η)))
  let J : ℝ := ∫ η in (0 : ℝ)..t, Real.exp (∫ ξ in (0 : ℝ)..η, (1 - deriv f (F_curve ξ)))
  have hE : E = Real.exp t * (f s / f x) :=
    exp_integral_one_sub_deriv_eq hF0 hFt hF_deriv hf_diff hf_nz hf'_int
  have hden_pos : 0 < 1 + u₀ * J := by linarith [(abs_le.mp hsmall).1]
  have hdiff : charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
      u₀ * Real.exp t * (f s / f x) = -(E * J * u₀ ^ 2) / (1 + u₀ * J) := by
    simp only [charDensitySol_apply, one_mul]
    rw [show u₀ * Real.exp t * (f s / f x) = u₀ * E by rw [hE]; ring]
    change u₀ * E / (1 + u₀ * J) - u₀ * E = -(E * J * u₀ ^ 2) / (1 + u₀ * J)
    field_simp [hden_pos.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hden_pos, abs_pow, sq_abs, ← hE]
  calc |E * J| * u₀ ^ 2 / (1 + u₀ * J) ≤ |E * J| * u₀ ^ 2 / (1 / 2) := by
        gcongr; linarith [(abs_le.mp hsmall).1]
    _ = 2 * |E * J| * u₀ ^ 2 := by ring

/-- Asymptotic `u₀ ≪ 1` expansion (`u0approx`) both as `u₀ → 0` and as `u₀ → 0⁺`. -/
theorem charDensitySol_separable_small_u0_isBigO {f F_curve : ℝ → ℝ} {s x t : ℝ}
    (hF0 : F_curve 0 = s) (hFt : F_curve t = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt F_curve (f (F_curve η)) η)
    (hf_diff : ∀ η ∈ uIcc (0 : ℝ) t, DifferentiableAt ℝ f (F_curve η))
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, f (F_curve η) ≠ 0)
    (hf'_int : IntervalIntegrable (fun η ↦ deriv f (F_curve η)) volume 0 t) :
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
          u₀ * Real.exp t * (f s / f x))
      =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
          u₀ * Real.exp t * (f s / f x))
      =O[𝓝[>] (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) := by
  let J : ℝ := ∫ η in (0 : ℝ)..t, Real.exp (∫ ξ in (0 : ℝ)..η, (1 - deriv f (F_curve ξ)))
  let C : ℝ := 2 * |Real.exp t * (f s / f x) * J|
  have hbound : ∀ᶠ u₀ in 𝓝 (0 : ℝ),
      ‖charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
          u₀ * Real.exp t * (f s / f x)‖ ≤ C * ‖u₀ ^ 2‖ := by
    have hlim : Tendsto (fun u₀ : ℝ ↦ |u₀ * J|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul
        (tendsto_const_nhds (x := J))).abs
    filter_upwards [hlim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u₀ hu₀
    simpa [Real.norm_eq_abs, C, J, abs_pow] using
      charDensitySol_separable_small_u0_bound hF0 hFt hF_deriv hf_diff hf_nz hf'_int hu₀
  have hO_nhds : (fun u₀ : ℝ ↦
      charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
        u₀ * Real.exp t * (f s / f x)) =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) :=
    Asymptotics.IsBigO.of_bound C hbound
  exact ⟨hO_nhds, hO_nhds.mono nhdsWithin_le_nhds⟩

/-- Profile form of `u0approx` with `u₀(x) = ε * u₀₀(x)` and `s = G(t; x) = F(-t; x)`. -/
theorem charDensitySol_separable_small_u0_profile_isBigO {f : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {u₀₀ : ℝ → ℝ} {t x : ℝ}
    (hG_symm : G t x = F (-t) x)
    (hF0 : F 0 (G t x) = G t x) (hFt : F t (G t x) = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt (fun τ ↦ F τ (G t x)) (f (F η (G t x))) η)
    (hf_diff : ∀ η ∈ uIcc (0 : ℝ) t, DifferentiableAt ℝ f (F η (G t x)))
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, f (F η (G t x)) ≠ 0)
    (hf'_int : IntervalIntegrable (fun η ↦ deriv f (F η (G t x))) volume 0 t) :
    (fun ε : ℝ ↦
        charDensitySol (ε * u₀₀ (G t x)) (fun η ↦ 1 - deriv f (F η (G t x))) (fun _ ↦ 1) t -
          (ε * u₀₀ (G t x)) * Real.exp t * (f (F (-t) x) / f x))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hbase := (charDensitySol_separable_small_u0_isBigO
    (F_curve := fun η ↦ F η (G t x)) hF0 hFt hF_deriv hf_diff hf_nz hf'_int).1
  have htend : Tendsto (fun ε : ℝ ↦ ε * u₀₀ (G t x)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul
      (tendsto_const_nhds (x := u₀₀ (G t x)))
  have hcomp : (fun ε : ℝ ↦
      charDensitySol (ε * u₀₀ (G t x)) (fun η ↦ 1 - deriv f (F η (G t x))) (fun _ ↦ 1) t -
        (ε * u₀₀ (G t x)) * Real.exp t * (f (G t x) / f x)) =O[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ (ε * u₀₀ (G t x)) ^ 2) := hbase.comp_tendsto htend
  have hO_eps : (fun ε : ℝ ↦ (ε * u₀₀ (G t x)) ^ 2) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    refine Asymptotics.IsBigO.of_bound ((u₀₀ (G t x)) ^ 2) (Eventually.of_forall fun ε ↦ ?_)
    simp only [Real.norm_eq_abs, mul_pow, abs_mul, abs_pow, sq_abs]; rw [mul_comm]
  simpa [hG_symm] using hcomp.trans hO_eps

end SmallInitialSeparableFormula

end Papers.arxiv_2210_14217
