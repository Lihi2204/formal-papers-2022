/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.Defs

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2209_13327.GlobalParabolic
import Papers.arxiv_2209_13327.GlobalWellPosedness

/-!
# Long-Time Asymptotic Dynamics on Finite Graphs Without Boundary

This module formalizes the complete classification of asymptotic dynamics for the two-species
Lotka–Volterra competition system on a finite connected weighted graph without boundary
(`Theorem 1.5`  in Section 4.4 of Hu and Lei, `arXiv:2209.13327`).

## Main declarations

- `whole_case1_extinction_u`: competitive exclusion of species `u` when `a₁ / a₂ < b₁ / b₂` and
  `a₁ / a₂ < c₁ / c₂` (`Theorem 1.5(i)`).
- `whole_case2_extinction_v`: competitive exclusion of species `v` when `b₁ / b₂ < a₁ / a₂` and
  `c₁ / c₂ < a₁ / a₂` (`Theorem 1.5(ii)`).
- `whole_case3_coexistence`: global convergence to the positive coexistence steady state `(ξ, η)`
  in the weak competition regime `c₁ / c₂ < a₁ / a₂ < b₁ / b₂` (`Theorem 1.5(iii)`).
- `whole_case4_bistability`: basins of attraction of `(a₁ / b₁, 0)` and `(0, a₂ / c₂)` in the
  strong competition regime `b₁ / b₂ < a₁ / a₂ < c₁ / c₂` (`Theorem 1.5(iv)`).
- `theorem_1_5_whole_dynamics`: combined four-case asymptotic classification (`Theorem \ref{m2}`).

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 1 (`Theorem \ref{m2}`, lines 260–272).
- Section 4.4 (proof of `Theorem \ref{m2}`, lines 1261–1338, together with the coupled upper-lower
  solution constructions in Section 4.2, lines 746–1019).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology

/-! ### Private Helpers: Exponential Barriers, Time-Shifted Sandwiching, and Symmetry -/

section Helpers

private lemma hasDerivAt_const_add_mul_exp (a b r t₀ t : ℝ) :
    HasDerivAt (fun s ↦ a + b * Real.exp (-r * (s - t₀)))
      (-r * b * Real.exp (-r * (t - t₀))) t := by
  have h1 : HasDerivAt (fun s ↦ -r * (s - t₀)) (-r) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-r)
  exact ((h1.exp.const_mul b).const_add a).congr_deriv (by ring)

private lemma hasDerivAt_div_const_add_mul_exp (a b r t₀ c t : ℝ) :
    HasDerivAt (fun s ↦ (a + b * Real.exp (-r * (s - t₀))) / c)
      (-r * b * Real.exp (-r * (t - t₀)) / c) t :=
  (hasDerivAt_const_add_mul_exp a b r t₀ t).div_const c

private lemma tendsto_exp_neg_mul_sub_atTop {r : ℝ} (hr : 0 < r) (t₀ : ℝ) :
    Tendsto (fun t ↦ Real.exp (-r * (t - t₀))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ r * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hr tendsto_id
  have h2 : Tendsto (fun t ↦ Real.exp (r * t₀) * Real.exp (-(r * t))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)
  refine h2.congr fun t ↦ ?_
  rw [← Real.exp_add]
  ring_nf

private lemma tendsto_div_const_add_mul_exp_atTop (a b : ℝ) {r : ℝ} (hr : 0 < r) (t₀ c : ℝ) :
    Tendsto (fun t ↦ (a + b * Real.exp (-r * (t - t₀))) / c) atTop (𝓝 (a / c)) := by
  have h1 : Tendsto (fun t ↦ (a + b * Real.exp (-r * (t - t₀))) / c) atTop
      (𝓝 ((a + b * 0) / c)) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_exp_neg_mul_sub_atTop hr t₀))).div_const c
  simpa using h1

private lemma squeeze_const_of_bounds {f l u : ℝ → ℝ} {L : ℝ} {t₀ : ℝ}
    (hle : ∀ t ≥ t₀, l t ≤ f t ∧ f t ≤ u t)
    (hl : Tendsto l atTop (𝓝 L)) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hle t ht).1⟩)
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hle t ht).2⟩)

private lemma isLVWholeSol_shift {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsLVWholeSol D p (fun x ↦ u x t₀) (fun x ↦ v x t₀)
      (fun x τ ↦ u x (t₀ + τ)) (fun x τ ↦ v x (t₀ + τ)) := by
  obtain ⟨hu_reg, hv_reg, hpde, _⟩ := hsol
  obtain ⟨u', hu'c, hu'd⟩ := hu_reg.2
  obtain ⟨v', hv'c, hv'd⟩ := hv_reg.2
  have hshift : Continuous (fun τ : ℝ ↦ t₀ + τ) := continuous_const.add continuous_id
  refine ⟨⟨fun x ↦ (hu_reg.1 x).comp hshift.continuousOn fun _ (h : 0 ≤ _) ↦
      mem_Ici.mpr (by linarith),
    fun x τ ↦ u' x (t₀ + τ),
    fun x hx ↦ (hu'c x hx).comp hshift.continuousOn fun _ (h : 0 < _) ↦
      mem_Ioi.mpr (by linarith),
    fun x hx τ (hτ : 0 < τ) ↦ by
      simpa [Function.comp_def] using
        (hu'd x hx (t₀ + τ) (mem_Ioi.mpr (by linarith))).comp τ
          ((hasDerivAt_id τ).const_add t₀)⟩,
    ⟨fun x ↦ (hv_reg.1 x).comp hshift.continuousOn fun _ (h : 0 ≤ _) ↦
      mem_Ici.mpr (by linarith),
    fun x τ ↦ v' x (t₀ + τ),
    fun x hx ↦ (hv'c x hx).comp hshift.continuousOn fun _ (h : 0 < _) ↦
      mem_Ioi.mpr (by linarith),
    fun x hx τ (hτ : 0 < τ) ↦ by
      simpa [Function.comp_def] using
        (hv'd x hx (t₀ + τ) (mem_Ioi.mpr (by linarith))).comp τ
          ((hasDerivAt_id τ).const_add t₀)⟩,
    fun x τ (hτ : 0 < τ) ↦ ?_, fun x ↦ by simp⟩
  obtain ⟨hdu, hdv⟩ := hpde x (t₀ + τ) (mem_Ioi.mpr (by linarith))
  exact ⟨by simpa [Function.comp_def] using hdu.comp τ ((hasDerivAt_id τ).const_add t₀),
    by simpa [Function.comp_def] using hdv.comp τ ((hasDerivAt_id τ).const_add t₀)⟩

private lemma lvReaction_continuousOn_pair {α : Type*} (p : LVParams) (k : Fin 2) (x : α) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦ lvReaction p k x q.1 q.2) (Ici 0 ×ˢ Set.univ) := by
  simp only [lvReaction_def]; split_ifs <;> fun_prop

/-- Time-shifted sandwiching lemma on `[t₀, ∞)` for space-independent coupled upper and lower
solutions of the whole-graph Lotka–Volterra system `\eqref{41}`. -/
private lemma lvWholeSol_sandwiched_Ici {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hnn : ∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {uBar₀ uBar₁ uUnder₀ uUnder₁ uBar₀' uBar₁' uUnder₀' uUnder₁' : ℝ → ℝ}
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hord_bar : ∀ t ≥ t₀,
      0 ≤ uUnder₀ t ∧ uUnder₀ t ≤ uBar₀ t ∧ uBar₀ t ≤ B₁ ∧
      0 ≤ uUnder₁ t ∧ uUnder₁ t ≤ uBar₁ t ∧ uBar₁ t ≤ B₂)
    (hderiv : ∀ t : ℝ,
      HasDerivAt uBar₀ (uBar₀' t) t ∧ HasDerivAt uBar₁ (uBar₁' t) t ∧
      HasDerivAt uUnder₀ (uUnder₀' t) t ∧ HasDerivAt uUnder₁ (uUnder₁' t) t)
    (hcont : Continuous uBar₀' ∧ Continuous uBar₁' ∧ Continuous uUnder₀' ∧ Continuous uUnder₁')
    (hineq : ∀ t > t₀,
      uBar₀ t * (p.a₁ - p.b₁ * uBar₀ t - p.c₁ * uUnder₁ t) ≤ uBar₀' t ∧
      uUnder₀' t ≤ uUnder₀ t * (p.a₁ - p.b₁ * uUnder₀ t - p.c₁ * uBar₁ t) ∧
      uBar₁ t * (p.a₂ - p.b₂ * uUnder₀ t - p.c₂ * uBar₁ t) ≤ uBar₁' t ∧
      uUnder₁' t ≤ uUnder₁ t * (p.a₂ - p.b₂ * uBar₀ t - p.c₂ * uUnder₁ t))
    (hinit : ∀ x : V,
      uUnder₀ t₀ ≤ u x t₀ ∧ u x t₀ ≤ uBar₀ t₀ ∧ uUnder₁ t₀ ≤ v x t₀ ∧ v x t₀ ≤ uBar₁ t₀) :
    ∀ x : V, ∀ t ≥ t₀,
      uUnder₀ t ≤ u x t ∧ u x t ≤ uBar₀ t ∧ uUnder₁ t ≤ v x t ∧ v x t ≤ uBar₁ t := by
  let wBar : Fin 2 → V → ℝ → ℝ :=
    fun k _ τ ↦ if k = 0 then uBar₀ (t₀ + τ) else uBar₁ (t₀ + τ)
  let wUnder : Fin 2 → V → ℝ → ℝ :=
    fun k _ τ ↦ if k = 0 then uUnder₀ (t₀ + τ) else uUnder₁ (t₀ + τ)
  have hshift : Continuous (fun τ : ℝ ↦ t₀ + τ) := continuous_const.add continuous_id
  have hbox : ∀ k x, ∀ τ ≥ 0,
      0 ≤ min (wBar k x τ) (wUnder k x τ) ∧
      max (wBar k x τ) (wUnder k x τ) ≤ if k = 0 then B₁ else B₂ := by
    intro k x τ hτ
    obtain ⟨h0a, h0b, h0c, h1a, h1b, h1c⟩ := hord_bar (t₀ + τ) (by linarith)
    fin_cases k <;> simp [wBar, wUnder, h0a, h0b, h0c, h1a, h1b, h1c]
  have hqm_base := lvReaction_mixedQuasimonotone (Set.univ : Set V) Set.univ p
    (W := fun _ _ _ ↦ 0) (Z := fun k _ _ ↦ if k = 0 then B₁ else B₂) (fun _ _ _ ↦ le_rfl)
  obtain ⟨L, _, hL_base⟩ :=
    lvReaction_lipschitzOn (Set.univ : Set V) Set.univ p hB₁ hB₂
  have hcul : ∀ T > 0, IsCoupledUpperLowerWhole D (fun k x τ z ↦ lvReaction p k x τ z)
      (fun _ ↦ ∅) (fun k x ↦ if k = 0 then u x t₀ else v x t₀) T wBar wUnder := by
    intro T _
    refine ⟨⟨fun _ ↦ Finset.notMem_empty _, fun k x _ τ hτ z₁ z₂ hz₁ hz₂ j hdiff huv ↦ ?_⟩,
      fun k ↦ ⟨fun _ ↦ ?_, fun _ τ ↦ if k = 0 then uBar₀' (t₀ + τ) else uBar₁' (t₀ + τ),
        fun _ _ ↦ ?_, fun _ _ τ _ ↦ ?_⟩,
      fun k ↦ ⟨fun _ ↦ ?_, fun _ τ ↦ if k = 0 then uUnder₀' (t₀ + τ) else uUnder₁' (t₀ + τ),
        fun _ _ ↦ ?_, fun _ _ τ _ ↦ ?_⟩,
      fun k ↦ ⟨fun _ τ ↦ if k = 0 then uBar₀' (t₀ + τ) else uBar₁' (t₀ + τ),
        fun _ τ ↦ if k = 0 then uUnder₀' (t₀ + τ) else uUnder₁' (t₀ + τ),
        fun x τ hτ ↦ ?_⟩,
      fun k x ↦ ?_⟩
    · have hb0 := hbox 0 x τ hτ.1.le
      have hb1 := hbox 1 x τ hτ.1.le
      have hz₁' : inOrderInterval z₁ (fun _ ↦ 0) (fun l ↦ if l = 0 then B₁ else B₂) := by
        intro l; fin_cases l
        · exact ⟨hb0.1.trans (hz₁ 0).1, (hz₁ 0).2.trans (by simpa using hb0.2)⟩
        · exact ⟨hb1.1.trans (hz₁ 1).1, (hz₁ 1).2.trans (by simpa using hb1.2)⟩
      have hz₂' : inOrderInterval z₂ (fun _ ↦ 0) (fun l ↦ if l = 0 then B₁ else B₂) := by
        intro l; fin_cases l
        · exact ⟨hb0.1.trans (hz₂ 0).1, (hz₂ 0).2.trans (by simpa using hb0.2)⟩
        · exact ⟨hb1.1.trans (hz₂ 1).1, (hz₂ 1).2.trans (by simpa using hb1.2)⟩
      exact hqm_base.2 k x trivial τ trivial z₁ z₂ hz₁' hz₂' j hdiff huv
    · fin_cases k
      · exact ((continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).1.continuousAt).comp
          hshift).continuousOn
      · exact ((continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).2.1.continuousAt).comp
          hshift).continuousOn
    · fin_cases k
      · exact (hcont.1.comp hshift).continuousOn
      · exact (hcont.2.1.comp hshift).continuousOn
    · fin_cases k
      · simpa [wBar, Function.comp_def] using
          ((hderiv (t₀ + τ)).1.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt
      · simpa [wBar, Function.comp_def] using
          ((hderiv (t₀ + τ)).2.1.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt
    · fin_cases k
      · exact ((continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).2.2.1.continuousAt).comp
          hshift).continuousOn
      · exact ((continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).2.2.2.continuousAt).comp
          hshift).continuousOn
    · fin_cases k
      · exact (hcont.2.2.1.comp hshift).continuousOn
      · exact (hcont.2.2.2.comp hshift).continuousOn
    · fin_cases k
      · simpa [wUnder, Function.comp_def] using
          ((hderiv (t₀ + τ)).2.2.1.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt
      · simpa [wUnder, Function.comp_def] using
          ((hderiv (t₀ + τ)).2.2.2.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt
    · obtain ⟨h1, h2, h3, h4⟩ := hineq (t₀ + τ) (by linarith [hτ.1])
      fin_cases k
      · refine ⟨by simpa [wBar, Function.comp_def] using
            ((hderiv (t₀ + τ)).1.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt,
          by simpa [wUnder, Function.comp_def] using
            ((hderiv (t₀ + τ)).2.2.1.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt,
          ?_, ?_⟩
        · change lvReaction p 0 x τ (coupleVec (fun _ ↦ ∅) 0 (fun l ↦ wBar l x τ)
              (fun l ↦ wUnder l x τ)) ≤
            parabolicWholeVal D 0 (uBar₀' (t₀ + τ)) (fun y ↦ wBar 0 y τ) x
          simpa [wBar, wUnder, parabolicWholeVal_apply, wholeLaplacian_apply, lvReaction_zero,
            coupleVec_apply] using h1
        · change parabolicWholeVal D 0 (uUnder₀' (t₀ + τ)) (fun y ↦ wUnder 0 y τ) x ≤
            lvReaction p 0 x τ (coupleVec (fun _ ↦ ∅) 0 (fun l ↦ wUnder l x τ)
              (fun l ↦ wBar l x τ))
          simpa [wBar, wUnder, parabolicWholeVal_apply, wholeLaplacian_apply, lvReaction_zero,
            coupleVec_apply] using h2
      · refine ⟨by simpa [wBar, Function.comp_def] using
            ((hderiv (t₀ + τ)).2.1.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt,
          by simpa [wUnder, Function.comp_def] using
            ((hderiv (t₀ + τ)).2.2.2.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt,
          ?_, ?_⟩
        · change lvReaction p 1 x τ (coupleVec (fun _ ↦ ∅) 1 (fun l ↦ wBar l x τ)
              (fun l ↦ wUnder l x τ)) ≤
            parabolicWholeVal D 1 (uBar₁' (t₀ + τ)) (fun y ↦ wBar 1 y τ) x
          simpa [wBar, wUnder, parabolicWholeVal_apply, wholeLaplacian_apply, lvReaction_one,
            coupleVec_apply] using h3
        · change parabolicWholeVal D 1 (uUnder₁' (t₀ + τ)) (fun y ↦ wUnder 1 y τ) x ≤
            lvReaction p 1 x τ (coupleVec (fun _ ↦ ∅) 1 (fun l ↦ wUnder l x τ)
              (fun l ↦ wBar l x τ))
          simpa [wBar, wUnder, parabolicWholeVal_apply, wholeLaplacian_apply, lvReaction_one,
            coupleVec_apply] using h4
    · obtain ⟨hi1, hi2, hi3, hi4⟩ := hinit x
      fin_cases k
      · simpa [wBar, wUnder] using ⟨hi1, hi2⟩
      · simpa [wBar, wUnder] using ⟨hi3, hi4⟩
  have hlip : ∀ T > 0, ∃ M : ℝ, IsFieldLipschitzOn Set.univ (Ioc 0 T)
      (fun k x τ z ↦ lvReaction p k x τ z)
      (fun k x τ ↦ min (wBar k x τ) (wUnder k x τ))
      (fun k x τ ↦ max (wBar k x τ) (wUnder k x τ)) M := by
    intro T _
    refine ⟨L, hL_base.1, fun k x _ τ hτ z₁ z₂ hz₁ hz₂ ↦ ?_⟩
    have hb0 := hbox 0 x τ hτ.1.le
    have hb1 := hbox 1 x τ hτ.1.le
    have hz₁' : inOrderInterval z₁ (fun _ ↦ 0) (fun l ↦ if l = 0 then B₁ else B₂) := by
      intro l; fin_cases l
      · exact ⟨hb0.1.trans (hz₁ 0).1, (hz₁ 0).2.trans (by simpa using hb0.2)⟩
      · exact ⟨hb1.1.trans (hz₁ 1).1, (hz₁ 1).2.trans (by simpa using hb1.2)⟩
    have hz₂' : inOrderInterval z₂ (fun _ ↦ 0) (fun l ↦ if l = 0 then B₁ else B₂) := by
      intro l; fin_cases l
      · exact ⟨hb0.1.trans (hz₂ 0).1, (hz₂ 0).2.trans (by simpa using hb0.2)⟩
      · exact ⟨hb1.1.trans (hz₂ 1).1, (hz₂ 1).2.trans (by simpa using hb1.2)⟩
    exact hL_base.2 k x trivial τ trivial z₁ z₂ hz₁' hz₂'
  obtain ⟨w, hw_sol, hw_ord, _⟩ := existsUnique_parabolic_whole_global D
    (F := fun k x τ z ↦ lvReaction p k x τ z) (inc := fun _ ↦ ∅)
    (φ := fun k x ↦ if k = 0 then u x t₀ else v x t₀)
    (uBar := wBar) (uUnder := wUnder) hcul hlip
    (fun k x ↦ lvReaction_continuousOn_pair p k x)
  obtain ⟨u_s, v_s, _, _, _, huniq⟩ := existsUnique_lvWholeSol D p
    (fun x ↦ (hnn x t₀ ht₀).1) (fun x ↦ (hnn x t₀ ht₀).2)
  have hw_lv : IsLVWholeSol D p (fun x ↦ u x t₀) (fun x ↦ v x t₀) (w 0) (w 1) :=
    ⟨hw_sol.1 0, hw_sol.1 1, fun x τ hτ ↦
      ⟨by simpa [lvReaction_zero] using hw_sol.2.1 0 x τ hτ,
       by simpa [lvReaction_one] using hw_sol.2.1 1 x τ hτ⟩,
     fun x ↦ ⟨hw_sol.2.2 0 x, hw_sol.2.2 1 x⟩⟩
  have heq_sh := huniq (fun x τ ↦ u x (t₀ + τ)) (fun x τ ↦ v x (t₀ + τ))
    (isLVWholeSol_shift D p hsol ht₀)
  have heq_w := huniq (w 0) (w 1) hw_lv
  intro x t ht
  have hτ : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have h0 := hw_ord 0 x (t - t₀) hτ
  have h1 := hw_ord 1 x (t - t₀) hτ
  have hu_eq : u x t = w 0 x (t - t₀) := by
    have := (heq_sh x (t - t₀) hτ).1.trans (heq_w x (t - t₀) hτ).1.symm
    simpa [add_sub_cancel] using this
  have hv_eq : v x t = w 1 x (t - t₀) := by
    have := (heq_sh x (t - t₀) hτ).2.trans (heq_w x (t - t₀) hτ).2.symm
    simpa [add_sub_cancel] using this
  rw [hu_eq, hv_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [wUnder, add_sub_cancel] using h0.1
  · simpa [wBar, add_sub_cancel] using h0.2
  · simpa [wUnder, add_sub_cancel] using h1.1
  · simpa [wBar, add_sub_cancel] using h1.2

private def swapWholeGraphData {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) : WholeGraphData V 2 where
  weight := ![D.weight 1, D.weight 0]
  meas := ![D.meas 1, D.meas 0]
  diff := ![D.diff 1, D.diff 0]
  isWeight k := by fin_cases k <;> [exact D.isWeight 1; exact D.isWeight 0]
  meas_pos k x := by fin_cases k <;> [exact D.meas_pos 1 x; exact D.meas_pos 0 x]
  diff_pos k := by fin_cases k <;> [exact D.diff_pos 1; exact D.diff_pos 0]
  connected k := by fin_cases k <;> [exact D.connected 1; exact D.connected 0]

private def swapLVParams (p : LVParams) : LVParams where
  a₁ := p.a₂
  b₁ := p.c₂
  c₁ := p.b₂
  a₂ := p.a₁
  b₂ := p.c₁
  c₂ := p.b₁
  ha₁ := p.ha₂
  hb₁ := p.hc₂
  hc₁ := p.hb₂
  ha₂ := p.ha₁
  hb₂ := p.hc₁
  hc₂ := p.hb₁

private lemma isLVWholeSol_swap {V : Type*} [Fintype V]
    {D : WholeGraphData V 2} {p : LVParams} {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (h : IsLVWholeSol D p u₀ v₀ u v) :
    IsLVWholeSol (swapWholeGraphData D) (swapLVParams p) v₀ u₀ v u := by
  obtain ⟨hu, hv, hpde, hinit⟩ := h
  refine ⟨hv, hu, fun x t ht ↦ ?_, fun x ↦ ⟨(hinit x).2, (hinit x).1⟩⟩
  obtain ⟨hdu, hdv⟩ := hpde x t ht
  refine ⟨?_, ?_⟩
  · refine hdv.congr_deriv ?_
    simp only [swapWholeGraphData, swapLVParams, wholeLaplacian_apply, Matrix.cons_val_zero]; ring
  · refine hdu.congr_deriv ?_
    simp only [swapWholeGraphData, swapLVParams, wholeLaplacian_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private lemma lvDet_swap (p : LVParams) : lvDet (swapLVParams p) = lvDet p := by
  rw [lvDet_def, lvDet_def]; dsimp only [swapLVParams]; ring

private lemma lvXi_swap (p : LVParams) : lvXi (swapLVParams p) = lvEta p := by
  rw [lvXi_def, lvEta_def, lvDet_def, lvDet_def]; dsimp only [swapLVParams]; ring

private lemma lvEta_swap (p : LVParams) : lvEta (swapLVParams p) = lvXi p := by
  rw [lvEta_def, lvXi_def, lvDet_def, lvDet_def]; dsimp only [swapLVParams]; ring

private lemma lv_xi_eta_eq (p : LVParams) (hdet : lvDet p ≠ 0) :
    p.a₁ - p.b₁ * lvXi p - p.c₁ * lvEta p = 0 ∧
    p.a₂ - p.b₂ * lvXi p - p.c₂ * lvEta p = 0 := by
  have hdet' : p.b₁ * p.c₂ - p.b₂ * p.c₁ ≠ 0 := hdet
  refine ⟨?_, ?_⟩
  · rw [lvXi_def, lvEta_def, lvDet_def]
    rw [mul_div_assoc', mul_div_assoc', sub_sub, ← add_div, sub_eq_zero, eq_div_iff hdet']; ring
  · rw [lvXi_def, lvEta_def, lvDet_def]
    rw [mul_div_assoc', mul_div_assoc', sub_sub, ← add_div, sub_eq_zero, eq_div_iff hdet']; ring

end Helpers

/-! ### Case (i) and Case (ii): Competitive Exclusion (`Theorem 1.5(i)–(ii)`) -/

section Exclusion

private lemma case1_ode_ineq (p : LVParams) {ε σ β q E Eq : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hβ : 0 < β) (_hq : 0 < q)
    (hσ_lt_a₂ : σ < p.a₂)
    (hσ_c : σ < p.a₂ - p.c₂ / p.c₁ * (p.a₁ + ε))
    (hβ_1 : β ≤ p.c₁ / p.c₂ * σ + ε)
    (hβ_2 : β * (p.a₂ - σ) ≤ σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)))
    (hβ_3 : β ≤ p.a₂) (hq_def : q = p.c₁ / p.c₂ * (p.a₂ + ε) + σ - p.a₁)
    (hE0 : 0 < E) (hE1 : E ≤ 1) (hEq0 : 0 < Eq) (hEq1 : Eq ≤ 1) :
    ((0 + (p.a₁ + ε) * E) / p.b₁) *
      (p.a₁ - p.b₁ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
        p.c₁ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂)) ≤ -β * (p.a₁ + ε) * E / p.b₁ ∧
    -q * σ * Eq / p.b₁ ≤ ((0 + σ * Eq) / p.b₁) *
      (p.a₁ - p.b₁ * ((0 + σ * Eq) / p.b₁) -
        p.c₁ * ((p.a₂ + ε * E) / p.c₂)) ∧
    ((p.a₂ + ε * E) / p.c₂) *
      (p.a₂ - p.b₂ * ((0 + σ * Eq) / p.b₁) -
        p.c₂ * ((p.a₂ + ε * E) / p.c₂)) ≤ -β * ε * E / p.c₂ ∧
    -β * -(p.a₂ - σ) * E / p.c₂ ≤ ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂) *
      (p.a₂ - p.b₂ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
        p.c₂ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂)) := by
  have ha₁ := p.ha₁; have ha₂ := p.ha₂; have hb₁ := p.hb₁; have hb₂ := p.hb₂
  have hc₁ := p.hc₁; have hc₂ := p.hc₂
  have ha₂_sub_σ : 0 < p.a₂ - σ := sub_pos.mpr hσ_lt_a₂
  have hb_term_pos : 0 ≤ p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε) := by
    by_contra hlt
    push Not at hlt
    have hneg : σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) < 0 := mul_neg_of_pos_of_neg hσ hlt
    have hnonneg : 0 ≤ β * (p.a₂ - σ) := mul_nonneg hβ.le ha₂_sub_σ.le
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc_diff : 0 < p.c₁ * (p.a₂ - σ) / p.c₂ - (p.a₁ + ε) := by
      have h1' : σ + p.c₂ * (p.a₁ + ε) / p.c₁ < p.a₂ := by
        have := lt_sub_iff_add_lt.mp hσ_c
        simpa [div_mul_eq_mul_div] using this
      have h2' : p.c₂ * (p.a₁ + ε) < (p.a₂ - σ) * p.c₁ := (div_lt_iff₀ hc₁).mp (by linarith)
      rw [sub_pos, lt_div_iff₀ hc₂]; linarith
    have hid : p.a₁ - p.b₁ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
        p.c₁ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂) =
        (p.a₁ - p.c₁ * p.a₂ / p.c₂) +
        (p.c₁ * (p.a₂ - σ) / p.c₂ - (p.a₁ + ε)) * E := by
      field_simp [hb₁.ne', hc₂.ne']; ring
    have hid2 : (p.a₁ - p.c₁ * p.a₂ / p.c₂) +
        (p.c₁ * (p.a₂ - σ) / p.c₂ - (p.a₁ + ε)) = -(p.c₁ / p.c₂ * σ + ε) := by
      field_simp [hc₂.ne']; ring
    have hmulE : (p.c₁ * (p.a₂ - σ) / p.c₂ - (p.a₁ + ε)) * E ≤
        p.c₁ * (p.a₂ - σ) / p.c₂ - (p.a₁ + ε) :=
      mul_le_of_le_one_right hc_diff.le hE1
    have hfac : p.a₁ - p.b₁ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
        p.c₁ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂) ≤ -β := by linarith
    calc (0 + (p.a₁ + ε) * E) / p.b₁ *
          (p.a₁ - p.b₁ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
            p.c₁ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂))
      _ ≤ (0 + (p.a₁ + ε) * E) / p.b₁ * (-β) := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = -β * (p.a₁ + ε) * E / p.b₁ := by ring
  · have hid : p.a₁ - p.b₁ * ((0 + σ * Eq) / p.b₁) -
        p.c₁ * ((p.a₂ + ε * E) / p.c₂) =
        p.a₁ - σ * Eq - p.c₁ / p.c₂ * (p.a₂ + ε * E) := by
      field_simp [hb₁.ne', hc₂.ne']; ring
    have h1' : σ * Eq ≤ σ := mul_le_of_le_one_right hσ.le hEq1
    have h2' : p.c₁ / p.c₂ * (p.a₂ + ε * E) ≤ p.c₁ / p.c₂ * (p.a₂ + ε) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right hε.le hE1]) (by positivity)
    have hfac : -q ≤ p.a₁ - p.b₁ * ((0 + σ * Eq) / p.b₁) -
        p.c₁ * ((p.a₂ + ε * E) / p.c₂) := by rw [hid, hq_def]; linarith
    calc -q * σ * Eq / p.b₁
      _ = (0 + σ * Eq) / p.b₁ * (-q) := by ring
      _ ≤ (0 + σ * Eq) / p.b₁ *
          (p.a₁ - p.b₁ * ((0 + σ * Eq) / p.b₁) -
            p.c₁ * ((p.a₂ + ε * E) / p.c₂)) := mul_le_mul_of_nonneg_left hfac (by positivity)
  · have hid : p.a₂ - p.b₂ * ((0 + σ * Eq) / p.b₁) -
        p.c₂ * ((p.a₂ + ε * E) / p.c₂) = -(p.b₂ * σ * Eq / p.b₁ + ε * E) := by
      field_simp [hb₁.ne', hc₂.ne']; ring
    have hneg : -(p.b₂ * σ * Eq / p.b₁ + ε * E) ≤ -(ε * E) := by
      have : 0 ≤ p.b₂ * σ * Eq / p.b₁ := by positivity
      linarith
    have hge : β / p.c₂ ≤ (p.a₂ + ε * E) / p.c₂ :=
      div_le_div_of_nonneg_right (by linarith [show 0 ≤ ε * E by positivity]) hc₂.le
    have hnonpos : -(ε * E) ≤ 0 := neg_nonpos.mpr (by positivity)
    calc (p.a₂ + ε * E) / p.c₂ *
          (p.a₂ - p.b₂ * ((0 + σ * Eq) / p.b₁) - p.c₂ * ((p.a₂ + ε * E) / p.c₂))
      _ = (p.a₂ + ε * E) / p.c₂ * -(p.b₂ * σ * Eq / p.b₁ + ε * E) := by rw [hid]
      _ ≤ (p.a₂ + ε * E) / p.c₂ * (-(ε * E)) := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ ≤ (β / p.c₂) * (-(ε * E)) := mul_le_mul_of_nonpos_right hge hnonpos
      _ = -β * ε * E / p.c₂ := by ring
  · have hid : p.a₂ - p.b₂ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
        p.c₂ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂) =
        (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E := by
      field_simp [hb₁.ne', hc₂.ne']; ring
    have hge : σ / p.c₂ ≤ (p.a₂ + -(p.a₂ - σ) * E) / p.c₂ :=
      div_le_div_of_nonneg_right (by linarith [mul_le_of_le_one_right ha₂_sub_σ.le hE1]) hc₂.le
    calc -β * -(p.a₂ - σ) * E / p.c₂
      _ = (β * (p.a₂ - σ) / p.c₂) * E := by ring
      _ ≤ (σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) / p.c₂) * E :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ_2 hc₂.le) hE0.le
      _ = (σ / p.c₂) * ((p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E) := by ring
      _ ≤ (p.a₂ + -(p.a₂ - σ) * E) / p.c₂ *
          ((p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E) :=
          mul_le_mul_of_nonneg_right hge (mul_nonneg hb_term_pos hE0.le)
      _ = (p.a₂ + -(p.a₂ - σ) * E) / p.c₂ *
          (p.a₂ - p.b₂ * ((0 + (p.a₁ + ε) * E) / p.b₁) -
            p.c₂ * ((p.a₂ + -(p.a₂ - σ) * E) / p.c₂)) := by rw [hid]

private lemma whole_case1_barrier_bound {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hnn : ∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    {t₀ ε σ β q : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 < ε) (hσ : 0 < σ) (hβ : 0 < β)
    (hσ_lt_a₁ : σ ≤ p.a₁ + ε) (hσ_lt_a₂ : σ < p.a₂)
    (hσ_c : σ < p.a₂ - p.c₂ / p.c₁ * (p.a₁ + ε))
    (hβ_1 : β ≤ p.c₁ / p.c₂ * σ + ε)
    (hβ_2 : β * (p.a₂ - σ) ≤ σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)))
    (hβ_3 : β ≤ p.a₂) (hβ_le_q : β ≤ q)
    (hq_def : q = p.c₁ / p.c₂ * (p.a₂ + ε) + σ - p.a₁)
    (hinit : ∀ x : V,
      σ ≤ p.b₁ * u x t₀ ∧ u x t₀ ≤ (p.a₁ + ε) / p.b₁ ∧
      σ ≤ p.c₂ * v x t₀ ∧ v x t₀ ≤ (p.a₂ + ε) / p.c₂) :
    ∀ x : V, ∀ t ≥ t₀,
      (0 + σ * Real.exp (-q * (t - t₀))) / p.b₁ ≤ u x t ∧
      u x t ≤ (0 + (p.a₁ + ε) * Real.exp (-β * (t - t₀))) / p.b₁ ∧
      (p.a₂ + (-(p.a₂ - σ)) * Real.exp (-β * (t - t₀))) / p.c₂ ≤ v x t ∧
      v x t ≤ (p.a₂ + ε * Real.exp (-β * (t - t₀))) / p.c₂ := by
  have ha₁ := p.ha₁; have ha₂ := p.ha₂; have hb₁ := p.hb₁; have hc₂ := p.hc₂
  have hq_pos : 0 < q := lt_of_lt_of_le hβ hβ_le_q
  have ha₂_sub_σ : 0 < p.a₂ - σ := sub_pos.mpr hσ_lt_a₂
  let uBar₀ : ℝ → ℝ := fun t ↦ (0 + (p.a₁ + ε) * Real.exp (-β * (t - t₀))) / p.b₁
  let uUnder₀ : ℝ → ℝ := fun t ↦ (0 + σ * Real.exp (-q * (t - t₀))) / p.b₁
  let uBar₁ : ℝ → ℝ := fun t ↦ (p.a₂ + ε * Real.exp (-β * (t - t₀))) / p.c₂
  let uUnder₁ : ℝ → ℝ := fun t ↦ (p.a₂ + (-(p.a₂ - σ)) * Real.exp (-β * (t - t₀))) / p.c₂
  let uBar₀' : ℝ → ℝ := fun t ↦ -β * (p.a₁ + ε) * Real.exp (-β * (t - t₀)) / p.b₁
  let uUnder₀' : ℝ → ℝ := fun t ↦ -q * σ * Real.exp (-q * (t - t₀)) / p.b₁
  let uBar₁' : ℝ → ℝ := fun t ↦ -β * ε * Real.exp (-β * (t - t₀)) / p.c₂
  let uUnder₁' : ℝ → ℝ := fun t ↦ -β * (-(p.a₂ - σ)) * Real.exp (-β * (t - t₀)) / p.c₂
  exact lvWholeSol_sandwiched_Ici D p hsol hnn ht₀
    (uBar₀ := uBar₀) (uBar₁ := uBar₁) (uUnder₀ := uUnder₀) (uUnder₁ := uUnder₁)
    (uBar₀' := uBar₀') (uBar₁' := uBar₁') (uUnder₀' := uUnder₀') (uUnder₁' := uUnder₁')
    (B₁ := (p.a₁ + ε) / p.b₁) (B₂ := (p.a₂ + ε) / p.c₂) (by positivity) (by positivity)
    (fun t ht ↦ by
      have hsub : 0 ≤ t - t₀ := sub_nonneg.mpr ht
      have hE1 : Real.exp (-β * (t - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hsub)
      have hEqE : Real.exp (-q * (t - t₀)) ≤ Real.exp (-β * (t - t₀)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ_le_q) hsub)
      have hEpos : 0 < Real.exp (-β * (t - t₀)) := Real.exp_pos _
      have hEqpos : 0 < Real.exp (-q * (t - t₀)) := Real.exp_pos _
      refine ⟨by dsimp only [uUnder₀]; positivity, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [uUnder₀, uBar₀]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_mul hσ_lt_a₁ hEqE hEqpos.le (by positivity)]) hb₁.le
      · dsimp only [uBar₀]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_of_le_one_right (by positivity : 0 ≤ p.a₁ + ε) hE1]) hb₁.le
      · dsimp only [uUnder₁]
        exact div_nonneg (by linarith [mul_le_of_le_one_right ha₂_sub_σ.le hE1]) hc₂.le
      · dsimp only [uUnder₁, uBar₁]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_nonneg ha₂_sub_σ.le hEpos.le, mul_nonneg hε.le hEpos.le]) hc₂.le
      · dsimp only [uBar₁]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_of_le_one_right hε.le hE1]) hc₂.le)
    (fun t ↦ ⟨hasDerivAt_div_const_add_mul_exp 0 (p.a₁ + ε) β t₀ p.b₁ t,
      hasDerivAt_div_const_add_mul_exp p.a₂ ε β t₀ p.c₂ t,
      hasDerivAt_div_const_add_mul_exp 0 σ q t₀ p.b₁ t,
      hasDerivAt_div_const_add_mul_exp p.a₂ (-(p.a₂ - σ)) β t₀ p.c₂ t⟩)
    ⟨by dsimp only [uBar₀']; fun_prop, by dsimp only [uBar₁']; fun_prop,
     by dsimp only [uUnder₀']; fun_prop, by dsimp only [uUnder₁']; fun_prop⟩
    (fun t ht ↦ by
      have hsub : 0 < t - t₀ := sub_pos.mpr ht
      have hE1 : Real.exp (-β * (t - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hsub.le)
      have hEq1 : Real.exp (-q * (t - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq_pos.le) hsub.le)
      exact case1_ode_ineq p hε hσ hβ hq_pos hσ_lt_a₂ hσ_c hβ_1 hβ_2 hβ_3 hq_def
        (Real.exp_pos _) hE1 (Real.exp_pos _) hEq1)
    (fun x ↦ by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hinit x
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [uUnder₀]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_add]
        exact (div_le_iff₀ hb₁).mpr (by linarith)
      · dsimp only [uBar₀]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_add]
        exact hi2
      · dsimp only [uUnder₁]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact (div_le_iff₀ hc₂).mpr (by linarith)
      · dsimp only [uBar₁]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact hi4)

/-- `Theorem 1.5(i)`: when `a₁ / a₂ < b₁ / b₂` and `a₁ / a₂ < c₁ / c₂`, species `u` is driven to
extinction and species `v` converges uniformly on `V` to `a₂ / c₂`. -/
theorem whole_case1_extinction_u {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : V, u₀ x ≠ 0) (hv₀_nt : ∃ x : V, v₀ x ≠ 0)
    (h1 : p.a₁ / p.a₂ < p.b₁ / p.b₂) (h2 : p.a₁ / p.a₂ < p.c₁ / p.c₂) :
    ∀ x : V, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂)) := by
  have hnn := lvWholeSol_nonneg D p hsol hu₀_nn hv₀_nn
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  have ha₁ := p.ha₁; have ha₂ := p.ha₂; have hb₁ := p.hb₁; have hb₂ := p.hb₂
  have hc₁ := p.hc₁; have hc₂ := p.hc₂
  have hab : p.a₁ * p.b₂ < p.b₁ * p.a₂ := (div_lt_div_iff₀ ha₂ hb₂).mp h1
  have hac : p.a₁ * p.c₂ < p.c₁ * p.a₂ := (div_lt_div_iff₀ ha₂ hc₂).mp h2
  have hc_gap : 0 < p.c₁ * p.a₂ / p.c₂ - p.a₁ := by
    rw [sub_pos, lt_div_iff₀ hc₂]; linarith
  have hb_gap : 0 < p.b₁ * p.a₂ / p.b₂ - p.a₁ := by
    rw [sub_pos, lt_div_iff₀ hb₂]; linarith
  let ε : ℝ := min ((p.c₁ * p.a₂ / p.c₂ - p.a₁) / 2) ((p.b₁ * p.a₂ / p.b₂ - p.a₁) / 2)
  have hε : 0 < ε := lt_min (half_pos hc_gap) (half_pos hb_gap)
  have hε_c : 0 < p.a₂ - p.c₂ / p.c₁ * (p.a₁ + ε) := by
    have hlt : p.a₁ + ε < p.c₁ * p.a₂ / p.c₂ := by
      dsimp only [ε]
      linarith [min_le_left ((p.c₁ * p.a₂ / p.c₂ - p.a₁) / 2)
        ((p.b₁ * p.a₂ / p.b₂ - p.a₁) / 2)]
    rw [lt_div_iff₀ hc₂] at hlt
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hc₁]; linarith
  have hε_b : 0 < p.a₂ - p.b₂ / p.b₁ * (p.a₁ + ε) := by
    have hlt : p.a₁ + ε < p.b₁ * p.a₂ / p.b₂ := by
      dsimp only [ε]
      linarith [min_le_right ((p.c₁ * p.a₂ / p.c₂ - p.a₁) / 2)
        ((p.b₁ * p.a₂ / p.b₂ - p.a₁) / 2)]
    rw [lt_div_iff₀ hb₂] at hlt
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hb₁]; linarith
  obtain ⟨t₁, _, ht₁⟩ :=
    eventually_lvWholeSol_lt_add D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt hε
  let t₀ : ℝ := max t₁ 1
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht₁_le : t₁ ≤ t₀ := le_max_left _ _
  have hpos := lvWholeSol_pos D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt
  let u_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ u x t₀)
  let v_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ v x t₀)
  have hu_min_pos : 0 < u_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ (hpos x t₀ ht₀_pos).1
  have hv_min_pos : 0 < v_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ (hpos x t₀ ht₀_pos).2
  let σ_bound : ℝ := min (p.a₂ - p.c₂ / p.c₁ * (p.a₁ + ε))
    (min (p.a₂ - p.b₂ / p.b₁ * (p.a₁ + ε)) (min (p.b₁ * u_min) (p.c₂ * v_min)))
  have hσ_bound : 0 < σ_bound :=
    lt_min hε_c (lt_min hε_b (lt_min (mul_pos hb₁ hu_min_pos) (mul_pos hc₂ hv_min_pos)))
  let σ : ℝ := σ_bound / 2
  have hσ_pos : 0 < σ := half_pos hσ_bound
  have hσ_lt : σ < σ_bound := half_lt_self hσ_bound
  have hσ_c : σ < p.a₂ - p.c₂ / p.c₁ * (p.a₁ + ε) := hσ_lt.trans_le (min_le_left _ _)
  have hσ_b : σ < p.a₂ - p.b₂ / p.b₁ * (p.a₁ + ε) :=
    hσ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_u : σ < p.b₁ * u_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_v : σ < p.c₂ * v_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hσ_lt_a₁ : σ < p.a₁ + ε := by
    have hu0 := (ht₁ x_any t₀ ht₁_le).1
    have hu_le : u_min ≤ u x_any t₀ := Finset.inf'_le _ (Finset.mem_univ x_any)
    have h1' : u x_any t₀ * p.b₁ < p.a₁ + ε := (lt_div_iff₀ hb₁).mp hu0
    nlinarith
  have hσ_lt_a₂ : σ < p.a₂ := by linarith [show 0 < p.b₂ / p.b₁ * (p.a₁ + ε) by positivity]
  have ha₂_sub_σ : 0 < p.a₂ - σ := sub_pos.mpr hσ_lt_a₂
  have hb_term_pos : 0 < p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε) := by linarith
  let β_bound : ℝ := min (p.c₁ / p.c₂ * σ + ε)
    (min (σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) / (p.a₂ - σ)) p.a₂)
  have hβ_bound : 0 < β_bound :=
    lt_min (by positivity) (lt_min (div_pos (mul_pos hσ_pos hb_term_pos) ha₂_sub_σ) ha₂)
  let β : ℝ := β_bound / 2
  have hβ_pos : 0 < β := half_pos hβ_bound
  have hβ_le : β ≤ β_bound := (half_lt_self hβ_bound).le
  have hβ_1 : β ≤ p.c₁ / p.c₂ * σ + ε := hβ_le.trans (min_le_left _ _)
  have hβ_2 : β * (p.a₂ - σ) ≤ σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) :=
    (le_div_iff₀ ha₂_sub_σ).mp (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hβ_3 : β ≤ p.a₂ := hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let q : ℝ := p.c₁ / p.c₂ * (p.a₂ + ε) + σ - p.a₁
  have hβ_le_q : β ≤ q := by
    have h1' : p.c₂ / p.c₁ * (p.a₁ + ε) < p.a₂ - σ := by linarith
    have h2' : p.a₁ + ε < p.c₁ / p.c₂ * (p.a₂ - σ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc₁] at h1'
      rw [div_mul_eq_mul_div, lt_div_iff₀ hc₂]; linarith
    have h3' : p.c₁ / p.c₂ * σ + ε < q := by
      dsimp only [q]
      have : p.c₁ / p.c₂ * (p.a₂ - σ) = p.c₁ / p.c₂ * p.a₂ - p.c₁ / p.c₂ * σ := by ring
      have : p.c₁ / p.c₂ * (p.a₂ + ε) = p.c₁ / p.c₂ * p.a₂ + p.c₁ / p.c₂ * ε := by ring
      have : 0 < p.c₁ / p.c₂ * ε := by positivity
      linarith
    exact hβ_1.trans h3'.le
  have hq_pos : 0 < q := lt_of_lt_of_le hβ_pos hβ_le_q
  have hsand := whole_case1_barrier_bound D p hsol hnn ht₀_pos.le hε hσ_pos hβ_pos
    hσ_lt_a₁.le hσ_lt_a₂ hσ_c hβ_1 hβ_2 hβ_3 hβ_le_q rfl
    (fun x ↦ ⟨hσ_u.le.trans (mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ x)) hb₁.le),
      (ht₁ x t₀ ht₁_le).1.le,
      hσ_v.le.trans (mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ x)) hc₂.le),
      (ht₁ x t₀ ht₁_le).2.le⟩)
  have hu_lim : Tendsto (fun t ↦ (0 + (p.a₁ + ε) * Real.exp (-β * (t - t₀))) / p.b₁)
      atTop (𝓝 0) := by
    simpa using tendsto_div_const_add_mul_exp_atTop 0 (p.a₁ + ε) hβ_pos t₀ p.b₁
  have hu_lim' : Tendsto (fun t ↦ (0 + σ * Real.exp (-q * (t - t₀))) / p.b₁)
      atTop (𝓝 0) := by
    simpa using tendsto_div_const_add_mul_exp_atTop 0 σ hq_pos t₀ p.b₁
  have hv_lim : Tendsto (fun t ↦ (p.a₂ + ε * Real.exp (-β * (t - t₀))) / p.c₂)
      atTop (𝓝 (p.a₂ / p.c₂)) :=
    tendsto_div_const_add_mul_exp_atTop p.a₂ ε hβ_pos t₀ p.c₂
  have hv_lim' : Tendsto (fun t ↦ (p.a₂ + (-(p.a₂ - σ)) * Real.exp (-β * (t - t₀))) / p.c₂)
      atTop (𝓝 (p.a₂ / p.c₂)) :=
    tendsto_div_const_add_mul_exp_atTop p.a₂ (-(p.a₂ - σ)) hβ_pos t₀ p.c₂
  intro x
  refine ⟨squeeze_const_of_bounds (fun t ht ↦ ⟨(hsand x t ht).1, (hsand x t ht).2.1⟩)
      hu_lim' hu_lim,
    squeeze_const_of_bounds (fun t ht ↦ ⟨(hsand x t ht).2.2.1, (hsand x t ht).2.2.2⟩)
      hv_lim' hv_lim⟩

/-- `Theorem 1.5(ii)`: when `b₁ / b₂ < a₁ / a₂` and `c₁ / c₂ < a₁ / a₂`, species `v` is driven to
extinction and species `u` converges uniformly on `V` to `a₁ / b₁`. -/
theorem whole_case2_extinction_v {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : V, u₀ x ≠ 0) (hv₀_nt : ∃ x : V, v₀ x ≠ 0)
    (h1 : p.b₁ / p.b₂ < p.a₁ / p.a₂) (h2 : p.c₁ / p.c₂ < p.a₁ / p.a₂) :
    ∀ x : V, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0) := by
  have h1' : (swapLVParams p).a₁ / (swapLVParams p).a₂ <
      (swapLVParams p).b₁ / (swapLVParams p).b₂ := by
    dsimp only [swapLVParams]
    rw [div_lt_div_iff₀ p.ha₁ p.hc₁]
    have := (div_lt_div_iff₀ p.hc₂ p.ha₂).mp h2
    linarith
  have h2' : (swapLVParams p).a₁ / (swapLVParams p).a₂ <
      (swapLVParams p).c₁ / (swapLVParams p).c₂ := by
    dsimp only [swapLVParams]
    rw [div_lt_div_iff₀ p.ha₁ p.hb₁]
    have := (div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1
    linarith
  have hres := whole_case1_extinction_u (swapWholeGraphData D) (swapLVParams p)
    (isLVWholeSol_swap hsol) hv₀_nn hu₀_nn hv₀_nt hu₀_nt h1' h2'
  intro x
  exact ⟨(hres x).2, (hres x).1⟩

end Exclusion

/-! ### Case (iii): Global Coexistence in Weak Competition (`Theorem 1.5(iii)`) -/

section Coexistence

private lemma case3_ode_ineq (p : LVParams) {ε σ q E : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (_hq : 0 < q)
    (hxi_pos : 0 < lvXi p) (heta_pos : 0 < lvEta p)
    (hdet : lvDet p ≠ 0)
    (hσ_xi : σ < p.b₁ * lvXi p) (hσ_eta : σ < p.c₂ * lvEta p)
    (h1_pos : 0 < p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε))
    (h2_pos : 0 < p.a₁ + ε - p.b₁ * lvXi p)
    (h3_pos : 0 < p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε))
    (h4_pos : 0 < p.a₂ + ε - p.c₂ * lvEta p)
    (hq_1 : q * (p.c₂ * lvEta p - σ) ≤ σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)))
    (hq_2 : q * (p.a₁ + ε - p.b₁ * lvXi p) ≤ p.b₁ * lvXi p * (p.c₁ / p.c₂ * σ + ε))
    (hq_3 : q * (p.b₁ * lvXi p - σ) ≤ σ * (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)))
    (hq_4 : q * (p.a₂ + ε - p.c₂ * lvEta p) ≤ p.c₂ * lvEta p * (p.b₂ / p.b₁ * σ + ε))
    (hE0 : 0 < E) (hE1 : E ≤ 1) :
    ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) *
      (p.a₁ - p.b₁ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
        p.c₁ * ((p.c₂ * lvEta p + (-(p.c₂ * lvEta p - σ)) * E) / p.c₂)) ≤
      -q * (p.a₁ + ε - p.b₁ * lvXi p) * E / p.b₁ ∧
    -q * (-(p.b₁ * lvXi p - σ)) * E / p.b₁ ≤
      ((p.b₁ * lvXi p + (-(p.b₁ * lvXi p - σ)) * E) / p.b₁) *
        (p.a₁ - p.b₁ * ((p.b₁ * lvXi p + (-(p.b₁ * lvXi p - σ)) * E) / p.b₁) -
          p.c₁ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂)) ∧
    ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂) *
      (p.a₂ - p.b₂ * ((p.b₁ * lvXi p + (-(p.b₁ * lvXi p - σ)) * E) / p.b₁) -
        p.c₂ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂)) ≤
      -q * (p.a₂ + ε - p.c₂ * lvEta p) * E / p.c₂ ∧
    -q * (-(p.c₂ * lvEta p - σ)) * E / p.c₂ ≤
      ((p.c₂ * lvEta p + (-(p.c₂ * lvEta p - σ)) * E) / p.c₂) *
        (p.a₂ - p.b₂ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
          p.c₂ * ((p.c₂ * lvEta p + (-(p.c₂ * lvEta p - σ)) * E) / p.c₂)) := by
  have hb₁ := p.hb₁; have hb₂ := p.hb₂; have hc₁ := p.hc₁; have hc₂ := p.hc₂
  obtain ⟨heq₁, heq₂⟩ := lv_xi_eta_eq p hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : p.a₁ - p.b₁ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
        p.c₁ * ((p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂) =
        -(p.c₁ / p.c₂ * σ + ε) * E := by
      have : p.a₁ - p.b₁ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
          p.c₁ * ((p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂) =
          (p.a₁ - p.b₁ * lvXi p - p.c₁ * lvEta p) * (1 - E) -
          (p.c₁ / p.c₂ * σ + ε) * E := by
        field_simp [hb₁.ne', hc₂.ne']; ring
      rw [this, heq₁]; ring
    have hge : lvXi p ≤ (p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁ := by
      rw [le_div_iff₀ hb₁]; linarith [mul_nonneg h2_pos.le hE0.le]
    have hnonpos : -(p.c₁ / p.c₂ * σ + ε) * E ≤ 0 := by
      have : 0 ≤ (p.c₁ / p.c₂ * σ + ε) * E := by positivity
      linarith
    calc (p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁ *
          (p.a₁ - p.b₁ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
            p.c₁ * ((p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂))
      _ = (p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁ *
          (-(p.c₁ / p.c₂ * σ + ε) * E) := by rw [hid]
      _ ≤ lvXi p * (-(p.c₁ / p.c₂ * σ + ε) * E) := mul_le_mul_of_nonpos_right hge hnonpos
      _ = -(p.b₁ * lvXi p * (p.c₁ / p.c₂ * σ + ε)) * E / p.b₁ := by
          field_simp [hb₁.ne']
      _ ≤ -(q * (p.a₁ + ε - p.b₁ * lvXi p)) * E / p.b₁ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_neg hq_2) hE0.le) hb₁.le
      _ = -q * (p.a₁ + ε - p.b₁ * lvXi p) * E / p.b₁ := by ring
  · have hid : p.a₁ - p.b₁ * ((p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁) -
        p.c₁ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂) =
        (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) * E := by
      have : p.a₁ - p.b₁ * ((p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁) -
          p.c₁ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂) =
          (p.a₁ - p.b₁ * lvXi p - p.c₁ * lvEta p) * (1 - E) +
          (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) * E := by
        field_simp [hb₁.ne', hc₂.ne']; ring
      rw [this, heq₁]; ring
    have hge : σ / p.b₁ ≤ (p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁ :=
      div_le_div_of_nonneg_right
        (by linarith [mul_le_of_le_one_right (sub_pos.mpr hσ_xi).le hE1]) hb₁.le
    calc -q * -(p.b₁ * lvXi p - σ) * E / p.b₁
      _ = (q * (p.b₁ * lvXi p - σ) / p.b₁) * E := by ring
      _ ≤ (σ * (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) / p.b₁) * E :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_3 hb₁.le) hE0.le
      _ = (σ / p.b₁) * ((p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) * E) := by ring
      _ ≤ (p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁ *
          ((p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) * E) :=
          mul_le_mul_of_nonneg_right hge (mul_nonneg h3_pos.le hE0.le)
      _ = (p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁ *
          (p.a₁ - p.b₁ * ((p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁) -
            p.c₁ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂)) := by rw [hid]
  · have hid : p.a₂ - p.b₂ * ((p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁) -
        p.c₂ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂) =
        -(p.b₂ / p.b₁ * σ + ε) * E := by
      have : p.a₂ - p.b₂ * ((p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁) -
          p.c₂ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂) =
          (p.a₂ - p.b₂ * lvXi p - p.c₂ * lvEta p) * (1 - E) -
          (p.b₂ / p.b₁ * σ + ε) * E := by
        field_simp [hb₁.ne', hc₂.ne']; ring
      rw [this, heq₂]; ring
    have hge : lvEta p ≤ (p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂ := by
      rw [le_div_iff₀ hc₂]; linarith [mul_nonneg h4_pos.le hE0.le]
    have hnonpos : -(p.b₂ / p.b₁ * σ + ε) * E ≤ 0 := by
      have : 0 ≤ (p.b₂ / p.b₁ * σ + ε) * E := by positivity
      linarith
    calc (p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂ *
          (p.a₂ - p.b₂ * ((p.b₁ * lvXi p + -(p.b₁ * lvXi p - σ) * E) / p.b₁) -
            p.c₂ * ((p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂))
      _ = (p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * E) / p.c₂ *
          (-(p.b₂ / p.b₁ * σ + ε) * E) := by rw [hid]
      _ ≤ lvEta p * (-(p.b₂ / p.b₁ * σ + ε) * E) := mul_le_mul_of_nonpos_right hge hnonpos
      _ = -(p.c₂ * lvEta p * (p.b₂ / p.b₁ * σ + ε)) * E / p.c₂ := by
          field_simp [hc₂.ne']
      _ ≤ -(q * (p.a₂ + ε - p.c₂ * lvEta p)) * E / p.c₂ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_neg hq_4) hE0.le) hc₂.le
      _ = -q * (p.a₂ + ε - p.c₂ * lvEta p) * E / p.c₂ := by ring
  · have hid : p.a₂ - p.b₂ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
        p.c₂ * ((p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂) =
        (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E := by
      have : p.a₂ - p.b₂ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
          p.c₂ * ((p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂) =
          (p.a₂ - p.b₂ * lvXi p - p.c₂ * lvEta p) * (1 - E) +
          (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E := by
        field_simp [hb₁.ne', hc₂.ne']; ring
      rw [this, heq₂]; ring
    have hge : σ / p.c₂ ≤ (p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂ :=
      div_le_div_of_nonneg_right
        (by linarith [mul_le_of_le_one_right (sub_pos.mpr hσ_eta).le hE1]) hc₂.le
    calc -q * -(p.c₂ * lvEta p - σ) * E / p.c₂
      _ = (q * (p.c₂ * lvEta p - σ) / p.c₂) * E := by ring
      _ ≤ (σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) / p.c₂) * E :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_1 hc₂.le) hE0.le
      _ = (σ / p.c₂) * ((p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E) := by ring
      _ ≤ (p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂ *
          ((p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) * E) :=
          mul_le_mul_of_nonneg_right hge (mul_nonneg h1_pos.le hE0.le)
      _ = (p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂ *
          (p.a₂ - p.b₂ * ((p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * E) / p.b₁) -
            p.c₂ * ((p.c₂ * lvEta p + -(p.c₂ * lvEta p - σ) * E) / p.c₂)) := by rw [hid]

private lemma whole_case3_barrier_bound {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hnn : ∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    {t₀ ε σ q : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 < ε) (hσ : 0 < σ) (hq : 0 < q)
    (hxi_pos : 0 < lvXi p) (heta_pos : 0 < lvEta p)
    (hdet : lvDet p ≠ 0)
    (hσ_xi : σ < p.b₁ * lvXi p) (hσ_eta : σ < p.c₂ * lvEta p)
    (h1_pos : 0 < p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε))
    (h2_pos : 0 < p.a₁ + ε - p.b₁ * lvXi p)
    (h3_pos : 0 < p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε))
    (h4_pos : 0 < p.a₂ + ε - p.c₂ * lvEta p)
    (hq_1 : q * (p.c₂ * lvEta p - σ) ≤ σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)))
    (hq_2 : q * (p.a₁ + ε - p.b₁ * lvXi p) ≤ p.b₁ * lvXi p * (p.c₁ / p.c₂ * σ + ε))
    (hq_3 : q * (p.b₁ * lvXi p - σ) ≤ σ * (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)))
    (hq_4 : q * (p.a₂ + ε - p.c₂ * lvEta p) ≤ p.c₂ * lvEta p * (p.b₂ / p.b₁ * σ + ε))
    (hinit : ∀ x : V,
      σ ≤ p.b₁ * u x t₀ ∧ u x t₀ ≤ (p.a₁ + ε) / p.b₁ ∧
      σ ≤ p.c₂ * v x t₀ ∧ v x t₀ ≤ (p.a₂ + ε) / p.c₂) :
    ∀ x : V, ∀ t ≥ t₀,
      (p.b₁ * lvXi p + (-(p.b₁ * lvXi p - σ)) * Real.exp (-q * (t - t₀))) / p.b₁ ≤ u x t ∧
      u x t ≤ (p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * Real.exp (-q * (t - t₀))) / p.b₁ ∧
      (p.c₂ * lvEta p + (-(p.c₂ * lvEta p - σ)) * Real.exp (-q * (t - t₀))) / p.c₂ ≤ v x t ∧
      v x t ≤ (p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * Real.exp (-q * (t - t₀))) / p.c₂ := by
  have ha₁ := p.ha₁; have ha₂ := p.ha₂; have hb₁ := p.hb₁; have hc₂ := p.hc₂
  let uBar₀ : ℝ → ℝ :=
    fun t ↦ (p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * Real.exp (-q * (t - t₀))) / p.b₁
  let uUnder₀ : ℝ → ℝ :=
    fun t ↦ (p.b₁ * lvXi p + (-(p.b₁ * lvXi p - σ)) * Real.exp (-q * (t - t₀))) / p.b₁
  let uBar₁ : ℝ → ℝ :=
    fun t ↦ (p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * Real.exp (-q * (t - t₀))) / p.c₂
  let uUnder₁ : ℝ → ℝ :=
    fun t ↦ (p.c₂ * lvEta p + (-(p.c₂ * lvEta p - σ)) * Real.exp (-q * (t - t₀))) / p.c₂
  let uBar₀' : ℝ → ℝ :=
    fun t ↦ -q * (p.a₁ + ε - p.b₁ * lvXi p) * Real.exp (-q * (t - t₀)) / p.b₁
  let uUnder₀' : ℝ → ℝ :=
    fun t ↦ -q * (-(p.b₁ * lvXi p - σ)) * Real.exp (-q * (t - t₀)) / p.b₁
  let uBar₁' : ℝ → ℝ :=
    fun t ↦ -q * (p.a₂ + ε - p.c₂ * lvEta p) * Real.exp (-q * (t - t₀)) / p.c₂
  let uUnder₁' : ℝ → ℝ :=
    fun t ↦ -q * (-(p.c₂ * lvEta p - σ)) * Real.exp (-q * (t - t₀)) / p.c₂
  exact lvWholeSol_sandwiched_Ici D p hsol hnn ht₀
    (uBar₀ := uBar₀) (uBar₁ := uBar₁) (uUnder₀ := uUnder₀) (uUnder₁ := uUnder₁)
    (uBar₀' := uBar₀') (uBar₁' := uBar₁') (uUnder₀' := uUnder₀') (uUnder₁' := uUnder₁')
    (B₁ := (p.a₁ + ε) / p.b₁) (B₂ := (p.a₂ + ε) / p.c₂) (by positivity) (by positivity)
    (fun t ht ↦ by
      have hsub : 0 ≤ t - t₀ := sub_nonneg.mpr ht
      have hE1 : Real.exp (-q * (t - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hsub)
      have hEpos : 0 < Real.exp (-q * (t - t₀)) := Real.exp_pos _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [uUnder₀]
        exact div_nonneg
          (by linarith [mul_le_of_le_one_right (sub_pos.mpr hσ_xi).le hE1]) hb₁.le
      · dsimp only [uUnder₀, uBar₀]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_nonneg (sub_pos.mpr hσ_xi).le hEpos.le,
            mul_nonneg h2_pos.le hEpos.le]) hb₁.le
      · dsimp only [uBar₀]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_of_le_one_right h2_pos.le hE1]) hb₁.le
      · dsimp only [uUnder₁]
        exact div_nonneg
          (by linarith [mul_le_of_le_one_right (sub_pos.mpr hσ_eta).le hE1]) hc₂.le
      · dsimp only [uUnder₁, uBar₁]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_nonneg (sub_pos.mpr hσ_eta).le hEpos.le,
            mul_nonneg h4_pos.le hEpos.le]) hc₂.le
      · dsimp only [uBar₁]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_of_le_one_right h4_pos.le hE1]) hc₂.le)
    (fun t ↦ ⟨hasDerivAt_div_const_add_mul_exp (p.b₁ * lvXi p) (p.a₁ + ε - p.b₁ * lvXi p)
        q t₀ p.b₁ t,
      hasDerivAt_div_const_add_mul_exp (p.c₂ * lvEta p) (p.a₂ + ε - p.c₂ * lvEta p)
        q t₀ p.c₂ t,
      hasDerivAt_div_const_add_mul_exp (p.b₁ * lvXi p) (-(p.b₁ * lvXi p - σ))
        q t₀ p.b₁ t,
      hasDerivAt_div_const_add_mul_exp (p.c₂ * lvEta p) (-(p.c₂ * lvEta p - σ))
        q t₀ p.c₂ t⟩)
    ⟨by dsimp only [uBar₀']; fun_prop, by dsimp only [uBar₁']; fun_prop,
     by dsimp only [uUnder₀']; fun_prop, by dsimp only [uUnder₁']; fun_prop⟩
    (fun t ht ↦ case3_ode_ineq p hε hσ hq hxi_pos heta_pos hdet hσ_xi hσ_eta
      h1_pos h2_pos h3_pos h4_pos hq_1 hq_2 hq_3 hq_4 (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le)
        (sub_nonneg.mpr ht.le))))
    (fun x ↦ by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hinit x
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [uUnder₀]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact (div_le_iff₀ hb₁).mpr (by linarith)
      · dsimp only [uBar₀]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        convert hi2 using 1; ring
      · dsimp only [uUnder₁]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact (div_le_iff₀ hc₂).mpr (by linarith)
      · dsimp only [uBar₁]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        convert hi4 using 1; ring)

/-- `Theorem 1.5(iii)`: in the weak competition regime `c₁ / c₂ < a₁ / a₂ < b₁ / b₂`, every
nontrivial nonnegative solution converges uniformly on `V` to `(ξ, η)`. -/
theorem whole_case3_coexistence {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : V, u₀ x ≠ 0) (hv₀_nt : ∃ x : V, v₀ x ≠ 0)
    (h1 : p.c₁ / p.c₂ < p.a₁ / p.a₂) (h2 : p.a₁ / p.a₂ < p.b₁ / p.b₂) :
    ∀ x : V, Tendsto (u x) atTop (𝓝 (lvXi p)) ∧ Tendsto (v x) atTop (𝓝 (lvEta p)) := by
  have hnn := lvWholeSol_nonneg D p hsol hu₀_nn hv₀_nn
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  have ha₁ := p.ha₁; have ha₂ := p.ha₂; have hb₁ := p.hb₁; have hb₂ := p.hb₂
  have hc₁ := p.hc₁; have hc₂ := p.hc₂
  have hca : p.c₁ * p.a₂ < p.a₁ * p.c₂ := (div_lt_div_iff₀ hc₂ ha₂).mp h1
  have hab : p.a₁ * p.b₂ < p.b₁ * p.a₂ := (div_lt_div_iff₀ ha₂ hb₂).mp h2
  have hcb : p.c₁ * p.b₂ < p.b₁ * p.c₂ := (div_lt_div_iff₀ hc₂ hb₂).mp (h1.trans h2)
  have hdet_pos : 0 < lvDet p := by rw [lvDet_def]; linarith
  have hxi_pos : 0 < lvXi p := div_pos (by linarith) hdet_pos
  have heta_pos : 0 < lvEta p := div_pos (by linarith) hdet_pos
  obtain ⟨heq₁, heq₂⟩ := lv_xi_eta_eq p hdet_pos.ne'
  have hb₁_xi_lt : p.b₁ * lvXi p < p.a₁ := by nlinarith
  have hc₂_eta_lt : p.c₂ * lvEta p < p.a₂ := by nlinarith
  have hc_gap : 0 < p.c₂ * p.a₁ / p.c₁ - p.a₂ := by
    rw [sub_pos, lt_div_iff₀ hc₁]; linarith
  have hb_gap : 0 < p.b₁ * p.a₂ / p.b₂ - p.a₁ := by
    rw [sub_pos, lt_div_iff₀ hb₂]; linarith
  let ε : ℝ := min ((p.c₂ * p.a₁ / p.c₁ - p.a₂) / 2) ((p.b₁ * p.a₂ / p.b₂ - p.a₁) / 2)
  have hε : 0 < ε := lt_min (half_pos hc_gap) (half_pos hb_gap)
  have hε_c : 0 < p.a₁ - p.c₁ / p.c₂ * (p.a₂ + ε) := by
    have hlt : p.a₂ + ε < p.c₂ * p.a₁ / p.c₁ := by
      dsimp only [ε]
      linarith [min_le_left ((p.c₂ * p.a₁ / p.c₁ - p.a₂) / 2)
        ((p.b₁ * p.a₂ / p.b₂ - p.a₁) / 2)]
    rw [lt_div_iff₀ hc₁] at hlt
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hc₂]; linarith
  have hε_b : 0 < p.a₂ - p.b₂ / p.b₁ * (p.a₁ + ε) := by
    have hlt : p.a₁ + ε < p.b₁ * p.a₂ / p.b₂ := by
      dsimp only [ε]
      linarith [min_le_right ((p.c₂ * p.a₁ / p.c₁ - p.a₂) / 2)
        ((p.b₁ * p.a₂ / p.b₂ - p.a₁) / 2)]
    rw [lt_div_iff₀ hb₂] at hlt
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hb₁]; linarith
  obtain ⟨t₁, _, ht₁⟩ :=
    eventually_lvWholeSol_lt_add D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt hε
  let t₀ : ℝ := max t₁ 1
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht₁_le : t₁ ≤ t₀ := le_max_left _ _
  have hpos := lvWholeSol_pos D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt
  let u_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ u x t₀)
  let v_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ v x t₀)
  have hu_min_pos : 0 < u_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ (hpos x t₀ ht₀_pos).1
  have hv_min_pos : 0 < v_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ (hpos x t₀ ht₀_pos).2
  let σ_bound : ℝ := min (p.b₁ * lvXi p) (min (p.c₂ * lvEta p)
    (min (p.c₂ * v_min) (min (p.a₂ - p.b₂ / p.b₁ * (p.a₁ + ε))
      (min (p.a₁ - p.c₁ / p.c₂ * (p.a₂ + ε)) (p.b₁ * u_min)))))
  have hσ_bound : 0 < σ_bound := lt_min (mul_pos hb₁ hxi_pos) (lt_min (mul_pos hc₂ heta_pos)
    (lt_min (mul_pos hc₂ hv_min_pos) (lt_min hε_b (lt_min hε_c (mul_pos hb₁ hu_min_pos)))))
  let σ : ℝ := σ_bound / 2
  have hσ_pos : 0 < σ := half_pos hσ_bound
  have hσ_lt : σ < σ_bound := half_lt_self hσ_bound
  have hσ_xi : σ < p.b₁ * lvXi p := hσ_lt.trans_le (min_le_left _ _)
  have hσ_eta : σ < p.c₂ * lvEta p := hσ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_v : σ < p.c₂ * v_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_b : σ < p.a₂ - p.b₂ / p.b₁ * (p.a₁ + ε) := hσ_lt.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hσ_c : σ < p.a₁ - p.c₁ / p.c₂ * (p.a₂ + ε) := hσ_lt.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hσ_u : σ < p.b₁ * u_min := hσ_lt.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have h1_pos : 0 < p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε) := by linarith
  have h2_pos : 0 < p.a₁ + ε - p.b₁ * lvXi p := by linarith
  have h3_pos : 0 < p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε) := by linarith
  have h4_pos : 0 < p.a₂ + ε - p.c₂ * lvEta p := by linarith
  have hd1_pos : 0 < p.c₂ * lvEta p - σ := sub_pos.mpr hσ_eta
  have hd3_pos : 0 < p.b₁ * lvXi p - σ := sub_pos.mpr hσ_xi
  let q₁ : ℝ := σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) / (p.c₂ * lvEta p - σ)
  let q₂ : ℝ := p.b₁ * lvXi p * (p.c₁ / p.c₂ * σ + ε) / (p.a₁ + ε - p.b₁ * lvXi p)
  let q₃ : ℝ := σ * (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) / (p.b₁ * lvXi p - σ)
  let q₄ : ℝ := p.c₂ * lvEta p * (p.b₂ / p.b₁ * σ + ε) / (p.a₂ + ε - p.c₂ * lvEta p)
  have hq₁_pos : 0 < q₁ := div_pos (mul_pos hσ_pos h1_pos) hd1_pos
  have hq₂_pos : 0 < q₂ := div_pos (mul_pos (mul_pos hb₁ hxi_pos) (by positivity)) h2_pos
  have hq₃_pos : 0 < q₃ := div_pos (mul_pos hσ_pos h3_pos) hd3_pos
  have hq₄_pos : 0 < q₄ := div_pos (mul_pos (mul_pos hc₂ heta_pos) (by positivity)) h4_pos
  let q_bound : ℝ := min q₁ (min q₂ (min q₃ q₄))
  have hq_bound : 0 < q_bound := lt_min hq₁_pos (lt_min hq₂_pos (lt_min hq₃_pos hq₄_pos))
  let q : ℝ := q_bound / 2
  have hq_pos : 0 < q := half_pos hq_bound
  have hq_le : q ≤ q_bound := (half_lt_self hq_bound).le
  have hq_1 : q * (p.c₂ * lvEta p - σ) ≤ σ * (p.a₂ - σ - p.b₂ / p.b₁ * (p.a₁ + ε)) :=
    (le_div_iff₀ hd1_pos).mp (hq_le.trans (min_le_left _ _))
  have hq_2 : q * (p.a₁ + ε - p.b₁ * lvXi p) ≤ p.b₁ * lvXi p * (p.c₁ / p.c₂ * σ + ε) :=
    (le_div_iff₀ h2_pos).mp (hq_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq_3 : q * (p.b₁ * lvXi p - σ) ≤ σ * (p.a₁ - σ - p.c₁ / p.c₂ * (p.a₂ + ε)) :=
    (le_div_iff₀ hd3_pos).mp (hq_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hq_4 : q * (p.a₂ + ε - p.c₂ * lvEta p) ≤ p.c₂ * lvEta p * (p.b₂ / p.b₁ * σ + ε) :=
    (le_div_iff₀ h4_pos).mp (hq_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hsand := whole_case3_barrier_bound D p hsol hnn ht₀_pos.le hε hσ_pos hq_pos
    hxi_pos heta_pos hdet_pos.ne' hσ_xi hσ_eta h1_pos h2_pos h3_pos h4_pos hq_1 hq_2 hq_3 hq_4
    (fun x ↦ ⟨hσ_u.le.trans (mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ x)) hb₁.le),
      (ht₁ x t₀ ht₁_le).1.le,
      hσ_v.le.trans (mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ x)) hc₂.le),
      (ht₁ x t₀ ht₁_le).2.le⟩)
  have hu_lim : Tendsto
      (fun t ↦ (p.b₁ * lvXi p + (p.a₁ + ε - p.b₁ * lvXi p) * Real.exp (-q * (t - t₀))) / p.b₁)
      atTop (𝓝 (lvXi p)) := by
    have := tendsto_div_const_add_mul_exp_atTop (p.b₁ * lvXi p)
      (p.a₁ + ε - p.b₁ * lvXi p) hq_pos t₀ p.b₁
    simpa [mul_div_cancel_left₀ _ hb₁.ne'] using this
  have hu_lim' : Tendsto
      (fun t ↦ (p.b₁ * lvXi p + (-(p.b₁ * lvXi p - σ)) * Real.exp (-q * (t - t₀))) / p.b₁)
      atTop (𝓝 (lvXi p)) := by
    have := tendsto_div_const_add_mul_exp_atTop (p.b₁ * lvXi p)
      (-(p.b₁ * lvXi p - σ)) hq_pos t₀ p.b₁
    simpa [mul_div_cancel_left₀ _ hb₁.ne'] using this
  have hv_lim : Tendsto
      (fun t ↦ (p.c₂ * lvEta p + (p.a₂ + ε - p.c₂ * lvEta p) * Real.exp (-q * (t - t₀))) / p.c₂)
      atTop (𝓝 (lvEta p)) := by
    have := tendsto_div_const_add_mul_exp_atTop (p.c₂ * lvEta p)
      (p.a₂ + ε - p.c₂ * lvEta p) hq_pos t₀ p.c₂
    simpa [mul_div_cancel_left₀ _ hc₂.ne'] using this
  have hv_lim' : Tendsto
      (fun t ↦ (p.c₂ * lvEta p + (-(p.c₂ * lvEta p - σ)) * Real.exp (-q * (t - t₀))) / p.c₂)
      atTop (𝓝 (lvEta p)) := by
    have := tendsto_div_const_add_mul_exp_atTop (p.c₂ * lvEta p)
      (-(p.c₂ * lvEta p - σ)) hq_pos t₀ p.c₂
    simpa [mul_div_cancel_left₀ _ hc₂.ne'] using this
  intro x
  refine ⟨squeeze_const_of_bounds (fun t ht ↦ ⟨(hsand x t ht).1, (hsand x t ht).2.1⟩)
      hu_lim' hu_lim,
    squeeze_const_of_bounds (fun t ht ↦ ⟨(hsand x t ht).2.2.1, (hsand x t ht).2.2.2⟩)
      hv_lim' hv_lim⟩

end Coexistence

/-! ### Case (iv): Bistability in Strong Competition (`Theorem 1.5(iv)`) -/

section Bistability

private lemma affine_convex_min {a b s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min a b ≤ (1 - s) * a + s * b := by
  have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have ha : min a b ≤ a := min_le_left _ _
  have hb : min a b ≤ b := min_le_right _ _
  calc min a b = (1 - s) * min a b + s * min a b := by ring
    _ ≤ (1 - s) * a + s * b :=
        add_le_add (mul_le_mul_of_nonneg_left ha h1) (mul_le_mul_of_nonneg_left hb hs0)

private lemma affine_convex_max {a b s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * a + s * b ≤ max a b := by
  have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have ha : a ≤ max a b := le_max_left _ _
  have hb : b ≤ max a b := le_max_right _ _
  calc (1 - s) * a + s * b ≤ (1 - s) * max a b + s * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left ha h1) (mul_le_mul_of_nonneg_left hb hs0)
    _ = max a b := by ring

private lemma whole_bistability_barrier_bound {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hnn : ∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    {ξ₁ η₁ ξ₂ η₂ : ℝ} (hξ₁_pos : 0 < ξ₁) (hη₁_pos : 0 < η₁)
    (hξ₂_pos : 0 < ξ₂) (hη₂_pos : 0 < η₂)
    (hξ₁_ab : ξ₁ ≤ p.a₁ / p.b₁) (hξ₂_ab : ξ₂ ≤ p.a₁ / p.b₁)
    (hη₂_η₁ : η₂ ≤ η₁)
    (hL₁_P : 0 < p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁)
    (hL₁_Q : 0 < p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂)
    (hL₂_P : 0 < p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂)
    (hL₂_Q : 0 < p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂)
    (hinit_box : ∀ x : V, ξ₁ ≤ u₀ x ∧ u₀ x ≤ p.a₁ / p.b₁ ∧ 0 ≤ v₀ x ∧ v₀ x ≤ η₁) :
    ∃ r > 0, ∀ x : V, ∀ t ≥ 0,
      (ξ₂ + (ξ₁ - ξ₂) * Real.exp (-r * (t - 0))) / 1 ≤ u x t ∧
      u x t ≤ p.a₁ / p.b₁ ∧
      0 ≤ v x t ∧
      v x t ≤ (η₂ + (η₁ - η₂) * Real.exp (-r * (t - 0))) / 1 := by
  let δ : ℝ := min (min ξ₂ ξ₁ * min (p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂)
    (p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁))
    (η₂ * min (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂) (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂))
  have hδ_pos : 0 < δ := lt_min
    (mul_pos (lt_min hξ₂_pos hξ₁_pos) (lt_min hL₁_Q hL₁_P))
    (mul_pos hη₂_pos (lt_min hL₂_Q hL₂_P))
  let r : ℝ := δ / (|ξ₁ - ξ₂| + |η₁ - η₂| + 1)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hr_ξ : r * |ξ₁ - ξ₂| ≤ δ := by
    dsimp only [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (ξ₁ - ξ₂), abs_nonneg (η₁ - η₂)]
  have hr_η : r * |η₁ - η₂| ≤ δ := by
    dsimp only [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (ξ₁ - ξ₂), abs_nonneg (η₁ - η₂)]
  let uBar₀ : ℝ → ℝ := fun _ ↦ p.a₁ / p.b₁
  let uUnder₀ : ℝ → ℝ := fun t ↦ (ξ₂ + (ξ₁ - ξ₂) * Real.exp (-r * (t - 0))) / 1
  let uBar₁ : ℝ → ℝ := fun t ↦ (η₂ + (η₁ - η₂) * Real.exp (-r * (t - 0))) / 1
  let uUnder₁ : ℝ → ℝ := fun _ ↦ 0
  let uBar₀' : ℝ → ℝ := fun _ ↦ 0
  let uUnder₀' : ℝ → ℝ := fun t ↦ -r * (ξ₁ - ξ₂) * Real.exp (-r * (t - 0)) / 1
  let uBar₁' : ℝ → ℝ := fun t ↦ -r * (η₁ - η₂) * Real.exp (-r * (t - 0)) / 1
  let uUnder₁' : ℝ → ℝ := fun _ ↦ 0
  refine ⟨r, hr_pos, lvWholeSol_sandwiched_Ici D p hsol hnn le_rfl
    (uBar₀ := uBar₀) (uBar₁ := uBar₁) (uUnder₀ := uUnder₀) (uUnder₁ := uUnder₁)
    (uBar₀' := uBar₀') (uBar₁' := uBar₁') (uUnder₀' := uUnder₀') (uUnder₁' := uUnder₁')
    (B₁ := p.a₁ / p.b₁) (B₂ := η₁) (div_nonneg p.ha₁.le p.hb₁.le) hη₁_pos.le
    (fun t ht ↦ by
      have hsub : 0 ≤ t - 0 := by linarith
      have hs0 : 0 ≤ Real.exp (-r * (t - 0)) := (Real.exp_pos _).le
      have hs1 : Real.exp (-r * (t - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr_pos.le) hsub)
      set s := Real.exp (-r * (t - 0))
      have hxs : ξ₂ + (ξ₁ - ξ₂) * s = (1 - s) * ξ₂ + s * ξ₁ := by ring
      have hys : η₂ + (η₁ - η₂) * s = (1 - s) * η₂ + s * η₁ := by ring
      refine ⟨?_, ?_, le_rfl, le_rfl, ?_, ?_⟩
      · dsimp only [uUnder₀]; rw [div_one, hxs]
        exact (le_min hξ₂_pos.le hξ₁_pos.le).trans (affine_convex_min hs0 hs1)
      · dsimp only [uUnder₀, uBar₀]; rw [div_one, hxs]
        exact (affine_convex_max hs0 hs1).trans (max_le hξ₂_ab hξ₁_ab)
      · dsimp only [uBar₁]; rw [div_one, hys]
        exact (le_min hη₂_pos.le hη₁_pos.le).trans (affine_convex_min hs0 hs1)
      · dsimp only [uBar₁]; rw [div_one, hys]
        exact (affine_convex_max hs0 hs1).trans (max_le hη₂_η₁ le_rfl))
    (fun t ↦ ⟨hasDerivAt_const t (p.a₁ / p.b₁),
      hasDerivAt_div_const_add_mul_exp η₂ (η₁ - η₂) r 0 1 t,
      hasDerivAt_div_const_add_mul_exp ξ₂ (ξ₁ - ξ₂) r 0 1 t,
      hasDerivAt_const t 0⟩)
    ⟨continuous_const, by dsimp only [uBar₁']; fun_prop,
     by dsimp only [uUnder₀']; fun_prop, continuous_const⟩
    (fun t ht ↦ by
      have hsub : 0 ≤ t - 0 := by linarith
      have hs0 : 0 ≤ Real.exp (-r * (t - 0)) := (Real.exp_pos _).le
      have hs1 : Real.exp (-r * (t - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr_pos.le) hsub)
      set s := Real.exp (-r * (t - 0))
      have hxs : ξ₂ + (ξ₁ - ξ₂) * s = (1 - s) * ξ₂ + s * ξ₁ := by ring
      have hys : η₂ + (η₁ - η₂) * s = (1 - s) * η₂ + s * η₁ := by ring
      have hx_lo : min ξ₂ ξ₁ ≤ (1 - s) * ξ₂ + s * ξ₁ := affine_convex_min hs0 hs1
      have hy_lo : min η₂ η₁ ≤ (1 - s) * η₂ + s * η₁ := affine_convex_min hs0 hs1
      have hL₁_s : min (p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂) (p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁) ≤
          p.a₁ - p.b₁ * ((1 - s) * ξ₂ + s * ξ₁) - p.c₁ * ((1 - s) * η₂ + s * η₁) := by
        have hid : p.a₁ - p.b₁ * ((1 - s) * ξ₂ + s * ξ₁) - p.c₁ * ((1 - s) * η₂ + s * η₁) =
            (1 - s) * (p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂) +
            s * (p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁) := by ring
        rw [hid]; exact affine_convex_min hs0 hs1
      have hL₂_s : min (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂) (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂) ≤
          p.b₂ * ((1 - s) * ξ₂ + s * ξ₁) + p.c₂ * ((1 - s) * η₂ + s * η₁) - p.a₂ := by
        have hid : p.b₂ * ((1 - s) * ξ₂ + s * ξ₁) + p.c₂ * ((1 - s) * η₂ + s * η₁) - p.a₂ =
            (1 - s) * (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂) +
            s * (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂) := by ring
        rw [hid]; exact affine_convex_min hs0 hs1
      have hf₁_ge : δ ≤ ((1 - s) * ξ₂ + s * ξ₁) *
          (p.a₁ - p.b₁ * ((1 - s) * ξ₂ + s * ξ₁) - p.c₁ * ((1 - s) * η₂ + s * η₁)) :=
        (min_le_left _ _).trans (mul_le_mul hx_lo hL₁_s
          (le_min hL₁_Q.le hL₁_P.le) ((le_min hξ₂_pos.le hξ₁_pos.le).trans hx_lo))
      have hf₂_le : ((1 - s) * η₂ + s * η₁) *
          (p.a₂ - p.b₂ * ((1 - s) * ξ₂ + s * ξ₁) - p.c₂ * ((1 - s) * η₂ + s * η₁)) ≤ -δ := by
        have hy_ge : η₂ ≤ (1 - s) * η₂ + s * η₁ := by rwa [min_eq_left hη₂_η₁] at hy_lo
        have hmul := mul_le_mul hy_ge hL₂_s (le_min hL₂_Q.le hL₂_P.le) (hη₂_pos.le.trans hy_ge)
        have h2' : δ ≤ η₂ * min (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂)
            (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂) := min_le_right _ _
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [uBar₀, uUnder₁, uBar₀']
        have : p.a₁ - p.b₁ * (p.a₁ / p.b₁) - p.c₁ * 0 = 0 := by
          field_simp [p.hb₁.ne']; ring
        rw [this, mul_zero]
      · dsimp only [uUnder₀, uBar₁, uUnder₀']
        rw [div_one, div_one, div_one, hxs, hys]
        have hder : -r * (ξ₁ - ξ₂) * s ≤ δ := by
          have h1 : -r * (ξ₁ - ξ₂) ≤ r * |ξ₁ - ξ₂| := by
            have := neg_le_abs (ξ₁ - ξ₂)
            nlinarith
          nlinarith
        exact hder.trans hf₁_ge
      · dsimp only [uBar₁, uUnder₀, uBar₁']
        rw [div_one, div_one, div_one, hxs, hys]
        have hder : -δ ≤ -r * (η₁ - η₂) * s := by
          have h1 : -(r * |η₁ - η₂|) ≤ -r * (η₁ - η₂) := by
            have := le_abs_self (η₁ - η₂)
            nlinarith
          nlinarith
        exact hf₂_le.trans hder
      · dsimp only [uUnder₁, uBar₀, uUnder₁']; ring_nf; exact le_rfl)
    (fun y ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hinit_box y
      rw [(hsol.2.2.2 y).1, (hsol.2.2.2 y).2]
      refine ⟨?_, h2, h3, ?_⟩
      · dsimp only [uUnder₀]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, div_one]
        linarith
      · dsimp only [uBar₁]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, div_one]
        linarith)⟩

private lemma whole_case4_bistability_branch1 {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hnn : ∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    (h1 : p.b₁ / p.b₂ < p.a₁ / p.a₂) (h2 : p.a₁ / p.a₂ < p.c₁ / p.c₂)
    (hu₀_box : ∀ x : V, lvXi p < u₀ x ∧ u₀ x < p.a₁ / p.b₁)
    (hv₀_box : ∀ x : V, 0 < v₀ x ∧ v₀ x < lvEta p) :
    ∀ x : V, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0) := by
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  have ha₁ := p.ha₁; have ha₂ := p.ha₂; have hb₁ := p.hb₁; have hb₂ := p.hb₂
  have hc₁ := p.hc₁; have hc₂ := p.hc₂
  have hba : p.b₁ * p.a₂ < p.a₁ * p.b₂ := (div_lt_div_iff₀ hb₂ ha₂).mp h1
  have hac : p.a₁ * p.c₂ < p.c₁ * p.a₂ := (div_lt_div_iff₀ ha₂ hc₂).mp h2
  have hbc : p.b₁ * p.c₂ < p.b₂ * p.c₁ := by
    have := (div_lt_div_iff₀ hb₂ hc₂).mp (h1.trans h2); linarith
  have hdet_neg : lvDet p < 0 := by rw [lvDet_def]; linarith
  have hxi_pos : 0 < lvXi p := div_pos_of_neg_of_neg (by linarith) hdet_neg
  have heta_pos : 0 < lvEta p := div_pos_of_neg_of_neg (by linarith) hdet_neg
  obtain ⟨heq₁, heq₂⟩ := lv_xi_eta_eq p hdet_neg.ne
  have hxi_lt : lvXi p < p.a₁ / p.b₁ := by rw [lt_div_iff₀ hb₁]; nlinarith
  let u₀_min : ℝ := Finset.univ.inf' Finset.univ_nonempty u₀
  let v₀_max : ℝ := Finset.univ.sup' Finset.univ_nonempty v₀
  have hu₀_min_gt : lvXi p < u₀_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ (hu₀_box x).1
  have hv₀_max_lt : v₀_max < lvEta p :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun x _ ↦ (hv₀_box x).2
  have hv₀_max_pos : 0 < v₀_max :=
    (hv₀_box x_any).1.trans_le (Finset.le_sup' v₀ (Finset.mem_univ x_any))
  have hη_lower : (p.a₂ - p.b₂ * u₀_min) / p.c₂ < lvEta p := by
    rw [div_lt_iff₀ hc₂]; nlinarith
  let η₁ : ℝ := max ((v₀_max + lvEta p) / 2) (((p.a₂ - p.b₂ * u₀_min) / p.c₂ + lvEta p) / 2)
  have hη₁_gt_v : v₀_max ≤ η₁ := le_trans (by linarith) (le_max_left _ _)
  have hη₁_pos : 0 < η₁ := hv₀_max_pos.trans_le hη₁_gt_v
  have hη₁_lt : η₁ < lvEta p := max_lt (by linarith) (by linarith)
  have hη₁_u : (p.a₂ - p.c₂ * η₁) / p.b₂ < u₀_min := by
    have hlt : (p.a₂ - p.b₂ * u₀_min) / p.c₂ < η₁ :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hc₂] at hlt
    rw [div_lt_iff₀ hb₂]; linarith
  have hR₁_gap : ∀ y : ℝ, y < lvEta p →
      (p.a₂ - p.c₂ * y) / p.b₂ < (p.a₁ - p.c₁ * y) / p.b₁ := by
    intro y hy
    rw [div_lt_div_iff₀ hb₂ hb₁]
    have hdet_ne : p.b₁ * p.c₂ - p.b₂ * p.c₁ ≠ 0 := hdet_neg.ne
    have hdiv : (p.a₂ * p.b₁ - p.a₁ * p.b₂) / (p.b₁ * p.c₂ - p.b₂ * p.c₁) *
        (p.b₁ * p.c₂ - p.b₂ * p.c₁) = p.a₂ * p.b₁ - p.a₁ * p.b₂ :=
      div_mul_cancel₀ _ hdet_ne
    have hid : (p.a₁ - p.c₁ * y) * p.b₂ - (p.a₂ - p.c₂ * y) * p.b₁ =
        (-lvDet p) * (lvEta p - y) := by
      rw [lvEta_def, lvDet_def]
      calc (p.a₁ - p.c₁ * y) * p.b₂ - (p.a₂ - p.c₂ * y) * p.b₁
        _ = -((p.a₂ * p.b₁ - p.a₁ * p.b₂) - y * (p.b₁ * p.c₂ - p.b₂ * p.c₁)) := by ring
        _ = -((p.a₂ * p.b₁ - p.a₁ * p.b₂) / (p.b₁ * p.c₂ - p.b₂ * p.c₁) *
              (p.b₁ * p.c₂ - p.b₂ * p.c₁) - y * (p.b₁ * p.c₂ - p.b₂ * p.c₁)) := by rw [hdiv]
        _ = -(p.b₁ * p.c₂ - p.b₂ * p.c₁) *
              ((p.a₂ * p.b₁ - p.a₁ * p.b₂) / (p.b₁ * p.c₂ - p.b₂ * p.c₁) - y) := by ring
    have : 0 < (-lvDet p) * (lvEta p - y) := mul_pos (neg_pos.mpr hdet_neg) (sub_pos.mpr hy)
    linarith
  have hη₁_gap := hR₁_gap η₁ hη₁_lt
  let ξ₁ : ℝ := ((p.a₂ - p.c₂ * η₁) / p.b₂ + min u₀_min ((p.a₁ - p.c₁ * η₁) / p.b₁)) / 2
  have hξ₁_lo : (p.a₂ - p.c₂ * η₁) / p.b₂ < ξ₁ := by
    have : (p.a₂ - p.c₂ * η₁) / p.b₂ < min u₀_min ((p.a₁ - p.c₁ * η₁) / p.b₁) :=
      lt_min hη₁_u hη₁_gap
    dsimp only [ξ₁]; linarith
  have hξ₁_le_u : ξ₁ ≤ u₀_min := by
    have : min u₀_min ((p.a₁ - p.c₁ * η₁) / p.b₁) ≤ u₀_min := min_le_left _ _
    dsimp only [ξ₁]; linarith
  have hξ₁_hi : ξ₁ < (p.a₁ - p.c₁ * η₁) / p.b₁ := by
    have : min u₀_min ((p.a₁ - p.c₁ * η₁) / p.b₁) ≤ (p.a₁ - p.c₁ * η₁) / p.b₁ := min_le_right _ _
    dsimp only [ξ₁]; linarith
  have hξ₁_pos : 0 < ξ₁ := by
    have h0 : 0 < (p.a₂ - p.c₂ * η₁) / p.b₂ := by rw [lt_div_iff₀ hb₂]; nlinarith
    exact h0.trans hξ₁_lo
  have hξ₁_ab : ξ₁ ≤ p.a₁ / p.b₁ := hξ₁_hi.le.trans
    (div_le_div_of_nonneg_right (by nlinarith) hb₁.le)
  have hL₁_P : 0 < p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁ := by
    have := (lt_div_iff₀ hb₁).mp hξ₁_hi; linarith
  have hL₂_P : 0 < p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂ := by
    have := (div_lt_iff₀ hb₂).mp hξ₁_lo; linarith
  have h_tendsto : ∀ ε' > 0, ∀ x : V,
      ∃ N : ℝ, ∀ t ≥ N, |u x t - p.a₁ / p.b₁| < ε' ∧ |v x t - 0| < ε' := by
    intro ε' hε' x
    let η₂_bound : ℝ := min ε' (min η₁ (min (p.b₁ * ε' / p.c₁) ((p.a₁ - p.b₁ * lvXi p) / p.c₁)))
    have hη₂_bound : 0 < η₂_bound := lt_min hε' (lt_min hη₁_pos
      (lt_min (div_pos (mul_pos hb₁ hε') hc₁) (div_pos (by nlinarith) hc₁)))
    let η₂ : ℝ := η₂_bound / 2
    have hη₂_pos : 0 < η₂ := half_pos hη₂_bound
    have hη₂_lt : η₂ < η₂_bound := half_lt_self hη₂_bound
    have hη₂_ε' : η₂ < ε' := hη₂_lt.trans_le (min_le_left _ _)
    have hη₂_η₁ : η₂ < η₁ := hη₂_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hη₂_c1 : η₂ < p.b₁ * ε' / p.c₁ :=
      hη₂_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hη₂_xi : η₂ < (p.a₁ - p.b₁ * lvXi p) / p.c₁ :=
      hη₂_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hη₂_gap := hR₁_gap η₂ (hη₂_η₁.trans hη₁_lt)
    have hQ_lo1 : p.a₁ / p.b₁ - ε' < (p.a₁ - p.c₁ * η₂) / p.b₁ := by
      have h1' : η₂ * p.c₁ < p.b₁ * ε' := (lt_div_iff₀ hc₁).mp hη₂_c1
      rw [lt_div_iff₀ hb₁]
      have hmul : (p.a₁ / p.b₁ - ε') * p.b₁ = p.a₁ - ε' * p.b₁ := by
        rw [sub_mul, div_mul_cancel₀ _ hb₁.ne']
      linarith
    have hQ_lo2 : lvXi p < (p.a₁ - p.c₁ * η₂) / p.b₁ := by
      have h1' : η₂ * p.c₁ < p.a₁ - p.b₁ * lvXi p := (lt_div_iff₀ hc₁).mp hη₂_xi
      rw [lt_div_iff₀ hb₁]; linarith
    let lo_Q : ℝ := max (p.a₁ / p.b₁ - ε') (max (lvXi p) ((p.a₂ - p.c₂ * η₂) / p.b₂))
    have hlo_Q : lo_Q < (p.a₁ - p.c₁ * η₂) / p.b₁ :=
      max_lt hQ_lo1 (max_lt hQ_lo2 hη₂_gap)
    let ξ₂ : ℝ := (lo_Q + (p.a₁ - p.c₁ * η₂) / p.b₁) / 2
    have hξ₂_gt_lo : lo_Q < ξ₂ := by dsimp only [ξ₂]; linarith
    have hξ₂_hi : ξ₂ < (p.a₁ - p.c₁ * η₂) / p.b₁ := by dsimp only [ξ₂]; linarith
    have hξ₂_ε' : p.a₁ / p.b₁ - ε' < ξ₂ :=
      (le_max_left _ _).trans_lt hξ₂_gt_lo
    have hξ₂_xi : lvXi p < ξ₂ :=
      ((le_max_right _ _).trans' (le_max_left _ _)).trans_lt hξ₂_gt_lo
    have hξ₂_lo : (p.a₂ - p.c₂ * η₂) / p.b₂ < ξ₂ :=
      ((le_max_right _ _).trans' (le_max_right _ _)).trans_lt hξ₂_gt_lo
    have hξ₂_pos : 0 < ξ₂ := hxi_pos.trans hξ₂_xi
    have hξ₂_ab : ξ₂ ≤ p.a₁ / p.b₁ := hξ₂_hi.le.trans
      (div_le_div_of_nonneg_right (by nlinarith) hb₁.le)
    have hL₁_Q : 0 < p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂ := by
      have := (lt_div_iff₀ hb₁).mp hξ₂_hi; linarith
    have hL₂_Q : 0 < p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂ := by
      have := (div_lt_iff₀ hb₂).mp hξ₂_lo; linarith
    obtain ⟨r, hr_pos, hsand⟩ := whole_bistability_barrier_bound D p hsol hnn
      hξ₁_pos hη₁_pos hξ₂_pos hη₂_pos hξ₁_ab hξ₂_ab hη₂_η₁.le hL₁_P hL₁_Q hL₂_P hL₂_Q
      (fun y ↦ ⟨hξ₁_le_u.trans (Finset.inf'_le u₀ (Finset.mem_univ y)),
        (hu₀_box y).2.le, (hv₀_box y).1.le,
        (Finset.le_sup' v₀ (Finset.mem_univ y)).trans hη₁_gt_v⟩)
    have hu_lim : Tendsto (fun t ↦ (ξ₂ + (ξ₁ - ξ₂) * Real.exp (-r * (t - 0))) / 1)
        atTop (𝓝 ξ₂) := by
      simpa using tendsto_div_const_add_mul_exp_atTop ξ₂ (ξ₁ - ξ₂) hr_pos 0 1
    have hv_lim : Tendsto (fun t ↦ (η₂ + (η₁ - η₂) * Real.exp (-r * (t - 0))) / 1)
        atTop (𝓝 η₂) := by
      simpa using tendsto_div_const_add_mul_exp_atTop η₂ (η₁ - η₂) hr_pos 0 1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hu_lim.eventually (Ioi_mem_nhds hξ₂_ε'))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hv_lim.eventually (Iio_mem_nhds hη₂_ε'))
    refine ⟨max 0 (max N₁ N₂), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hst := hsand x t ht0
    have hu_gt := hN₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
    have hv_lt := hN₂ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
    refine ⟨abs_lt.mpr ⟨by linarith [hst.1], by linarith [hst.2.1]⟩,
      abs_lt.mpr ⟨by linarith [hst.2.2.1, (hnn x t ht0).2], by linarith [hst.2.2.2]⟩⟩
  intro x
  refine ⟨Metric.tendsto_atTop.mpr fun ε' hε' ↦ ?_, Metric.tendsto_atTop.mpr fun ε' hε' ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h_tendsto ε' hε' x
    exact ⟨N, fun t ht ↦ (hN t ht).1⟩
  · obtain ⟨N, hN⟩ := h_tendsto ε' hε' x
    exact ⟨N, fun t ht ↦ (hN t ht).2⟩

/-- `Theorem 1.5(iv)`: in the strong competition regime `b₁ / b₂ < a₁ / a₂ < c₁ / c₂`, solutions
starting in `(ξ, a₁ / b₁) × (0, η)` converge uniformly to `(a₁ / b₁, 0)`, while solutions
starting in `(0, ξ) × (η, a₂ / c₂)` converge uniformly to `(0, a₂ / c₂)`. -/
theorem whole_case4_bistability {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (h1 : p.b₁ / p.b₂ < p.a₁ / p.a₂) (h2 : p.a₁ / p.a₂ < p.c₁ / p.c₂) :
    ((∀ x : V, lvXi p < u₀ x ∧ u₀ x < p.a₁ / p.b₁) →
      (∀ x : V, 0 < v₀ x ∧ v₀ x < lvEta p) →
      ∀ x : V, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    ((∀ x : V, 0 < u₀ x ∧ u₀ x < lvXi p) →
      (∀ x : V, lvEta p < v₀ x ∧ v₀ x < p.a₂ / p.c₂) →
      ∀ x : V, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂))) := by
  have hdet_neg : lvDet p < 0 := by
    have := (div_lt_div_iff₀ p.hb₂ p.hc₂).mp (h1.trans h2)
    rw [lvDet_def]; linarith
  have hxi_pos : 0 < lvXi p := div_pos_of_neg_of_neg
    (by have := (div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2; linarith) hdet_neg
  have heta_pos : 0 < lvEta p := div_pos_of_neg_of_neg
    (by have := (div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1; linarith) hdet_neg
  refine ⟨fun hu₀ hv₀ ↦ ?_, fun hu₀ hv₀ x ↦ ?_⟩
  · have hnn := lvWholeSol_nonneg D p hsol
      (fun x ↦ (hxi_pos.trans (hu₀ x).1).le) (fun x ↦ (hv₀ x).1.le)
    exact whole_case4_bistability_branch1 D p hsol hnn h1 h2 hu₀ hv₀
  · have hnn := lvWholeSol_nonneg D p hsol
      (fun x ↦ (hu₀ x).1.le) (fun x ↦ (heta_pos.trans (hv₀ x).1).le)
    have h1' : (swapLVParams p).b₁ / (swapLVParams p).b₂ <
        (swapLVParams p).a₁ / (swapLVParams p).a₂ := by
      dsimp only [swapLVParams]
      rw [div_lt_div_iff₀ p.hc₁ p.ha₁]
      have := (div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2
      linarith
    have h2' : (swapLVParams p).a₁ / (swapLVParams p).a₂ <
        (swapLVParams p).c₁ / (swapLVParams p).c₂ := by
      dsimp only [swapLVParams]
      rw [div_lt_div_iff₀ p.ha₁ p.hb₁]
      have := (div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1
      linarith
    have hres := whole_case4_bistability_branch1 (swapWholeGraphData D) (swapLVParams p)
      (isLVWholeSol_swap hsol) (fun y t ht ↦ ⟨(hnn y t ht).2, (hnn y t ht).1⟩) h1' h2'
      (fun y ↦ by rw [lvXi_swap]; exact hv₀ y)
      (fun y ↦ by rw [lvEta_swap]; exact hu₀ y) x
    exact ⟨hres.2, hres.1⟩

end Bistability

/-! ### Main Theorem (`Theorem \ref{m2}`, Theorem 1.5) -/

section MainTheorem

/-- `Theorem 1.5` (`Theorem \ref{m2}`): complete four-case asymptotic classification for the
two-species Lotka–Volterra competition model on a finite connected graph without boundary. -/
theorem theorem_1_5_whole_dynamics {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : V, u₀ x ≠ 0) (hv₀_nt : ∃ x : V, v₀ x ≠ 0) :
    (p.a₁ / p.a₂ < p.b₁ / p.b₂ → p.a₁ / p.a₂ < p.c₁ / p.c₂ →
      ∀ x : V, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂))) ∧
    (p.b₁ / p.b₂ < p.a₁ / p.a₂ → p.c₁ / p.c₂ < p.a₁ / p.a₂ →
      ∀ x : V, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    (p.c₁ / p.c₂ < p.a₁ / p.a₂ → p.a₁ / p.a₂ < p.b₁ / p.b₂ →
      ∀ x : V, Tendsto (u x) atTop (𝓝 (lvXi p)) ∧ Tendsto (v x) atTop (𝓝 (lvEta p))) ∧
    (p.b₁ / p.b₂ < p.a₁ / p.a₂ → p.a₁ / p.a₂ < p.c₁ / p.c₂ →
      ((∀ x : V, lvXi p < u₀ x ∧ u₀ x < p.a₁ / p.b₁) →
        (∀ x : V, 0 < v₀ x ∧ v₀ x < lvEta p) →
        ∀ x : V, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
      ((∀ x : V, 0 < u₀ x ∧ u₀ x < lvXi p) →
        (∀ x : V, lvEta p < v₀ x ∧ v₀ x < p.a₂ / p.c₂) →
        ∀ x : V, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂)))) :=
  ⟨whole_case1_extinction_u D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt,
   whole_case2_extinction_v D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt,
   whole_case3_coexistence D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt,
   whole_case4_bistability D p hsol⟩

end MainTheorem

end Papers.arxiv_2209_13327
