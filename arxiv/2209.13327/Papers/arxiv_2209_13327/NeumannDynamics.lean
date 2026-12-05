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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2209_13327.GlobalWellPosedness
import Papers.arxiv_2209_13327.NeumannExclusion
import Papers.arxiv_2209_13327.NeumannSandwiches

/-!
# Long-Time Dynamics of the Neumann Lotka–Volterra System on Finite Graphs

This module completes the asymptotic stability classification for the two-species Lotka–Volterra
competition system `\eqref{20220904-3}` with homogeneous Neumann boundary condition `\eqref{1,4}`
on finite connected weighted graphs with boundary (`Theorem \ref{4.4}` and `Theorem \ref{m}` of Hu
and Lei, `arXiv:2209.13327`), proved under standard Lean axioms.

## Main declarations

- `theorem_4_4_neumann` (`Theorem \ref{4.4}`): bistable basin convergence to `(a₁ / b₁, 0)` or
  `(0, a₂ / c₂)` when `b₁ / b₂ < a₁ / a₂ < c₁ / c₂`.
- `theorem_1_2_neumann_dynamics` (`Theorem \ref{m}`): combined four-regime asymptotic
  classification for nontrivial nonnegative initial data.

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 1 (`Theorem \ref{m}`, lines 191–204).
- Section 4.2 (`Theorem \ref{4.4}`, lines 912–1021).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology

section NeumannDynamics

private lemma theorem_4_4_neumann_first {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    (h1 : p.b₁ / p.b₂ < p.a₁ / p.a₂) (h2 : p.a₁ / p.a₂ < p.c₁ / p.c₂)
    (hu₀ : ∀ x : W, lvXi p < u₀ x ∧ u₀ x < p.a₁ / p.b₁)
    (hv₀ : ∀ x : W, 0 < v₀ x ∧ v₀ x < lvEta p) :
    ∀ x : W, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0) := by
  obtain ⟨w₀, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨w₀⟩
  have hdet_neg : lvDet p < 0 := by
    have := (div_lt_div_iff₀ p.hb₂ p.hc₂).mp (h1.trans h2)
    rw [lvDet_def]; linarith
  have hxi_num : p.a₁ * p.c₂ - p.a₂ * p.c₁ < 0 := by
    have := (div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2; linarith
  have heta_num : p.a₂ * p.b₁ - p.a₁ * p.b₂ < 0 := by
    have := (div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1; linarith
  have hxi_pos : 0 < lvXi p := div_pos_of_neg_of_neg hxi_num hdet_neg
  have heta_pos : 0 < lvEta p := div_pos_of_neg_of_neg heta_num hdet_neg
  obtain ⟨heq1, heq2⟩ := lvXi_lvEta_eqs p hdet_neg.ne
  have hslope : p.c₂ / p.b₂ < p.c₁ / p.b₁ := by
    rw [div_lt_div_iff₀ p.hb₂ p.hb₁, lvDet_def] at *; linarith
  let u_inf := Finset.univ.inf' Finset.univ_nonempty u₀
  let v_sup := Finset.univ.sup' Finset.univ_nonempty v₀
  have hu_inf_gt : lvXi p < u_inf := (Finset.lt_inf'_iff _).mpr fun x _ ↦ (hu₀ x).1
  have hv_sup_pos : 0 < v_sup := (hv₀ w₀).1.trans_le (Finset.le_sup' v₀ (Finset.mem_univ w₀))
  have hv_sup_lt : v_sup < lvEta p := (Finset.sup'_lt_iff _).mpr fun x _ ↦ (hv₀ x).2
  let s_bound := (u_inf - lvXi p) / (p.c₂ / p.b₂)
  have hs_bound_pos : 0 < s_bound := div_pos (sub_pos.mpr hu_inf_gt) (div_pos p.hc₂ p.hb₂)
  obtain ⟨η₁, hη₁_lo, hη₁_hi⟩ :=
    exists_between (max_lt hv_sup_lt (sub_lt_self (lvEta p) hs_bound_pos))
  have hη₁_pos : 0 < η₁ := hv_sup_pos.trans ((le_max_left _ _).trans_lt hη₁_lo)
  have hv_le_η₁ : ∀ x : W, v₀ x ≤ η₁ := fun x ↦
    ((Finset.le_sup' v₀ (Finset.mem_univ x)).trans (le_max_left _ _)).trans hη₁_lo.le
  have hs₁_pos : 0 < lvEta p - η₁ := sub_pos.mpr hη₁_hi
  have hs₁_lt : (p.c₂ / p.b₂) * (lvEta p - η₁) < u_inf - lvXi p := by
    have : lvEta p - η₁ < s_bound := by linarith [(le_max_right _ _).trans_lt hη₁_lo]
    exact (lt_div_iff₀' (div_pos p.hc₂ p.hb₂)).mp this
  let L₁ := lvXi p + (p.c₂ / p.b₂) * (lvEta p - η₁)
  let U₁ := min u_inf (lvXi p + (p.c₁ / p.b₁) * (lvEta p - η₁))
  have hL₁_lt_U₁ : L₁ < U₁ := by
    refine lt_min (by dsimp only [L₁]; linarith) ?_
    dsimp only [L₁]
    linarith [mul_lt_mul_of_pos_right hslope hs₁_pos]
  obtain ⟨ξ₁, hξ₁_lo, hξ₁_hi⟩ := exists_between hL₁_lt_U₁
  have hξ₁_gt_xi : lvXi p < ξ₁ :=
    (lt_add_of_pos_right _ (mul_pos (div_pos p.hc₂ p.hb₂) hs₁_pos)).trans hξ₁_lo
  have hξ₁_pos : 0 < ξ₁ := hxi_pos.trans hξ₁_gt_xi
  have hξ₁_le_u₀ : ∀ x : W, ξ₁ ≤ u₀ x := fun x ↦
    (hξ₁_hi.trans_le (min_le_left _ _)).le.trans (Finset.inf'_le u₀ (Finset.mem_univ x))
  have hP_f1 : 0 < p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁ := by
    have hlt := hξ₁_hi.trans_le (min_le_right _ _)
    have hmul : p.b₁ * ξ₁ < p.b₁ * lvXi p + p.c₁ * (lvEta p - η₁) := by
      have := mul_lt_mul_of_pos_left hlt p.hb₁
      have hid : p.b₁ * (lvXi p + p.c₁ / p.b₁ * (lvEta p - η₁)) =
          p.b₁ * lvXi p + p.c₁ * (lvEta p - η₁) := by field_simp [p.hb₁.ne']
      linarith
    linarith
  have hP_f2 : 0 < p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂ := by
    have hmul : p.b₂ * lvXi p + p.c₂ * (lvEta p - η₁) < p.b₂ * ξ₁ := by
      have := mul_lt_mul_of_pos_left hξ₁_lo p.hb₂
      have hid : p.b₂ * (lvXi p + p.c₂ / p.b₂ * (lvEta p - η₁)) =
          p.b₂ * lvXi p + p.c₂ * (lvEta p - η₁) := by field_simp [p.hb₂.ne']
      linarith
    linarith
  have hξ₁_lt_ab : ξ₁ < p.a₁ / p.b₁ := by
    rw [lt_div_iff₀ p.hb₁]; have : 0 < p.c₁ * η₁ := mul_pos p.hc₁ hη₁_pos; linarith
  have h_eps' : ∀ ε' > 0, ∃ N : ℝ, ∀ t ≥ N, ∀ x : W,
      dist (u x t) (p.a₁ / p.b₁) < ε' ∧ dist (v x t) 0 < ε' := by
    intro ε' hε'
    let η₂_ub := min (min η₁ ε') ((p.b₁ / p.c₁) * ε')
    have hη₂_ub_pos : 0 < η₂_ub :=
      lt_min (lt_min hη₁_pos hε') (mul_pos (div_pos p.hb₁ p.hc₁) hε')
    let η₂ := η₂_ub / 2
    have hη₂_pos : 0 < η₂ := half_pos hη₂_ub_pos
    have hη₂_lt_ub : η₂ < η₂_ub := half_lt_self hη₂_ub_pos
    have hη₂_lt_η₁ : η₂ < η₁ := hη₂_lt_ub.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hη₂_lt_ε' : η₂ < ε' := hη₂_lt_ub.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hη₂_lt_ab : (p.c₁ / p.b₁) * η₂ < ε' := by
      have h1 : η₂ < (p.b₁ / p.c₁) * ε' := hη₂_lt_ub.trans_le (min_le_right _ _)
      rw [div_mul_eq_mul_div, div_lt_iff₀ p.hb₁]
      rw [div_mul_eq_mul_div, lt_div_iff₀ p.hc₁] at h1; linarith
    have hs₂_pos : 0 < lvEta p - η₂ := sub_pos.mpr (hη₂_lt_η₁.trans hη₁_hi)
    let U₂ := (p.a₁ - p.c₁ * η₂) / p.b₁
    have hU₂_eq : U₂ = lvXi p + (p.c₁ / p.b₁) * (lvEta p - η₂) := by
      dsimp only [U₂]; field_simp [p.hb₁.ne']; linarith
    have hU₂_gt_L₂ : (p.a₂ - p.c₂ * η₂) / p.b₂ < U₂ := by
      have hL₂_eq : (p.a₂ - p.c₂ * η₂) / p.b₂ = lvXi p + (p.c₂ / p.b₂) * (lvEta p - η₂) := by
        field_simp [p.hb₂.ne']; linarith
      rw [hL₂_eq, hU₂_eq]
      linarith [mul_lt_mul_of_pos_right hslope hs₂_pos]
    have hU₂_gt_ab : p.a₁ / p.b₁ - ε' < U₂ := by
      have : U₂ = p.a₁ / p.b₁ - (p.c₁ / p.b₁) * η₂ := by dsimp only [U₂]; ring
      linarith
    have hU₂_gt_ξ₁ : ξ₁ < U₂ := by
      have h1 : ξ₁ < (p.a₁ - p.c₁ * η₁) / p.b₁ := by
        rw [lt_div_iff₀ p.hb₁]; linarith
      have h2 : (p.a₁ - p.c₁ * η₁) / p.b₁ < U₂ :=
        div_lt_div_of_pos_right (by nlinarith [p.hc₁]) p.hb₁
      exact h1.trans h2
    obtain ⟨ξ₂, hξ₂_lo, hξ₂_hi⟩ :=
      exists_between (max_lt (max_lt hU₂_gt_L₂ hU₂_gt_ab) hU₂_gt_ξ₁)
    have hξ₂_gt_ξ₁ : ξ₁ < ξ₂ := (le_max_right _ _).trans_lt hξ₂_lo
    have hξ₂_gt_ab : p.a₁ / p.b₁ - ε' < ξ₂ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hξ₂_lo
    have hξ₂_lt_ab : ξ₂ < p.a₁ / p.b₁ := by
      have : U₂ < p.a₁ / p.b₁ := div_lt_div_of_pos_right (by nlinarith [p.hc₁]) p.hb₁
      exact hξ₂_hi.trans this
    have hQ_f1 : 0 < p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂ := by
      have := (lt_div_iff₀ p.hb₁).mp hξ₂_hi; linarith
    have hQ_f2 : 0 < p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂ := by
      have h1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hξ₂_lo
      have := (div_lt_iff₀ p.hb₂).mp h1; linarith
    let m₁ := min (p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁) (p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂)
    let m₂ := min (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂) (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂)
    let δ := min (ξ₁ * m₁) (η₂ * m₂)
    have hδ_pos : 0 < δ :=
      lt_min (mul_pos hξ₁_pos (lt_min hP_f1 hQ_f1)) (mul_pos hη₂_pos (lt_min hP_f2 hQ_f2))
    let ε := min (δ / (ξ₂ - ξ₁)) (δ / (η₁ - η₂))
    have hε_pos : 0 < ε :=
      lt_min (div_pos hδ_pos (sub_pos.mpr hξ₂_gt_ξ₁)) (div_pos hδ_pos (sub_pos.mpr hη₂_lt_η₁))
    have hε_ξ : ε * (ξ₂ - ξ₁) ≤ δ :=
      (le_div_iff₀ (sub_pos.mpr hξ₂_gt_ξ₁)).mp (min_le_left _ _)
    have hε_η : ε * (η₁ - η₂) ≤ δ :=
      (le_div_iff₀ (sub_pos.mpr hη₂_lt_η₁)).mp (min_le_right _ _)
    let uBar := expShift (p.a₁ / p.b₁) 0 0 0
    let uUnder := expShift ξ₂ (ξ₁ - ξ₂) ε 0
    let vBar := expShift η₂ (η₁ - η₂) ε 0
    let vUnder := expShift 0 0 0 0
    have hsand := neumann_ode_sandwich_Ici D p hsol hnn le_rfl uBar uUnder vBar vUnder
      (fun t ↦ -0 * 0 * Real.exp (-0 * (t - 0)))
      (fun t ↦ -ε * (ξ₁ - ξ₂) * Real.exp (-ε * (t - 0)))
      (fun t ↦ -ε * (η₁ - η₂) * Real.exp (-ε * (t - 0)))
      (fun t ↦ -0 * 0 * Real.exp (-0 * (t - 0)))
      (isTimeC1Ici_expShift _ _ _ _ _) (isTimeC1Ici_expShift _ _ _ _ _)
      (isTimeC1Ici_expShift _ _ _ _ _) (isTimeC1Ici_expShift _ _ _ _ _)
      (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t) (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t)
      (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t) (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t)
      (fun t ht ↦ by
        dsimp only [uUnder]; simp only [expShift_def]
        set E := Real.exp (-ε * (t - 0))
        have hE_le : E ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have h1 : (ξ₁ - ξ₂) * 1 ≤ (ξ₁ - ξ₂) * E :=
          mul_le_mul_of_nonpos_left hE_le (by linarith)
        linarith)
      (fun t _ ↦ by
        dsimp only [uUnder, uBar]; simp only [expShift_def]
        have h1 : (ξ₁ - ξ₂) * Real.exp (-ε * (t - 0)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
        linarith)
      (fun _ _ ↦ by simp [vUnder, expShift_def])
      (fun t _ ↦ by
        dsimp only [vUnder, vBar]; simp only [expShift_def]
        have h1 : 0 ≤ (η₁ - η₂) * Real.exp (-ε * (t - 0)) :=
          mul_nonneg (by linarith) (Real.exp_pos _).le
        linarith)
      (fun _ _ ↦ by
        dsimp only [uBar, vUnder]
        simp only [expShift_def, zero_mul, add_zero, mul_zero, sub_zero, neg_zero]
        rw [mul_div_cancel₀ _ p.hb₁.ne', sub_self, mul_zero])
      (fun t ht ↦ by
        dsimp only [uUnder, vBar]; simp only [expShift_def]
        set E := Real.exp (-ε * (t - 0))
        have hE_pos : 0 < E := Real.exp_pos _
        have hE_le : E ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hx_ge : ξ₁ ≤ ξ₂ + (ξ₁ - ξ₂) * E := by
          have : (ξ₁ - ξ₂) * 1 ≤ (ξ₁ - ξ₂) * E := mul_le_mul_of_nonpos_left hE_le (by linarith)
          linarith
        have hlin : m₁ ≤ p.a₁ - p.b₁ * (ξ₂ + (ξ₁ - ξ₂) * E) - p.c₁ * (η₂ + (η₁ - η₂) * E) := by
          have hid : p.a₁ - p.b₁ * (ξ₂ + (ξ₁ - ξ₂) * E) - p.c₁ * (η₂ + (η₁ - η₂) * E) =
              (1 - E) * (p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂) + E * (p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁) := by
                ring
          have h1 : (1 - E) * m₁ ≤ (1 - E) * (p.a₁ - p.b₁ * ξ₂ - p.c₁ * η₂) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          have h2 : E * m₁ ≤ E * (p.a₁ - p.b₁ * ξ₁ - p.c₁ * η₁) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hE_pos.le
          rw [hid]; linarith
        have hprod : δ ≤ (ξ₂ + (ξ₁ - ξ₂) * E) *
            (p.a₁ - p.b₁ * (ξ₂ + (ξ₁ - ξ₂) * E) - p.c₁ * (η₂ + (η₁ - η₂) * E)) := by
          calc δ ≤ ξ₁ * m₁ := min_le_left _ _
            _ ≤ (ξ₂ + (ξ₁ - ξ₂) * E) * m₁ :=
                mul_le_mul_of_nonneg_right hx_ge (lt_min hP_f1 hQ_f1).le
            _ ≤ (ξ₂ + (ξ₁ - ξ₂) * E) *
                (p.a₁ - p.b₁ * (ξ₂ + (ξ₁ - ξ₂) * E) - p.c₁ * (η₂ + (η₁ - η₂) * E)) :=
                mul_le_mul_of_nonneg_left hlin (hξ₁_pos.le.trans hx_ge)
        have hderiv : -ε * (ξ₁ - ξ₂) * E ≤ δ := by
          have h1 : (ε * (ξ₂ - ξ₁)) * E ≤ (ε * (ξ₂ - ξ₁)) * 1 :=
            mul_le_mul_of_nonneg_left hE_le (mul_nonneg hε_pos.le (by linarith))
          linarith
        exact hderiv.trans hprod)
      (fun t ht ↦ by
        dsimp only [vBar, uUnder]; simp only [expShift_def]
        set E := Real.exp (-ε * (t - 0))
        have hE_pos : 0 < E := Real.exp_pos _
        have hE_le : E ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hy_ge : η₂ ≤ η₂ + (η₁ - η₂) * E := by
          have : 0 ≤ (η₁ - η₂) * E := mul_nonneg (by linarith) hE_pos.le
          linarith
        have hlin : m₂ ≤ p.b₂ * (ξ₂ + (ξ₁ - ξ₂) * E) + p.c₂ * (η₂ + (η₁ - η₂) * E) - p.a₂ := by
          have hid : p.b₂ * (ξ₂ + (ξ₁ - ξ₂) * E) + p.c₂ * (η₂ + (η₁ - η₂) * E) - p.a₂ =
              (1 - E) * (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂) + E * (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂) := by
                ring
          have h1 : (1 - E) * m₂ ≤ (1 - E) * (p.b₂ * ξ₂ + p.c₂ * η₂ - p.a₂) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          have h2 : E * m₂ ≤ E * (p.b₂ * ξ₁ + p.c₂ * η₁ - p.a₂) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hE_pos.le
          rw [hid]; linarith
        have hprod : (η₂ + (η₁ - η₂) * E) *
            (p.a₂ - p.b₂ * (ξ₂ + (ξ₁ - ξ₂) * E) - p.c₂ * (η₂ + (η₁ - η₂) * E)) ≤ -δ := by
          have h1 : η₂ * m₂ ≤ (η₂ + (η₁ - η₂) * E) *
              (p.b₂ * (ξ₂ + (ξ₁ - ξ₂) * E) + p.c₂ * (η₂ + (η₁ - η₂) * E) - p.a₂) := by
            calc η₂ * m₂ ≤ (η₂ + (η₁ - η₂) * E) * m₂ :=
                  mul_le_mul_of_nonneg_right hy_ge (lt_min hP_f2 hQ_f2).le
              _ ≤ (η₂ + (η₁ - η₂) * E) *
                  (p.b₂ * (ξ₂ + (ξ₁ - ξ₂) * E) + p.c₂ * (η₂ + (η₁ - η₂) * E) - p.a₂) :=
                  mul_le_mul_of_nonneg_left hlin (hη₂_pos.le.trans hy_ge)
          have h2 : δ ≤ η₂ * m₂ := min_le_right _ _
          linarith
        have hderiv : -δ ≤ -ε * (η₁ - η₂) * E := by
          have h1 : (ε * (η₁ - η₂)) * E ≤ (ε * (η₁ - η₂)) * 1 :=
            mul_le_mul_of_nonneg_left hE_le (mul_nonneg hε_pos.le (by linarith))
          linarith
        exact hprod.trans hderiv)
      (fun _ _ ↦ by simp [vUnder, expShift_def])
      (fun x ↦ by
        rw [(hsol.2.2.2.2 x).1]
        refine ⟨?_, ?_⟩
        · simpa [uUnder, expShift_def] using hξ₁_le_u₀ x
        · simpa [uBar, expShift_def] using (hu₀ x).2.le)
      (fun x ↦ by
        rw [(hsol.2.2.2.2 x).2]
        refine ⟨?_, ?_⟩
        · simpa [vUnder, expShift_def] using (hv₀ x).1.le
        · simpa [vBar, expShift_def] using hv_le_η₁ x)
    have hlim_u := eventually_atTop.mp
      ((tendsto_expShift_atTop (A := ξ₂) (B := ξ₁ - ξ₂) hε_pos 0).eventually
        (lt_mem_nhds hξ₂_gt_ab))
    have hlim_v := eventually_atTop.mp
      ((tendsto_expShift_atTop (A := η₂) (B := η₁ - η₂) hε_pos 0).eventually
        (gt_mem_nhds hη₂_lt_ε'))
    obtain ⟨N₁, hN₁⟩ := hlim_u
    obtain ⟨N₂, hN₂⟩ := hlim_v
    refine ⟨max 0 (max N₁ N₂), fun t ht x ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have h1 := (hsand x t ht0).1
    have h2 := (hsand x t ht0).2
    have hu_gt : p.a₁ / p.b₁ - ε' < u x t :=
      (hN₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)).trans_le h1.1
    have hu_le : u x t ≤ p.a₁ / p.b₁ := by simpa [uBar, expShift_def] using h1.2
    have hv_nn : 0 ≤ v x t := by simpa [vUnder, expShift_def] using h2.1
    have hv_lt : v x t < ε' :=
      h2.2.trans_lt (hN₂ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht))
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_le),
      abs_of_nonneg (sub_nonneg.mpr hv_nn)]
    exact ⟨by linarith, by linarith⟩
  intro x
  refine ⟨?_, ?_⟩ <;> rw [Metric.tendsto_atTop]
  · intro ε' hε'
    obtain ⟨N, hN⟩ := h_eps' ε' hε'
    exact ⟨N, fun t ht ↦ (hN t ht x).1⟩
  · intro ε' hε'
    obtain ⟨N, hN⟩ := h_eps' ε' hε'
    exact ⟨N, fun t ht ↦ (hN t ht x).2⟩

/-- **Theorem 4.4 (`Theorem \ref{4.4}`)** of Hu–Lei (`arXiv:2209.13327`): under homogeneous
Neumann boundary conditions, in the bistable regime `b₁ / b₂ < a₁ / a₂ < c₁ / c₂`, initial
states in `(ξ, a₁ / b₁) × (0, η)` converge uniformly to `(a₁ / b₁, 0)` while initial states in
`(0, ξ) × (η, a₂ / c₂)` converge uniformly to `(0, a₂ / c₂)` as `t → ∞`. -/
theorem theorem_4_4_neumann {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (h1 : p.b₁ / p.b₂ < p.a₁ / p.a₂) (h2 : p.a₁ / p.a₂ < p.c₁ / p.c₂) :
    ((∀ x : W, lvXi p < u₀ x ∧ u₀ x < p.a₁ / p.b₁) →
      (∀ x : W, 0 < v₀ x ∧ v₀ x < lvEta p) →
      ∀ x : W, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    ((∀ x : W, 0 < u₀ x ∧ u₀ x < lvXi p) →
      (∀ x : W, lvEta p < v₀ x ∧ v₀ x < p.a₂ / p.c₂) →
      ∀ x : W, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂))) := by
  have hdet_neg : lvDet p < 0 := by
    have := (div_lt_div_iff₀ p.hb₂ p.hc₂).mp (h1.trans h2)
    rw [lvDet_def]; linarith
  have hxi_pos : 0 < lvXi p := div_pos_of_neg_of_neg
    (by have := (div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2; linarith) hdet_neg
  have heta_pos : 0 < lvEta p := div_pos_of_neg_of_neg
    (by have := (div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1; linarith) hdet_neg
  refine ⟨fun hu₀ hv₀ ↦ ?_, fun hu₀ hv₀ ↦ ?_⟩
  · have hnn := lvBoundarySol_nonneg D .neumannInt p hsol
      (fun x ↦ (hxi_pos.trans (hu₀ x).1).le) (fun x ↦ (hv₀ x).1.le)
    exact theorem_4_4_neumann_first D p hsol hnn h1 h2 hu₀ hv₀
  · have hnn := lvBoundarySol_nonneg D .neumannInt p hsol
      (fun x ↦ (hu₀ x).1.le) (fun x ↦ (heta_pos.trans (hv₀ x).1).le)
    have h1' : (swapLVParams p).b₁ / (swapLVParams p).b₂ <
        (swapLVParams p).a₁ / (swapLVParams p).a₂ := by
      simp only [swapLVParams_a₁, swapLVParams_a₂, swapLVParams_b₁, swapLVParams_b₂]
      rw [div_lt_div_iff₀ p.hc₁ p.ha₁]
      nlinarith [(div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2]
    have h2' : (swapLVParams p).a₁ / (swapLVParams p).a₂ <
        (swapLVParams p).c₁ / (swapLVParams p).c₂ := by
      simp only [swapLVParams_a₁, swapLVParams_a₂, swapLVParams_c₁, swapLVParams_c₂]
      rw [div_lt_div_iff₀ p.ha₁ p.hb₁]
      nlinarith [(div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1]
    have hres := theorem_4_4_neumann_first (swapBoundaryGraphData D) (swapLVParams p)
      (isLVBoundarySol_swap hsol) (fun x t ht ↦ ⟨(hnn x t ht).2, (hnn x t ht).1⟩)
      h1' h2'
      (fun x ↦ by rw [lvXi_swap]; exact hv₀ x)
      (fun x ↦ by rw [lvEta_swap]; exact hu₀ x)
    exact fun x ↦ ⟨(hres x).2, (hres x).1⟩

/-- **Theorem 1.2 (`Theorem \ref{m}`)** of Hu–Lei (`arXiv:2209.13327`): complete four-case
long-time asymptotic classification of nontrivial nonnegative solutions to the Neumann
Lotka–Volterra competition system `\eqref{20220904-3}` with `\eqref{1,4}` on a finite graph
with boundary. -/
theorem theorem_1_2_neumann_dynamics {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0) :
    (p.a₁ / p.a₂ < p.b₁ / p.b₂ → p.a₁ / p.a₂ < p.c₁ / p.c₂ →
      ∀ x : W, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂))) ∧
    (p.b₁ / p.b₂ < p.a₁ / p.a₂ → p.c₁ / p.c₂ < p.a₁ / p.a₂ →
      ∀ x : W, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    (p.c₁ / p.c₂ < p.a₁ / p.a₂ → p.a₁ / p.a₂ < p.b₁ / p.b₂ →
      ∀ x : W, Tendsto (u x) atTop (𝓝 (lvXi p)) ∧ Tendsto (v x) atTop (𝓝 (lvEta p))) ∧
    (p.b₁ / p.b₂ < p.a₁ / p.a₂ → p.a₁ / p.a₂ < p.c₁ / p.c₂ →
      ((∀ x : W, lvXi p < u₀ x ∧ u₀ x < p.a₁ / p.b₁) →
        (∀ x : W, 0 < v₀ x ∧ v₀ x < lvEta p) →
        ∀ x : W, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
      ((∀ x : W, 0 < u₀ x ∧ u₀ x < lvXi p) →
        (∀ x : W, lvEta p < v₀ x ∧ v₀ x < p.a₂ / p.c₂) →
        ∀ x : W, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂)))) :=
  ⟨theorem_4_1_neumann D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt,
   theorem_4_2_neumann D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt,
   theorem_4_3_neumann D p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt,
   theorem_4_4_neumann D p hsol⟩

end NeumannDynamics

end Papers.arxiv_2209_13327
