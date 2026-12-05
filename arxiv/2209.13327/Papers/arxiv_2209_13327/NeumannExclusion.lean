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
import Papers.arxiv_2209_13327.NeumannSandwiches

/-!
# Competitive Exclusion and Weak-Competition Coexistence for the Neumann System

This module proves Theorems 4.1, 4.2, and 4.3 of Section 4.2 in Hu and Lei (`arXiv:2209.13327`)
for the two-species Lotka–Volterra competition system `\eqref{20220904-3}` with homogeneous Neumann
boundary condition `\eqref{1,4}`.

## Main declarations

- `theorem_4_1_neumann` (`Theorem \ref{4.1}`): global convergence to `(0, a₂ / c₂)` when
  `a₁ / a₂ < b₁ / b₂` and `a₁ / a₂ < c₁ / c₂`.
- `theorem_4_2_neumann` (`Theorem \ref{4.2}`): global convergence to `(a₁ / b₁, 0)` when
  `b₁ / b₂ < a₁ / a₂` and `c₁ / c₂ < a₁ / a₂`.
- `theorem_4_3_neumann` (`Theorem \ref{4.3}`): global convergence to the coexistence steady state
  `(ξ, η)` when `c₁ / c₂ < a₁ / a₂ < b₁ / b₂`.
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology

section NeumannExclusion

/-- **Theorem 4.1 (`Theorem \ref{4.1}`)** of Hu–Lei (`arXiv:2209.13327`): under homogeneous
Neumann boundary conditions, if `a₁ / a₂ < b₁ / b₂` and `a₁ / a₂ < c₁ / c₂`, every nontrivial
nonnegative solution converges uniformly on `\bar{Ω}` to `(0, a₂ / c₂)` as `t → ∞`. -/
theorem theorem_4_1_neumann {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0)
    (h1 : p.a₁ / p.a₂ < p.b₁ / p.b₂) (h2 : p.a₁ / p.a₂ < p.c₁ / p.c₂) :
    ∀ x : W, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂)) := by
  have hnn := lvBoundarySol_nonneg D .neumannInt p hsol hu₀_nn hv₀_nn
  obtain ⟨w₀, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨w₀⟩
  have h1' : p.a₁ < p.b₁ * p.a₂ / p.b₂ := by
    rw [lt_div_iff₀ p.hb₂]; nlinarith [(div_lt_div_iff₀ p.ha₂ p.hb₂).mp h1]
  have h2' : p.a₁ < p.c₁ * p.a₂ / p.c₂ := by
    rw [lt_div_iff₀ p.hc₂]; nlinarith [(div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2]
  obtain ⟨ε, hε_pos, hε_c, hε_b⟩ := exists_lt_of_pos_of_pos (sub_pos.mpr h2') (sub_pos.mpr h1')
  have hε_c2 : (p.c₂ / p.c₁) * (p.a₁ + ε) < p.a₂ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ p.hc₁]
    have := lt_sub_iff_add_lt'.mp hε_c
    rw [lt_div_iff₀ p.hc₂] at this; linarith
  have hε_b2 : (p.b₂ / p.b₁) * (p.a₁ + ε) < p.a₂ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ p.hb₁]
    have := lt_sub_iff_add_lt'.mp hε_b
    rw [lt_div_iff₀ p.hb₂] at this; linarith
  obtain ⟨t₀, _, ht₀⟩ :=
    eventually_lvBoundarySol_lt_add D rfl p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt hε_pos
  let t₁ : ℝ := t₀ + 1
  have ht₁_pos : 0 < t₁ := by linarith
  have hpos_t₁ : ∀ x : W, 0 < u x t₁ ∧ 0 < v x t₁ := fun x ↦
    lvBoundarySol_pos_neumann D rfl p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt x t₁ ht₁_pos
  have hup_t₁ : ∀ x : W, u x t₁ < (p.a₁ + ε) / p.b₁ ∧ v x t₁ < (p.a₂ + ε) / p.c₂ := fun x ↦
    ht₀ x t₁ (by linarith)
  let u_min := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ u x t₁)
  let v_min := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ v x t₁)
  have hu_min_pos : 0 < u_min := (Finset.lt_inf'_iff _).mpr fun x _ ↦ (hpos_t₁ x).1
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff _).mpr fun x _ ↦ (hpos_t₁ x).2
  let Bσ := min (min (p.a₂ - (p.c₂ / p.c₁) * (p.a₁ + ε)) (p.a₂ - (p.b₂ / p.b₁) * (p.a₁ + ε)))
    (min (min (p.b₁ * u_min) (p.c₂ * v_min)) (min p.a₂ (p.a₁ + ε)))
  have hBσ_pos : 0 < Bσ := by
    refine lt_min (lt_min (sub_pos.mpr hε_c2) (sub_pos.mpr hε_b2))
      (lt_min (lt_min (mul_pos p.hb₁ hu_min_pos) (mul_pos p.hc₂ hv_min_pos))
        (lt_min p.ha₂ (by linarith [p.ha₁])))
  let σ := Bσ / 2
  have hσ_pos : 0 < σ := half_pos hBσ_pos
  have hσ_lt : σ < Bσ := half_lt_self hBσ_pos
  have hσ_c : σ < p.a₂ - (p.c₂ / p.c₁) * (p.a₁ + ε) :=
    hσ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσ_b : σ < p.a₂ - (p.b₂ / p.b₁) * (p.a₁ + ε) :=
    hσ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσ_u : σ < p.b₁ * u_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hσ_v : σ < p.c₂ * v_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hσ_a₂ : σ < p.a₂ :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_a₁ε : σ < p.a₁ + ε :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let q := (p.c₁ / p.c₂) * (p.a₂ + ε) + σ - p.a₁
  have hq_pos : 0 < q := by
    have hca : p.a₁ < (p.c₁ / p.c₂) * p.a₂ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ p.hc₂]; nlinarith [(div_lt_div_iff₀ p.ha₂ p.hc₂).mp h2]
    have hce : 0 < (p.c₁ / p.c₂) * ε := by positivity [p.hc₁, p.hc₂]
    have hdist : (p.c₁ / p.c₂) * (p.a₂ + ε) = (p.c₁ / p.c₂) * p.a₂ + (p.c₁ / p.c₂) * ε := by ring
    dsimp only [q]; linarith
  let Bβ := min (min ((p.c₁ / p.c₂) * σ + ε)
    (σ * (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) / (p.a₂ - σ))) (min p.a₂ q)
  have hBβ_pos : 0 < Bβ := by
    refine lt_min (lt_min (by positivity [p.hc₁, p.hc₂]) ?_) (lt_min p.ha₂ hq_pos)
    exact div_pos (mul_pos hσ_pos (by linarith)) (by linarith)
  let β := Bβ / 2
  have hβ_pos : 0 < β := half_pos hBβ_pos
  have hβ_lt : β < Bβ := half_lt_self hBβ_pos
  have hβ_1 : β ≤ (p.c₁ / p.c₂) * σ + ε :=
    hβ_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ_2 : β * (p.a₂ - σ) ≤ σ * (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) :=
    (le_div_iff₀ (by linarith)).mp (hβ_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hβ_3 : β ≤ p.a₂ := hβ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_lt_q : β < q := hβ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let uBar := expShift 0 ((p.a₁ + ε) / p.b₁) β t₁
  let uUnder := expShift 0 (σ / p.b₁) q t₁
  let vBar := expShift (p.a₂ / p.c₂) (ε / p.c₂) β t₁
  let vUnder := expShift (p.a₂ / p.c₂) (-((p.a₂ - σ) / p.c₂)) β t₁
  have hsand := neumann_ode_sandwich_Ici D p hsol hnn ht₁_pos.le uBar uUnder vBar vUnder
    (fun t ↦ -β * ((p.a₁ + ε) / p.b₁) * Real.exp (-β * (t - t₁)))
    (fun t ↦ -q * (σ / p.b₁) * Real.exp (-q * (t - t₁)))
    (fun t ↦ -β * (ε / p.c₂) * Real.exp (-β * (t - t₁)))
    (fun t ↦ -β * (-((p.a₂ - σ) / p.c₂)) * Real.exp (-β * (t - t₁)))
    (isTimeC1Ici_expShift _ _ _ _ _) (isTimeC1Ici_expShift _ _ _ _ _)
    (isTimeC1Ici_expShift _ _ _ _ _) (isTimeC1Ici_expShift _ _ _ _ _)
    (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t) (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t)
    (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t) (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t)
    (fun t _ ↦ by
      dsimp only [uUnder]; simp only [expShift_def]
      positivity [p.hb₁, Real.exp_pos (-q * (t - t₁))])
    (fun t ht ↦ by
      dsimp only [uUnder, uBar]; simp only [expShift_def]
      have hexp_le : Real.exp (-q * (t - t₁)) ≤ Real.exp (-β * (t - t₁)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have hcoef : σ / p.b₁ ≤ (p.a₁ + ε) / p.b₁ := div_le_div_of_nonneg_right hσ_a₁ε.le p.hb₁.le
      have hstep1 : (σ / p.b₁) * Real.exp (-q * (t - t₁)) ≤
          (σ / p.b₁) * Real.exp (-β * (t - t₁)) :=
        mul_le_mul_of_nonneg_left hexp_le (div_nonneg hσ_pos.le p.hb₁.le)
      have hstep2 : (σ / p.b₁) * Real.exp (-β * (t - t₁)) ≤
          ((p.a₁ + ε) / p.b₁) * Real.exp (-β * (t - t₁)) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      linarith)
    (fun t ht ↦ by
      dsimp only [vUnder]; simp only [expShift_def]
      have hexp_le : Real.exp (-β * (t - t₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hneg : -((p.a₂ - σ) / p.c₂) ≤ 0 := by
        have := div_nonneg (show 0 ≤ p.a₂ - σ by linarith) p.hc₂.le; linarith
      have h1 : -((p.a₂ - σ) / p.c₂) * 1 ≤ -((p.a₂ - σ) / p.c₂) * Real.exp (-β * (t - t₁)) :=
        mul_le_mul_of_nonpos_left hexp_le hneg
      have hid : p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * 1 = σ / p.c₂ := by ring
      have hpos : 0 ≤ σ / p.c₂ := div_nonneg hσ_pos.le p.hc₂.le
      linarith)
    (fun t _ ↦ by
      dsimp only [vUnder, vBar]; simp only [expShift_def]
      have hexp_pos : 0 ≤ Real.exp (-β * (t - t₁)) := (Real.exp_pos _).le
      have h1 : -((p.a₂ - σ) / p.c₂) ≤ 0 := by
        have := div_nonneg (show 0 ≤ p.a₂ - σ by linarith) p.hc₂.le; linarith
      have h2 : 0 ≤ ε / p.c₂ := div_nonneg hε_pos.le p.hc₂.le
      have h3 : -((p.a₂ - σ) / p.c₂) * Real.exp (-β * (t - t₁)) ≤
          (ε / p.c₂) * Real.exp (-β * (t - t₁)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hexp_pos
      linarith)
    (fun t ht ↦ by
      dsimp only [uBar, vUnder]; simp only [expShift_def]
      set E := Real.exp (-β * (t - t₁))
      have hE_le : E ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hpos_coeff : 0 ≤ (p.c₁ / p.c₂) * (p.a₂ - σ) - (p.a₁ + ε) := by
        have hlt1 : (p.c₂ / p.c₁) * (p.a₁ + ε) < p.a₂ - σ := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ p.hc₁] at hlt1
        have hlt2 : p.a₁ + ε < (p.c₁ / p.c₂) * (p.a₂ - σ) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ p.hc₂]; linarith
        linarith
      have hbr : p.a₁ - p.b₁ * (0 + (p.a₁ + ε) / p.b₁ * E) -
          p.c₁ * (p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * E) ≤ -β := by
        have hid : p.a₁ - p.b₁ * (0 + (p.a₁ + ε) / p.b₁ * E) -
            p.c₁ * (p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * E) =
            (p.a₁ - (p.c₁ / p.c₂) * p.a₂) + ((p.c₁ / p.c₂) * (p.a₂ - σ) - (p.a₁ + ε)) * E := by
          field_simp [p.hb₁.ne', p.hc₂.ne']; ring
        rw [hid]
        have hstep := mul_le_mul_of_nonneg_left hE_le hpos_coeff
        linarith [show (p.a₁ - (p.c₁ / p.c₂) * p.a₂) +
          ((p.c₁ / p.c₂) * (p.a₂ - σ) - (p.a₁ + ε)) * 1 =
          -((p.c₁ / p.c₂) * σ + ε) by ring]
      have huB_nn : 0 ≤ 0 + (p.a₁ + ε) / p.b₁ * E := by positivity [p.ha₁, p.hb₁]
      calc (0 + (p.a₁ + ε) / p.b₁ * E) *
            (p.a₁ - p.b₁ * (0 + (p.a₁ + ε) / p.b₁ * E) -
              p.c₁ * (p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * E))
          ≤ (0 + (p.a₁ + ε) / p.b₁ * E) * (-β) :=
            mul_le_mul_of_nonneg_left hbr huB_nn
        _ = -β * ((p.a₁ + ε) / p.b₁) * E := by ring)
    (fun t ht ↦ by
      dsimp only [uUnder, vBar]; simp only [expShift_def]
      set Eβ := Real.exp (-β * (t - t₁))
      set Eq := Real.exp (-q * (t - t₁))
      have hEβ_le : Eβ ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hEq_le : Eq ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hbr : -q ≤ p.a₁ - p.b₁ * (0 + σ / p.b₁ * Eq) -
          p.c₁ * (p.a₂ / p.c₂ + ε / p.c₂ * Eβ) := by
        have hid : p.a₁ - p.b₁ * (0 + σ / p.b₁ * Eq) -
            p.c₁ * (p.a₂ / p.c₂ + ε / p.c₂ * Eβ) =
            p.a₁ - σ * Eq - (p.c₁ / p.c₂) * p.a₂ - (p.c₁ / p.c₂) * ε * Eβ := by
          field_simp [p.hb₁.ne', p.hc₂.ne']; ring
        rw [hid]
        have h1 : σ * Eq ≤ σ * 1 := mul_le_mul_of_nonneg_left hEq_le hσ_pos.le
        have h2 : (p.c₁ / p.c₂) * ε * Eβ ≤ (p.c₁ / p.c₂) * ε * 1 :=
          mul_le_mul_of_nonneg_left hEβ_le (by positivity [p.hc₁, p.hc₂])
        dsimp only [q]
        linarith [show (p.c₁ / p.c₂) * (p.a₂ + ε) =
          (p.c₁ / p.c₂) * p.a₂ + (p.c₁ / p.c₂) * ε by ring]
      have huU_nn : 0 ≤ 0 + σ / p.b₁ * Eq := by positivity [p.hb₁]
      calc -q * (σ / p.b₁) * Eq = (0 + σ / p.b₁ * Eq) * (-q) := by ring
        _ ≤ (0 + σ / p.b₁ * Eq) *
            (p.a₁ - p.b₁ * (0 + σ / p.b₁ * Eq) -
              p.c₁ * (p.a₂ / p.c₂ + ε / p.c₂ * Eβ)) :=
            mul_le_mul_of_nonneg_left hbr huU_nn)
    (fun t _ ↦ by
      dsimp only [vBar, uUnder]; simp only [expShift_def]
      set Eβ := Real.exp (-β * (t - t₁))
      set Eq := Real.exp (-q * (t - t₁))
      have hEβ_pos : 0 < Eβ := Real.exp_pos _
      have hEq_pos : 0 < Eq := Real.exp_pos _
      have hbr : p.a₂ - p.b₂ * (0 + σ / p.b₁ * Eq) -
          p.c₂ * (p.a₂ / p.c₂ + ε / p.c₂ * Eβ) ≤ -(ε * Eβ) := by
        have hid : p.a₂ - p.b₂ * (0 + σ / p.b₁ * Eq) -
            p.c₂ * (p.a₂ / p.c₂ + ε / p.c₂ * Eβ) =
            -(p.b₂ * (σ / p.b₁) * Eq + ε * Eβ) := by
          field_simp [p.hb₁.ne', p.hc₂.ne']; ring
        rw [hid]
        have : 0 ≤ p.b₂ * (σ / p.b₁) * Eq := by positivity [p.hb₂, p.hb₁]
        linarith
      have hvB_ge : β / p.c₂ ≤ p.a₂ / p.c₂ + ε / p.c₂ * Eβ := by
        have h1 : β / p.c₂ ≤ p.a₂ / p.c₂ := div_le_div_of_nonneg_right hβ_3 p.hc₂.le
        have h2 : 0 ≤ ε / p.c₂ * Eβ := by positivity [p.hc₂]
        linarith
      calc (p.a₂ / p.c₂ + ε / p.c₂ * Eβ) *
            (p.a₂ - p.b₂ * (0 + σ / p.b₁ * Eq) -
              p.c₂ * (p.a₂ / p.c₂ + ε / p.c₂ * Eβ))
          ≤ (p.a₂ / p.c₂ + ε / p.c₂ * Eβ) * (-(ε * Eβ)) :=
            mul_le_mul_of_nonneg_left hbr (le_trans (div_nonneg hβ_pos.le p.hc₂.le) hvB_ge)
        _ ≤ (β / p.c₂) * (-(ε * Eβ)) :=
            mul_le_mul_of_nonpos_right hvB_ge (by nlinarith)
        _ = -β * (ε / p.c₂) * Eβ := by ring)
    (fun t ht ↦ by
      dsimp only [vUnder, uBar]; simp only [expShift_def]
      set Eβ := Real.exp (-β * (t - t₁))
      have hEβ_pos : 0 < Eβ := Real.exp_pos _
      have hEβ_le : Eβ ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hbr : p.a₂ - p.b₂ * (0 + (p.a₁ + ε) / p.b₁ * Eβ) -
          p.c₂ * (p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * Eβ) =
          (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) * Eβ := by
        field_simp [p.hb₁.ne', p.hc₂.ne']; ring
      rw [hbr]
      have hcoef_nn : 0 ≤ p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε) := by linarith
      have hvU_ge : σ / p.c₂ ≤ p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * Eβ := by
        have h1 : -((p.a₂ - σ) / p.c₂) * 1 ≤ -((p.a₂ - σ) / p.c₂) * Eβ :=
          mul_le_mul_of_nonpos_left hEβ_le (by
            have := div_nonneg (show 0 ≤ p.a₂ - σ by linarith) p.hc₂.le; linarith)
        linarith [show p.a₂ / p.c₂ - (p.a₂ - σ) / p.c₂ = σ / p.c₂ by ring]
      calc -β * (-((p.a₂ - σ) / p.c₂)) * Eβ
          = (β * (p.a₂ - σ)) * (Eβ / p.c₂) := by ring
        _ ≤ (σ * (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε))) * (Eβ / p.c₂) :=
            mul_le_mul_of_nonneg_right hβ_2 (div_nonneg hEβ_pos.le p.hc₂.le)
        _ = (σ / p.c₂) * ((p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) * Eβ) := by ring
        _ ≤ (p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) * Eβ) *
            ((p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) * Eβ) :=
            mul_le_mul_of_nonneg_right hvU_ge (mul_nonneg hcoef_nn hEβ_pos.le))
    (fun x ↦ by
      dsimp only [uUnder, uBar]
      refine ⟨?_, ?_⟩
      · rw [expShift_at_t₀, zero_add]
        have : σ < p.b₁ * u x t₁ := hσ_u.trans_le (mul_le_mul_of_nonneg_left
          (Finset.inf'_le _ (Finset.mem_univ x)) p.hb₁.le)
        exact ((div_lt_iff₀ p.hb₁).mpr (by linarith)).le
      · rw [expShift_at_t₀, zero_add]; exact (hup_t₁ x).1.le)
    (fun x ↦ by
      dsimp only [vUnder, vBar]
      refine ⟨?_, ?_⟩
      · rw [expShift_at_t₀]
        have heq : p.a₂ / p.c₂ + -((p.a₂ - σ) / p.c₂) = σ / p.c₂ := by ring
        rw [heq]
        have : σ < p.c₂ * v x t₁ := hσ_v.trans_le (mul_le_mul_of_nonneg_left
          (Finset.inf'_le _ (Finset.mem_univ x)) p.hc₂.le)
        exact ((div_lt_iff₀ p.hc₂).mpr (by linarith)).le
      · rw [expShift_at_t₀]
        have heq : p.a₂ / p.c₂ + ε / p.c₂ = (p.a₂ + ε) / p.c₂ := by ring
        rw [heq]; exact (hup_t₁ x).2.le)
  intro x
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_expShift_atTop hq_pos t₁) (tendsto_expShift_atTop hβ_pos t₁)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).1.1)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_expShift_atTop hβ_pos t₁) (tendsto_expShift_atTop hβ_pos t₁)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).2.1)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).2.2)⟩

/-- **Theorem 4.2 (`Theorem \ref{4.2}`)** of Hu–Lei (`arXiv:2209.13327`): under homogeneous
Neumann boundary conditions, if `b₁ / b₂ < a₁ / a₂` and `c₁ / c₂ < a₁ / a₂`, every nontrivial
nonnegative solution converges uniformly on `\bar{Ω}` to `(a₁ / b₁, 0)` as `t → ∞`. -/
theorem theorem_4_2_neumann {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0)
    (h1 : p.b₁ / p.b₂ < p.a₁ / p.a₂) (h2 : p.c₁ / p.c₂ < p.a₁ / p.a₂) :
    ∀ x : W, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0) := by
  have h1' : (swapLVParams p).a₁ / (swapLVParams p).a₂ <
      (swapLVParams p).b₁ / (swapLVParams p).b₂ := by
    simp only [swapLVParams_a₁, swapLVParams_a₂, swapLVParams_b₁, swapLVParams_b₂]
    rw [div_lt_div_iff₀ p.ha₁ p.hc₁]
    nlinarith [(div_lt_div_iff₀ p.hc₂ p.ha₂).mp h2]
  have h2' : (swapLVParams p).a₁ / (swapLVParams p).a₂ <
      (swapLVParams p).c₁ / (swapLVParams p).c₂ := by
    simp only [swapLVParams_a₁, swapLVParams_a₂, swapLVParams_c₁, swapLVParams_c₂]
    rw [div_lt_div_iff₀ p.ha₁ p.hb₁]
    nlinarith [(div_lt_div_iff₀ p.hb₂ p.ha₂).mp h1]
  have hres := theorem_4_1_neumann (swapBoundaryGraphData D) (swapLVParams p)
    (isLVBoundarySol_swap hsol) hv₀_nn hu₀_nn hv₀_nt hu₀_nt h1' h2'
  exact fun x ↦ ⟨(hres x).2, (hres x).1⟩

/-- **Theorem 4.3 (`Theorem \ref{4.3}`)** of Hu–Lei (`arXiv:2209.13327`): under homogeneous
Neumann boundary conditions, if `c₁ / c₂ < a₁ / a₂ < b₁ / b₂`, every nontrivial nonnegative
solution converges uniformly on `\bar{Ω}` to the coexistence steady state `(ξ, η)` as `t → ∞`. -/
theorem theorem_4_3_neumann {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0)
    (h1 : p.c₁ / p.c₂ < p.a₁ / p.a₂) (h2 : p.a₁ / p.a₂ < p.b₁ / p.b₂) :
    ∀ x : W, Tendsto (u x) atTop (𝓝 (lvXi p)) ∧ Tendsto (v x) atTop (𝓝 (lvEta p)) := by
  have hnn := lvBoundarySol_nonneg D .neumannInt p hsol hu₀_nn hv₀_nn
  obtain ⟨w₀, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨w₀⟩
  have hdet_pos : 0 < lvDet p := by
    have := (div_lt_div_iff₀ p.hc₂ p.hb₂).mp (h1.trans h2)
    rw [lvDet_def]; linarith
  have hxi_num : 0 < p.a₁ * p.c₂ - p.a₂ * p.c₁ := by
    have := (div_lt_div_iff₀ p.hc₂ p.ha₂).mp h1; linarith
  have heta_num : 0 < p.a₂ * p.b₁ - p.a₁ * p.b₂ := by
    have := (div_lt_div_iff₀ p.ha₂ p.hb₂).mp h2; linarith
  have hxi_pos : 0 < lvXi p := div_pos hxi_num hdet_pos
  have heta_pos : 0 < lvEta p := div_pos heta_num hdet_pos
  obtain ⟨heq1, heq2⟩ := lvXi_lvEta_eqs p hdet_pos.ne'
  have h1' : p.a₂ < (p.c₂ / p.c₁) * p.a₁ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ p.hc₁]; linarith
  have h2' : p.a₁ < (p.b₁ / p.b₂) * p.a₂ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ p.hb₂]; linarith
  obtain ⟨ε, hε_pos, hε_1, hε_2⟩ :=
    exists_lt_of_pos_of_pos (sub_pos.mpr h1') (sub_pos.mpr h2')
  have hε_c2 : (p.c₁ / p.c₂) * (p.a₂ + ε) < p.a₁ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ p.hc₂]
    have hlt := lt_sub_iff_add_lt'.mp hε_1
    rw [div_mul_eq_mul_div, lt_div_iff₀ p.hc₁] at hlt; linarith
  have hε_b2 : (p.b₂ / p.b₁) * (p.a₁ + ε) < p.a₂ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ p.hb₁]
    have hlt := lt_sub_iff_add_lt'.mp hε_2
    rw [div_mul_eq_mul_div, lt_div_iff₀ p.hb₂] at hlt; linarith
  obtain ⟨t₀, _, ht₀⟩ :=
    eventually_lvBoundarySol_lt_add D rfl p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt hε_pos
  let t₁ : ℝ := t₀ + 1
  have ht₁_pos : 0 < t₁ := by linarith
  have hpos_t₁ : ∀ x : W, 0 < u x t₁ ∧ 0 < v x t₁ := fun x ↦
    lvBoundarySol_pos_neumann D rfl p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt x t₁ ht₁_pos
  have hup_t₁ : ∀ x : W, u x t₁ < (p.a₁ + ε) / p.b₁ ∧ v x t₁ < (p.a₂ + ε) / p.c₂ := fun x ↦
    ht₀ x t₁ (by linarith)
  let u_min := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ u x t₁)
  let v_min := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ v x t₁)
  have hu_min_pos : 0 < u_min := (Finset.lt_inf'_iff _).mpr fun x _ ↦ (hpos_t₁ x).1
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff _).mpr fun x _ ↦ (hpos_t₁ x).2
  let Bσ := min (min (p.b₁ * lvXi p) (p.c₂ * lvEta p))
    (min (min (p.b₁ * u_min) (p.c₂ * v_min))
      (min (p.a₂ - (p.b₂ / p.b₁) * (p.a₁ + ε)) (p.a₁ - (p.c₁ / p.c₂) * (p.a₂ + ε))))
  have hBσ_pos : 0 < Bσ :=
    lt_min (lt_min (mul_pos p.hb₁ hxi_pos) (mul_pos p.hc₂ heta_pos))
      (lt_min (lt_min (mul_pos p.hb₁ hu_min_pos) (mul_pos p.hc₂ hv_min_pos))
        (lt_min (sub_pos.mpr hε_b2) (sub_pos.mpr hε_c2)))
  let σ := Bσ / 2
  have hσ_pos : 0 < σ := half_pos hBσ_pos
  have hσ_lt : σ < Bσ := half_lt_self hBσ_pos
  have hσ_xi : σ < p.b₁ * lvXi p :=
    hσ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσ_eta : σ < p.c₂ * lvEta p :=
    hσ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσ_u : σ < p.b₁ * u_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hσ_v : σ < p.c₂ * v_min :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hσ_b : σ < p.a₂ - (p.b₂ / p.b₁) * (p.a₁ + ε) :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_c : σ < p.a₁ - (p.c₁ / p.c₂) * (p.a₂ + ε) :=
    hσ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let A₁ := p.a₁ + ε - p.b₁ * lvXi p
  let B₁ := p.b₁ * lvXi p - σ
  let A₂ := p.a₂ + ε - p.c₂ * lvEta p
  let B₂ := p.c₂ * lvEta p - σ
  have hA₁_pos : 0 < A₁ := by
    have : 0 < p.c₁ * lvEta p := mul_pos p.hc₁ heta_pos
    dsimp only [A₁]; linarith
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; linarith
  have hA₂_pos : 0 < A₂ := by
    have : 0 < p.b₂ * lvXi p := mul_pos p.hb₂ hxi_pos
    dsimp only [A₂]; linarith
  have hB₂_pos : 0 < B₂ := by dsimp only [B₂]; linarith
  let q₁ := σ * (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) / B₂
  let q₂ := p.b₁ * lvXi p * ((p.c₁ / p.c₂) * σ + ε) / A₁
  let q₃ := σ * (p.a₁ - σ - (p.c₁ / p.c₂) * (p.a₂ + ε)) / B₁
  let q₄ := p.c₂ * lvEta p * ((p.b₂ / p.b₁) * σ + ε) / A₂
  have hqB_pos : 0 < min (min q₁ q₂) (min q₃ q₄) := by
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
    · exact div_pos (mul_pos hσ_pos (by linarith)) hB₂_pos
    · exact div_pos (mul_pos (mul_pos p.hb₁ hxi_pos) (by positivity [p.hc₁, p.hc₂])) hA₁_pos
    · exact div_pos (mul_pos hσ_pos (by linarith)) hB₁_pos
    · exact div_pos (mul_pos (mul_pos p.hc₂ heta_pos) (by positivity [p.hb₂, p.hb₁])) hA₂_pos
  let q := min (min q₁ q₂) (min q₃ q₄) / 2
  have hq_pos : 0 < q := half_pos hqB_pos
  have hq_lt : q < min (min q₁ q₂) (min q₃ q₄) := half_lt_self hqB_pos
  have hq_1 : q * B₂ ≤ σ * (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) :=
    (le_div_iff₀ hB₂_pos).mp (hq_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hq_2 : q * A₁ ≤ p.b₁ * lvXi p * ((p.c₁ / p.c₂) * σ + ε) :=
    (le_div_iff₀ hA₁_pos).mp (hq_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hq_3 : q * B₁ ≤ σ * (p.a₁ - σ - (p.c₁ / p.c₂) * (p.a₂ + ε)) :=
    (le_div_iff₀ hB₁_pos).mp (hq_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq_4 : q * A₂ ≤ p.c₂ * lvEta p * ((p.b₂ / p.b₁) * σ + ε) :=
    (le_div_iff₀ hA₂_pos).mp (hq_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let uBar := expShift (lvXi p) (A₁ / p.b₁) q t₁
  let uUnder := expShift (lvXi p) (-(B₁ / p.b₁)) q t₁
  let vBar := expShift (lvEta p) (A₂ / p.c₂) q t₁
  let vUnder := expShift (lvEta p) (-(B₂ / p.c₂)) q t₁
  have hsand := neumann_ode_sandwich_Ici D p hsol hnn ht₁_pos.le uBar uUnder vBar vUnder
    (fun t ↦ -q * (A₁ / p.b₁) * Real.exp (-q * (t - t₁)))
    (fun t ↦ -q * (-(B₁ / p.b₁)) * Real.exp (-q * (t - t₁)))
    (fun t ↦ -q * (A₂ / p.c₂) * Real.exp (-q * (t - t₁)))
    (fun t ↦ -q * (-(B₂ / p.c₂)) * Real.exp (-q * (t - t₁)))
    (isTimeC1Ici_expShift _ _ _ _ _) (isTimeC1Ici_expShift _ _ _ _ _)
    (isTimeC1Ici_expShift _ _ _ _ _) (isTimeC1Ici_expShift _ _ _ _ _)
    (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t) (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t)
    (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t) (fun t _ ↦ hasDerivAt_expShift _ _ _ _ t)
    (fun t ht ↦ by
      dsimp only [uUnder]; simp only [expShift_def]
      have hE_le : Real.exp (-q * (t - t₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have h1 : -(B₁ / p.b₁) * 1 ≤ -(B₁ / p.b₁) * Real.exp (-q * (t - t₁)) :=
        mul_le_mul_of_nonpos_left hE_le (by
          have := div_nonneg hB₁_pos.le p.hb₁.le; linarith)
      have hid : lvXi p + -(B₁ / p.b₁) * 1 = σ / p.b₁ := by
        dsimp only [B₁]; field_simp [p.hb₁.ne']; ring
      linarith [div_pos hσ_pos p.hb₁])
    (fun t _ ↦ by
      dsimp only [uUnder, uBar]; simp only [expShift_def]
      have hE_pos : 0 ≤ Real.exp (-q * (t - t₁)) := (Real.exp_pos _).le
      have h1 : -(B₁ / p.b₁) ≤ A₁ / p.b₁ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) p.hb₁.le
      have h2 : -(B₁ / p.b₁) * Real.exp (-q * (t - t₁)) ≤
          (A₁ / p.b₁) * Real.exp (-q * (t - t₁)) :=
        mul_le_mul_of_nonneg_right h1 hE_pos
      linarith)
    (fun t ht ↦ by
      dsimp only [vUnder]; simp only [expShift_def]
      have hE_le : Real.exp (-q * (t - t₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have h1 : -(B₂ / p.c₂) * 1 ≤ -(B₂ / p.c₂) * Real.exp (-q * (t - t₁)) :=
        mul_le_mul_of_nonpos_left hE_le (by
          have := div_nonneg hB₂_pos.le p.hc₂.le; linarith)
      have hid : lvEta p + -(B₂ / p.c₂) * 1 = σ / p.c₂ := by
        dsimp only [B₂]; field_simp [p.hc₂.ne']; ring
      linarith [div_pos hσ_pos p.hc₂])
    (fun t _ ↦ by
      dsimp only [vUnder, vBar]; simp only [expShift_def]
      have hE_pos : 0 ≤ Real.exp (-q * (t - t₁)) := (Real.exp_pos _).le
      have h1 : -(B₂ / p.c₂) ≤ A₂ / p.c₂ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) p.hc₂.le
      have h2 : -(B₂ / p.c₂) * Real.exp (-q * (t - t₁)) ≤
          (A₂ / p.c₂) * Real.exp (-q * (t - t₁)) :=
        mul_le_mul_of_nonneg_right h1 hE_pos
      linarith)
    (fun t _ ↦ by
      dsimp only [uBar, vUnder]; simp only [expShift_def]
      set E := Real.exp (-q * (t - t₁))
      have hE_pos : 0 < E := Real.exp_pos _
      have hbr : p.a₁ - p.b₁ * (lvXi p + A₁ / p.b₁ * E) -
          p.c₁ * (lvEta p + -(B₂ / p.c₂) * E) =
          -((p.c₁ / p.c₂) * σ + ε) * E := by
        dsimp only [A₁, B₂]
        rw [← heq1]
        field_simp [p.hb₁.ne', p.hc₂.ne']; ring
      rw [hbr]
      have huB_ge : lvXi p ≤ lvXi p + A₁ / p.b₁ * E := by
        have : 0 ≤ A₁ / p.b₁ * E := by positivity [p.hb₁]
        linarith
      calc (lvXi p + A₁ / p.b₁ * E) * (-((p.c₁ / p.c₂) * σ + ε) * E)
          ≤ lvXi p * (-((p.c₁ / p.c₂) * σ + ε) * E) :=
            mul_le_mul_of_nonpos_right huB_ge (by
              have : 0 ≤ ((p.c₁ / p.c₂) * σ + ε) * E := by positivity [p.hc₁, p.hc₂]
              linarith)
        _ = -(p.b₁ * lvXi p * ((p.c₁ / p.c₂) * σ + ε)) * (E / p.b₁) := by
            field_simp [p.hb₁.ne']
        _ ≤ -(q * A₁) * (E / p.b₁) :=
            mul_le_mul_of_nonneg_right (neg_le_neg hq_2) (div_nonneg hE_pos.le p.hb₁.le)
        _ = -q * (A₁ / p.b₁) * E := by ring)
    (fun t ht ↦ by
      dsimp only [uUnder, vBar]; simp only [expShift_def]
      set E := Real.exp (-q * (t - t₁))
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_le : E ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hbr : p.a₁ - p.b₁ * (lvXi p + -(B₁ / p.b₁) * E) -
          p.c₁ * (lvEta p + A₂ / p.c₂ * E) =
          (p.a₁ - σ - (p.c₁ / p.c₂) * (p.a₂ + ε)) * E := by
        dsimp only [B₁, A₂]
        rw [← heq1]
        field_simp [p.hb₁.ne', p.hc₂.ne']; ring
      rw [hbr]
      have huU_ge : σ / p.b₁ ≤ lvXi p + -(B₁ / p.b₁) * E := by
        have h1 : -(B₁ / p.b₁) * 1 ≤ -(B₁ / p.b₁) * E :=
          mul_le_mul_of_nonpos_left hE_le (by
            have := div_nonneg hB₁_pos.le p.hb₁.le; linarith)
        have hid : lvXi p + -(B₁ / p.b₁) * 1 = σ / p.b₁ := by
          dsimp only [B₁]; field_simp [p.hb₁.ne']; ring
        linarith
      calc -q * (-(B₁ / p.b₁)) * E = (q * B₁) * (E / p.b₁) := by ring
        _ ≤ (σ * (p.a₁ - σ - (p.c₁ / p.c₂) * (p.a₂ + ε))) * (E / p.b₁) :=
            mul_le_mul_of_nonneg_right hq_3 (div_nonneg hE_pos.le p.hb₁.le)
        _ = (σ / p.b₁) * ((p.a₁ - σ - (p.c₁ / p.c₂) * (p.a₂ + ε)) * E) := by ring
        _ ≤ (lvXi p + -(B₁ / p.b₁) * E) *
            ((p.a₁ - σ - (p.c₁ / p.c₂) * (p.a₂ + ε)) * E) :=
            mul_le_mul_of_nonneg_right huU_ge (mul_nonneg (by linarith) hE_pos.le))
    (fun t _ ↦ by
      dsimp only [vBar, uUnder]; simp only [expShift_def]
      set E := Real.exp (-q * (t - t₁))
      have hE_pos : 0 < E := Real.exp_pos _
      have hbr : p.a₂ - p.b₂ * (lvXi p + -(B₁ / p.b₁) * E) -
          p.c₂ * (lvEta p + A₂ / p.c₂ * E) =
          -((p.b₂ / p.b₁) * σ + ε) * E := by
        dsimp only [B₁, A₂]
        rw [← heq2]
        field_simp [p.hb₁.ne', p.hc₂.ne']; ring
      rw [hbr]
      have hvB_ge : lvEta p ≤ lvEta p + A₂ / p.c₂ * E := by
        have : 0 ≤ A₂ / p.c₂ * E := by positivity [p.hc₂]
        linarith
      calc (lvEta p + A₂ / p.c₂ * E) * (-((p.b₂ / p.b₁) * σ + ε) * E)
          ≤ lvEta p * (-((p.b₂ / p.b₁) * σ + ε) * E) :=
            mul_le_mul_of_nonpos_right hvB_ge (by
              have : 0 ≤ ((p.b₂ / p.b₁) * σ + ε) * E := by positivity [p.hb₂, p.hb₁]
              linarith)
        _ = -(p.c₂ * lvEta p * ((p.b₂ / p.b₁) * σ + ε)) * (E / p.c₂) := by
            field_simp [p.hc₂.ne']
        _ ≤ -(q * A₂) * (E / p.c₂) :=
            mul_le_mul_of_nonneg_right (neg_le_neg hq_4) (div_nonneg hE_pos.le p.hc₂.le)
        _ = -q * (A₂ / p.c₂) * E := by ring)
    (fun t ht ↦ by
      dsimp only [vUnder, uBar]; simp only [expShift_def]
      set E := Real.exp (-q * (t - t₁))
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_le : E ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hbr : p.a₂ - p.b₂ * (lvXi p + A₁ / p.b₁ * E) -
          p.c₂ * (lvEta p + -(B₂ / p.c₂) * E) =
          (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) * E := by
        dsimp only [A₁, B₂]
        rw [← heq2]
        field_simp [p.hb₁.ne', p.hc₂.ne']; ring
      rw [hbr]
      have hvU_ge : σ / p.c₂ ≤ lvEta p + -(B₂ / p.c₂) * E := by
        have h1 : -(B₂ / p.c₂) * 1 ≤ -(B₂ / p.c₂) * E :=
          mul_le_mul_of_nonpos_left hE_le (by
            have := div_nonneg hB₂_pos.le p.hc₂.le; linarith)
        have hid : lvEta p + -(B₂ / p.c₂) * 1 = σ / p.c₂ := by
          dsimp only [B₂]; field_simp [p.hc₂.ne']; ring
        linarith
      calc -q * (-(B₂ / p.c₂)) * E = (q * B₂) * (E / p.c₂) := by ring
        _ ≤ (σ * (p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε))) * (E / p.c₂) :=
            mul_le_mul_of_nonneg_right hq_1 (div_nonneg hE_pos.le p.hc₂.le)
        _ = (σ / p.c₂) * ((p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) * E) := by ring
        _ ≤ (lvEta p + -(B₂ / p.c₂) * E) *
            ((p.a₂ - σ - (p.b₂ / p.b₁) * (p.a₁ + ε)) * E) :=
            mul_le_mul_of_nonneg_right hvU_ge (mul_nonneg (by linarith) hE_pos.le))
    (fun x ↦ by
      dsimp only [uUnder, uBar]
      refine ⟨?_, ?_⟩
      · rw [expShift_at_t₀]
        have hid : lvXi p + -(B₁ / p.b₁) = σ / p.b₁ := by
          dsimp only [B₁]; field_simp [p.hb₁.ne']; ring
        rw [hid]
        have : σ < p.b₁ * u x t₁ := hσ_u.trans_le (mul_le_mul_of_nonneg_left
          (Finset.inf'_le _ (Finset.mem_univ x)) p.hb₁.le)
        exact ((div_lt_iff₀ p.hb₁).mpr (by linarith)).le
      · rw [expShift_at_t₀]
        have hid : lvXi p + A₁ / p.b₁ = (p.a₁ + ε) / p.b₁ := by
          dsimp only [A₁]; field_simp [p.hb₁.ne']; ring
        rw [hid]; exact (hup_t₁ x).1.le)
    (fun x ↦ by
      dsimp only [vUnder, vBar]
      refine ⟨?_, ?_⟩
      · rw [expShift_at_t₀]
        have hid : lvEta p + -(B₂ / p.c₂) = σ / p.c₂ := by
          dsimp only [B₂]; field_simp [p.hc₂.ne']; ring
        rw [hid]
        have : σ < p.c₂ * v x t₁ := hσ_v.trans_le (mul_le_mul_of_nonneg_left
          (Finset.inf'_le _ (Finset.mem_univ x)) p.hc₂.le)
        exact ((div_lt_iff₀ p.hc₂).mpr (by linarith)).le
      · rw [expShift_at_t₀]
        have hid : lvEta p + A₂ / p.c₂ = (p.a₂ + ε) / p.c₂ := by
          dsimp only [A₂]; field_simp [p.hc₂.ne']; ring
        rw [hid]; exact (hup_t₁ x).2.le)
  intro x
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_expShift_atTop hq_pos t₁) (tendsto_expShift_atTop hq_pos t₁)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).1.1)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_expShift_atTop hq_pos t₁) (tendsto_expShift_atTop hq_pos t₁)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).2.1)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hsand x t ht).2.2)⟩

end NeumannExclusion

end Papers.arxiv_2209_13327
