/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07003.ExpectedDescent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Convergence Rate and Iteration Complexity

Proof of Theorem 1 (`\label{thm1}`, `\eqref{result3}`) and Corollary 1 for
`arXiv:2205.07003`, establishing the $\mathcal{O}(1/t^2) + \mathcal{O}(1/t)$ mean-squared Bregman
convergence rate and $\mathcal{O}(\epsilon^{-1/2} + \epsilon^{-1})$ communication/iteration
complexity of Algorithm 1 under strongly monotone pseudo-gradients.

## Main declarations

- Rate constants: `thmC1`, `thmC1_def`, `thmC2`, `thmC2_def`, `thmCe`, `thmCe_def`.
- Main convergence rate & complexity: `theorem1_optimal_convergence_rate`,
  `corollary1_iteration_complexity`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003`):
  - Section 3.2 & Section 4.4 (`\label{thm1}`, `\eqref{result3}`, `\eqref{def-C1}`,
    `\eqref{def-C2}`): `thmC1`, `thmC2`, `thmCe`,
    `theorem1_optimal_convergence_rate`, `corollary1_iteration_complexity`.
-/

public section

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2205_07003

/-! ### 1. Optimal Step-Size Schedules and Geometric Series Bounds -/

section SchedulesAndSeries

private lemma validGraph_one_sub_eta_pos {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) :
    0 < 1 - η / (4 * (N : ℝ) ^ 2) := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgraph.one_le_N
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN
  have hden : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
  have hdiv : η / (4 * (N : ℝ) ^ 2) < 1 := by
    rw [div_lt_one hden]; linarith [hgraph.eta_lt_one]
  linarith

private lemma validGraph_nedicTheta_pos {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) :
    0 < nedicTheta N η :=
  zpow_pos (validGraph_one_sub_eta_pos hgraph) (-2)

private lemma validGraph_nedicBeta_pos {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) :
    0 < nedicBeta N η B :=
  Real.rpow_pos_of_pos (validGraph_one_sub_eta_pos hgraph) _

private lemma validGraph_nedicBeta_lt_one {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) :
    nedicBeta N η B < 1 := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgraph.one_le_N
  have hB : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hgraph.one_le_B
  have hlt : 1 - η / (4 * (N : ℝ) ^ 2) < 1 := by
    have : 0 < η / (4 * (N : ℝ) ^ 2) := div_pos hgraph.eta_pos (by positivity)
    linarith
  exact Real.rpow_lt_one (validGraph_one_sub_eta_pos hgraph).le hlt (div_pos zero_lt_one hB)

private lemma validGraph_consensusConstant_nonneg {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) {MH : ℝ} (hMH : 0 ≤ MH) :
    0 ≤ consensusConstant N η B MH := by
  have hθ := (validGraph_nedicTheta_pos hgraph).le
  have hβ : 0 < 1 - nedicBeta N η B := sub_pos.mpr (validGraph_nedicBeta_lt_one hgraph)
  have hcc_eq : consensusConstant N η B MH =
      nedicTheta N η * MH + 2 * nedicTheta N η * MH / (1 - nedicBeta N η B) := rfl
  rw [hcc_eq]
  positivity

private lemma gradBound_nonneg {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ} {R : ℝ}
    (hgraph : IsValidGraphSequence W η B) (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf R) (j : Fin N) :
    0 ≤ gradBound X f η B Lf j := by
  have hC_nn := validGraph_consensusConstant_nonneg hgraph (totalStrategyBound_nonneg hgame)
  have hgb_eq : gradBound X f η B Lf j =
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X) * Lf j +
        sSup ((fun z ↦ ‖pseudoGradComponent f z j‖) '' jointStrategySet X) := rfl
  rw [hgb_eq]
  have hx0 : WithLp.toLp 2 (fun l ↦ (hgame.nonempty l).some) ∈ jointStrategySet X :=
    fun l ↦ (hgame.nonempty l).some_mem
  have hpg : 0 ≤ sSup ((fun z ↦ ‖pseudoGradComponent f z j‖) '' jointStrategySet X) := by
    by_cases hb : BddAbove ((fun z ↦ ‖pseudoGradComponent f z j‖) '' jointStrategySet X)
    · exact (norm_nonneg _).trans (le_csSup hb ⟨_, hx0, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb]
  have := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hC_nn) (hlip.Lf_nonneg j)
  linarith

private lemma sum_geom_zero_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), β ^ s ≤ 1 / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hid : (1 - β) * ∑ s ∈ Finset.range (n + 1), β ^ s = 1 - β ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpow : 0 ≤ β ^ (n + 1) := pow_nonneg hβ0 _
  rw [le_div_iff₀ h1β, mul_comm]
  linarith

private lemma sum_geom_one_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, β ^ k ≤ β / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hid : (1 - β) * ∑ k ∈ Finset.Icc 1 t, β ^ k = β - β ^ (t + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      ring
  have hpow : 0 ≤ β ^ (t + 1) := pow_nonneg hβ0 _
  rw [le_div_iff₀ h1β, mul_comm]
  linarith

private lemma sum_mul_geom_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, (k : ℝ) * β ^ k ≤ β / (1 - β) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hid : (1 - β) * ∑ k ∈ Finset.Icc 1 t, (k : ℝ) * β ^ k =
      (∑ k ∈ Finset.Icc 1 t, β ^ k) - (t : ℝ) * β ^ (t + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add, ih]
      push_cast
      ring
  have hpow : 0 ≤ (t : ℝ) * β ^ (t + 1) := mul_nonneg (Nat.cast_nonneg t) (pow_nonneg hβ0 _)
  have hg := sum_geom_one_le hβ0 hβ1 t
  rw [le_div_iff₀ (sq_pos_of_pos h1β), mul_comm]
  calc (1 - β) ^ 2 * ∑ k ∈ Finset.Icc 1 t, (k : ℝ) * β ^ k
      = ((1 - β) * ∑ k ∈ Finset.Icc 1 t, (k : ℝ) * β ^ k) * (1 - β) := by ring
    _ ≤ (∑ k ∈ Finset.Icc 1 t, β ^ k) * (1 - β) :=
        mul_le_mul_of_nonneg_right (by linarith) h1β.le
    _ ≤ (β / (1 - β)) * (1 - β) := mul_le_mul_of_nonneg_right hg h1β.le
    _ = β := div_mul_cancel₀ β h1β.ne'

private lemma sum_mul_geom_zero_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (s : ℝ) * β ^ s ≤ β / (1 - β) ^ 2 := by
  have heq : ∑ s ∈ Finset.range (n + 1), (s : ℝ) * β ^ s =
      ∑ s ∈ Finset.Icc 1 n, (s : ℝ) * β ^ s := by
    have hnot : 0 ∉ Finset.Icc 1 n := by simp
    have hreg : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hreg, Finset.sum_insert hnot]
    simp
  rw [heq]
  exact sum_mul_geom_le hβ0 hβ1 n

private lemma schedule_rela1 {c₀ μ : ℝ} {θ α lam : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀)
    (hθ : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    (hlam : ∀ k, lam k = ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    θ (k + 1) * α (k + 1) * lam (k + 1) = θ k * α k := by
  rw [hθ (k + 1) (by omega), hθ k hk, hα, hα, hlam]
  push_cast
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) + c₀
  have ha : 5 ≤ a := by dsimp [a]; linarith
  have h1 : a + 1 + 1 = a + 2 := by ring
  have h3 : a + 1 - 1 = a := by ring
  have h5 : a + 1 - 2 = a - 1 := by ring
  have h6 : (k : ℝ) + 1 + c₀ = a + 1 := by dsimp [a]; ring
  rw [h6, h1, h3, h5]
  field_simp [hμ.ne', show a - 1 ≠ 0 by linarith, show a ≠ 0 by linarith,
    show a + 2 ≠ 0 by linarith]

private lemma schedule_rela2 {c₀ L μ : ℝ} {θ α lam : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀) (hL : L = μ * c₀ / 4)
    (hθ : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    (hlam : ∀ k, lam k = ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2)))
    {k : ℕ} (hk : 2 ≤ k) :
    16 * α k ^ 2 * lam k ^ 2 * L ^ 2 * θ k ≤ θ (k - 1) := by
  have hk_ge1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ k - 1 := by omega
  rw [hθ k hk_ge1, hθ (k - 1) hm1, hα, hlam, hL]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk_ge1]
  rw [hcast]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) + c₀
  have ha : 6 ≤ a := by dsimp [a]; linarith
  have hsub1 : (k : ℝ) - 1 + c₀ + 1 = a := by dsimp [a]; ring
  have hsub2 : (k : ℝ) - 1 + c₀ = a - 1 := by dsimp [a]; ring
  rw [hsub1, hsub2]
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a - 2 := by linarith
  have hden : 0 < (μ * (a - 1)) ^ 2 * ((a + 1) * (a - 2)) ^ 2 * 4 ^ 2 := by positivity
  have hrew : 16 * (1 / (μ * (a - 1))) ^ 2 * ((a - 1) ^ 2 / ((a + 1) * (a - 2))) ^ 2 *
      (μ * c₀ / 4) ^ 2 * ((a + 1) * a) =
      ((a - 1) ^ 2 * c₀ ^ 2 * a) / ((a + 1) * (a - 2) ^ 2) := by
    field_simp [hμ.ne', ha1.ne', show a + 1 ≠ 0 by linarith, ha2.ne']
    ring
  rw [hrew, div_le_iff₀ (by positivity)]
  have hc₀_le : c₀ ≤ a - 2 := by dsimp [a]; linarith
  have hsq_le : c₀ ^ 2 ≤ (a - 2) ^ 2 := by nlinarith
  have hlin_le : (a - 1) * c₀ ^ 2 ≤ (a + 1) * (a - 2) ^ 2 := by nlinarith
  nlinarith [mul_pos ha1 (show 0 < a by linarith)]

private lemma schedule_theta_step {c₀ μ : ℝ} {θ α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀)
    (hθ : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    {k : ℕ} (hk : 2 ≤ k) :
    θ k ≤ θ (k - 1) * (2 * μ * α (k - 1) + 1) := by
  have hk_ge1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ k - 1 := by omega
  rw [hθ k hk_ge1, hθ (k - 1) hm1, hα]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk_ge1]
  rw [hcast]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) + c₀
  have ha : 6 ≤ a := by dsimp [a]; linarith
  have hsub1 : (k : ℝ) - 1 + c₀ + 1 = a := by dsimp [a]; ring
  have hsub2 : (k : ℝ) - 1 + c₀ = a - 1 := by dsimp [a]; ring
  have hsub3 : a - 1 - 1 = a - 2 := by ring
  rw [hsub1, hsub2, hsub3]
  have h1 : 2 * μ * (1 / (μ * (a - 2))) + 1 = a / (a - 2) := by
    field_simp [hμ.ne', show a - 2 ≠ 0 by linarith]
    ring
  rw [h1, ← mul_div_assoc, le_div_iff₀ (show 0 < a - 2 by linarith)]
  nlinarith

private lemma schedule_alpha_sq_le {c₀ L μ : ℝ} {α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀) (hL : L = μ * c₀ / 4)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    8 * L ^ 2 * α k ^ 2 ≤ 1 := by
  rw [hα, hL]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) + c₀
  have ha : 5 ≤ a := by dsimp [a]; linarith
  have h1 : 0 < a - 1 := by linarith
  have hrew : 8 * (μ * c₀ / 4) ^ 2 * (1 / (μ * (a - 1))) ^ 2 =
      c₀ ^ 2 / (2 * (a - 1) ^ 2) := by
    field_simp [hμ.ne', h1.ne']
    ring
  rw [hrew, div_le_one (by positivity)]
  nlinarith

private lemma schedule_theta_alpha_sq_le {c₀ μ : ℝ} {θ α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀)
    (hθ : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    {t : ℕ} (ht : 1 ≤ t) :
    θ t * α t ^ 2 ≤ 2 / μ ^ 2 := by
  rw [hθ t ht, hα]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set a : ℝ := (t : ℝ) + c₀
  have ha : 5 ≤ a := by dsimp [a]; linarith
  have h1 : 0 < a - 1 := by linarith
  have hrew : (a + 1) * a * (1 / (μ * (a - 1))) ^ 2 =
      ((a + 1) * a) / (μ ^ 2 * (a - 1) ^ 2) := by
    field_simp [hμ.ne', h1.ne']
  rw [hrew, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hμ)]
  have hpoly : (a + 1) * a ≤ 2 * (a - 1) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpoly (sq_nonneg μ)
  linarith only [hmul]

private lemma schedule_theta_alpha_le {c₀ μ : ℝ} {θ α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀)
    (hθ : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    θ k * α k ≤ 2 / (μ ^ 2 * α k) := by
  rw [hθ k hk, hα]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) + c₀
  have ha : 5 ≤ a := by dsimp [a]; linarith
  have h2 : 0 < a - 1 := by linarith
  have h1 : 2 / (μ ^ 2 * (1 / (μ * (a - 1)))) = 2 * (a - 1) / μ := by
    field_simp [hμ.ne']
  have hrew : (a + 1) * a * (1 / (μ * (a - 1))) = ((a + 1) * a) / (μ * (a - 1)) := by ring
  rw [h1, hrew, div_le_div_iff₀ (by positivity) hμ]
  have hpoly : (a + 1) * a ≤ 2 * (a - 1) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpoly hμ.le
  linarith only [hmul]

private lemma schedule_sum_lam_sq_le {c₀ μ : ℝ} {θ α lam : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀)
    (hθ : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    (hlam : ∀ k, lam k = ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2)))
    (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 ≤ 2 * (t : ℝ) / μ ^ 2 := by
  have hterm : ∀ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 ≤ 2 / μ ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hθ k hk1, hα, hlam]
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    set a : ℝ := (k : ℝ) + c₀
    have ha : 5 ≤ a := by dsimp [a]; linarith
    have h1 : 0 < a - 1 := by linarith
    have ha2 : 0 < a - 2 := by linarith
    have hrew : (a + 1) * a * (1 / (μ * (a - 1))) ^ 2 * ((a - 1) ^ 2 / ((a + 1) * (a - 2))) ^ 2 =
        (a * (a - 1) ^ 2) / (μ ^ 2 * (a + 1) * (a - 2) ^ 2) := by
      field_simp [hμ.ne', h1.ne', show a + 1 ≠ 0 by linarith, ha2.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hμ)]
    have hpoly : a * (a - 1) ^ 2 ≤ 2 * (a + 1) * (a - 2) ^ 2 := by
      nlinarith [sq_nonneg (a - 5)]
    have hmul := mul_le_mul_of_nonneg_right hpoly (sq_nonneg μ)
    linarith only [hmul]
  calc ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2
      ≤ ∑ _ ∈ Finset.Icc 1 t, 2 / μ ^ 2 := Finset.sum_le_sum hterm
    _ = (t : ℝ) * (2 / μ ^ 2) := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ = 2 * (t : ℝ) / μ ^ 2 := by ring

private lemma schedule_geom_beta2_le {c₀ μ β : ℝ} {α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1))) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, β ^ k / α k ≤
      μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2 := by
  have heq : ∑ k ∈ Finset.Icc 1 t, β ^ k / α k =
      μ * (c₀ - 1) * ∑ k ∈ Finset.Icc 1 t, β ^ k +
        μ * ∑ k ∈ Finset.Icc 1 t, (k : ℝ) * β ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hα]; field_simp [hμ.ne']; ring
  rw [heq]
  have hμc : 0 ≤ μ * (c₀ - 1) := mul_nonneg hμ.le (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (sum_geom_one_le hβ0 hβ1 t) hμc
  have h2 := mul_le_mul_of_nonneg_left (sum_mul_geom_le hβ0 hβ1 t) hμ.le
  have hr1 : μ * (c₀ - 1) * (β / (1 - β)) = μ * β * (c₀ - 1) / (1 - β) := by ring
  have hr2 : μ * (β / (1 - β) ^ 2) = μ * β / (1 - β) ^ 2 := by ring
  linarith

private lemma schedule_geom_beta2_prev_le {c₀ μ β : ℝ} {α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1))) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, β ^ (k - 1) / α k ≤
      μ * (c₀ - 1) / (1 - β) + μ / (1 - β) ^ 2 := by
  refine le_of_mul_le_mul_left ?_ hβ0
  have hmul_lhs : β * ∑ k ∈ Finset.Icc 1 t, β ^ (k - 1) / α k =
      ∑ k ∈ Finset.Icc 1 t, β ^ k / α k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : β * β ^ (k - 1) = β ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    calc β * (β ^ (k - 1) / α k) = (β * β ^ (k - 1)) / α k := by ring
      _ = β ^ k / α k := by rw [hpow]
  have hmul_rhs : β * (μ * (c₀ - 1) / (1 - β) + μ / (1 - β) ^ 2) =
      μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2 := by ring
  rw [hmul_lhs, hmul_rhs]
  exact schedule_geom_beta2_le hμ hc₀ hβ0.le hβ1 hα t

private lemma schedule_geom_beta3_le {c₀ μ β : ℝ} {α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1))) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, (1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1) ≤
      (2 - β) * (t : ℝ) / (1 - β) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hinner : ∀ k ∈ Finset.Icc 1 t,
      (1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1) ≤ (2 - β) / (1 - β) ^ 2 := by
    intro k hk
    rw [Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.Icc 1 k,
        (1 / α k) * (β ^ (k - s) * α (s - 1)) ≤
          2 * β ^ (k - s) + ((k - s : ℕ) : ℝ) * β ^ (k - s) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
      rw [hα, hα]
      have hcast1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs1]; push_cast; ring
      have hcast2 : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := Nat.cast_sub hsk
      rw [hcast1, hcast2]
      have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hkr : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
      have hratio : ((k : ℝ) + c₀ - 1) / ((s : ℝ) - 1 + c₀ - 1) ≤ 2 + ((k : ℝ) - (s : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h1 : 1 / (1 / (μ * ((k : ℝ) + c₀ - 1))) *
          (β ^ (k - s) * (1 / (μ * ((s : ℝ) - 1 + c₀ - 1)))) =
          (((k : ℝ) + c₀ - 1) / ((s : ℝ) - 1 + c₀ - 1)) * β ^ (k - s) := by
        field_simp [hμ.ne', show (s : ℝ) - 1 + c₀ - 1 ≠ 0 by linarith]
      rw [h1]
      nlinarith [pow_nonneg hβ0 (k - s)]
    have hsum_s : ∑ s ∈ Finset.Icc 1 k, (2 * β ^ (k - s) + ((k - s : ℕ) : ℝ) * β ^ (k - s)) =
        2 * ∑ r ∈ Finset.range k, β ^ r + ∑ r ∈ Finset.range k, (r : ℝ) * β ^ r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_bij (fun s _ ↦ k - s) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨k - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro _ _; rfl
      · refine Finset.sum_bij (fun s _ ↦ k - s) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨k - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro _ _; rfl
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hg1 := sum_geom_zero_le hβ0 hβ1 (k - 1)
    have hg2 := sum_mul_geom_zero_le hβ0 hβ1 (k - 1)
    rw [hk_eq] at hg1 hg2
    have hcomb : 2 * (1 / (1 - β)) + β / (1 - β) ^ 2 = (2 - β) / (1 - β) ^ 2 := by
      field_simp [h1β.ne']; ring
    linarith [Finset.sum_le_sum hterm]
  calc ∑ k ∈ Finset.Icc 1 t, (1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1)
      ≤ ∑ _ ∈ Finset.Icc 1 t, (2 - β) / (1 - β) ^ 2 := Finset.sum_le_sum hinner
    _ = (t : ℝ) * ((2 - β) / (1 - β) ^ 2) := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ = (2 - β) * (t : ℝ) / (1 - β) ^ 2 := by ring

private lemma schedule_geom_beta4_le {c₀ μ β : ℝ} {α : ℕ → ℝ}
    (hμ : 0 < μ) (hc₀ : 4 ≤ c₀) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1))) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t,
        (1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1) ≤
      (t : ℝ) / (1 - β) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hinner : ∀ k ∈ Finset.Icc 1 t,
      (1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1) ≤ 1 / (1 - β) ^ 2 := by
    intro k _
    rw [Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.Icc 1 (k + 1),
        (1 / α k) * (β ^ (k + 1 - s) * α (s - 1)) ≤
          β ^ (k + 1 - s) + ((k + 1 - s : ℕ) : ℝ) * β ^ (k + 1 - s) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsk : s ≤ k + 1 := (Finset.mem_Icc.mp hs).2
      rw [hα, hα]
      have hcast1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs1]; push_cast; ring
      have hcast2 : ((k + 1 - s : ℕ) : ℝ) = (k : ℝ) + 1 - (s : ℝ) := by
        rw [Nat.cast_sub hsk]; push_cast; ring
      rw [hcast1, hcast2]
      have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hkr : (s : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hsk
      have hratio :
          ((k : ℝ) + c₀ - 1) / ((s : ℝ) - 1 + c₀ - 1) ≤ 1 + ((k : ℝ) + 1 - (s : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h1 : 1 / (1 / (μ * ((k : ℝ) + c₀ - 1))) *
          (β ^ (k + 1 - s) * (1 / (μ * ((s : ℝ) - 1 + c₀ - 1)))) =
          (((k : ℝ) + c₀ - 1) / ((s : ℝ) - 1 + c₀ - 1)) * β ^ (k + 1 - s) := by
        field_simp [hμ.ne', show (s : ℝ) - 1 + c₀ - 1 ≠ 0 by linarith]
      rw [h1]
      nlinarith [pow_nonneg hβ0 (k + 1 - s)]
    have hsum_s : ∑ s ∈ Finset.Icc 1 (k + 1),
          (β ^ (k + 1 - s) + ((k + 1 - s : ℕ) : ℝ) * β ^ (k + 1 - s)) =
        ∑ r ∈ Finset.range (k + 1), β ^ r + ∑ r ∈ Finset.range (k + 1), (r : ℝ) * β ^ r := by
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun s _ ↦ k + 1 - s) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨k + 1 - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro _ _; rfl
      · refine Finset.sum_bij (fun s _ ↦ k + 1 - s) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨k + 1 - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro _ _; rfl
    have hg1 := sum_geom_zero_le hβ0 hβ1 k
    have hg2 := sum_mul_geom_zero_le hβ0 hβ1 k
    have hcomb : 1 / (1 - β) + β / (1 - β) ^ 2 = 1 / (1 - β) ^ 2 := by
      field_simp [h1β.ne']; ring
    linarith [Finset.sum_le_sum hterm]
  calc ∑ k ∈ Finset.Icc 1 t,
        (1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1)
      ≤ ∑ _ ∈ Finset.Icc 1 t, 1 / (1 - β) ^ 2 := Finset.sum_le_sum hinner
    _ = (t : ℝ) * (1 / (1 - β) ^ 2) := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ = (t : ℝ) / (1 - β) ^ 2 := by ring

end SchedulesAndSeries

/-! ### 2. Theorem 1 and Corollary 1: Optimal Convergence Rate and Iteration Complexity -/

section MainConvergence

/-- Constant $c_1 = 2 \theta M_H N (1+\beta)\mu\beta\left(\frac{c_0-1}{1-\beta} +
\frac{1}{(1-\beta)^2}\right) \sum_{i=1}^N L_{f_i} M_i$ (`\eqref{def-C1}`). -/
noncomputable def thmC1 {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (Lf : Fin N → ℝ) (L μ η : ℝ) (B : ℕ) : ℝ :=
  2 * nedicTheta N η * totalStrategyBound X * (N : ℝ) * (1 + nedicBeta N η B) * μ *
    nedicBeta N η B * ((4 * L / μ - 1) / (1 - nedicBeta N η B) +
      1 / (1 - nedicBeta N η B) ^ 2) * ∑ i : Fin N, Lf i * playerBound (X i)

theorem thmC1_def {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (Lf : Fin N → ℝ) (L μ η : ℝ) (B : ℕ) :
    thmC1 X Lf L μ η B =
      2 * nedicTheta N η * totalStrategyBound X * (N : ℝ) * (1 + nedicBeta N η B) * μ *
        nedicBeta N η B * ((4 * L / μ - 1) / (1 - nedicBeta N η B) +
          1 / (1 - nedicBeta N η B) ^ 2) * ∑ i : Fin N, Lf i * playerBound (X i) := by
  unfold thmC1; rfl

/-- Constant $c_2 = \frac{8 \theta N (3-\beta) \sum_{i=1}^N (C_i + \nu_i)}{(1-\beta)^2}
\sum_{i=1}^N L_{f_i} M_i$ (`\eqref{def-C2}`). -/
noncomputable def thmC2 {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (Lf : Fin N → ℝ) (η : ℝ) (B : ℕ) (ν : Fin N → ℝ) : ℝ :=
  (8 * nedicTheta N η * (N : ℝ) * (3 - nedicBeta N η B) *
    ∑ i : Fin N, (gradBound X f η B Lf i + ν i)) / (1 - nedicBeta N η B) ^ 2 *
    ∑ i : Fin N, Lf i * playerBound (X i)

theorem thmC2_def {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (Lf : Fin N → ℝ) (η : ℝ) (B : ℕ) (ν : Fin N → ℝ) :
    thmC2 X f Lf η B ν =
      (8 * nedicTheta N η * (N : ℝ) * (3 - nedicBeta N η B) *
        ∑ i : Fin N, (gradBound X f η B Lf i + ν i)) / (1 - nedicBeta N η B) ^ 2 *
        ∑ i : Fin N, Lf i * playerBound (X i) := by
  unfold thmC2; rfl

/-- Constant $c_e = 4 N \tilde{C} \sum_{i=1}^N L_{f_i} M_i$ (line 546). -/
noncomputable def thmCe {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (Lf : Fin N → ℝ) (η : ℝ) (B : ℕ) : ℝ :=
  4 * (N : ℝ) * consensusConstant N η B (totalStrategyBound X) *
    ∑ i : Fin N, Lf i * playerBound (X i)

theorem thmCe_def {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (Lf : Fin N → ℝ) (η : ℝ) (B : ℕ) :
    thmCe X Lf η B =
      4 * (N : ℝ) * consensusConstant N η B (totalStrategyBound X) *
        ∑ i : Fin N, Lf i * playerBound (X i) := by
  unfold thmCe; rfl

private lemma expected_consensusError_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam θ : ℕ → ℝ}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    {L μ η c₀ : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam qSample x v vHat ν)
    (hgraph : IsValidGraphSequence W η B)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hμ : 0 < μ) (hc₀_ge : 4 ≤ c₀) (hν : ∀ i, 0 ≤ ν i)
    (hc₀ : c₀ = 4 * L / μ)
    (hθ_eq : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀))
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    (hlam : ∀ k, lam k = ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2)))
    (t : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k *
        ∫ ω, consensusError X Lf (fun s ↦ x s ω) (fun s i ↦ vHat s ω i) (k + 1) ∂P ≤
      4 / μ ^ 2 * (thmC1 X Lf L μ η B + thmC2 X f Lf η B ν * (t : ℝ)) := by
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    rw [hα]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < (k : ℝ) + c₀ - 1 := by linarith
    positivity
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ by
    rw [hlam]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < (k : ℝ) + c₀ - 1 := by linarith
    have h2 : 0 < (k : ℝ) + c₀ - 2 := by linarith
    positivity
  have hlam_le : ∀ k, lam k ≤ 3 / 2 := by
    intro k
    rw [hlam]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2 : 0 < (k : ℝ) + c₀ - 2 := by linarith
    have hden : 0 < ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  have hθk_αk : ∀ k ≥ 1, θ k * α k ≤ 2 / (μ ^ 2 * α k) :=
    fun _ hk ↦ schedule_theta_alpha_le hμ hc₀_ge hθ_eq hα hk
  obtain ⟨MH, hMH_def⟩ : ∃ val, val = totalStrategyBound X := ⟨_, rfl⟩
  obtain ⟨Ctilde, hCtilde_def⟩ : ∃ val, val = consensusConstant N η B MH := ⟨_, rfl⟩
  obtain ⟨θN, hθN_def⟩ : ∃ val, val = nedicTheta N η := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ val, val = nedicBeta N η B := ⟨_, rfl⟩
  obtain ⟨S_lm, hSlm_def⟩ : ∃ val, val = ∑ i : Fin N, Lf i * playerBound (X i) := ⟨_, rfl⟩
  obtain ⟨S_cv, hScv_def⟩ : ∃ val, val = ∑ j : Fin N, (gradBound X f η B Lf j + ν j) := ⟨_, rfl⟩
  obtain ⟨C1, hC1_def⟩ : ∃ val, val = thmC1 X Lf L μ η B := ⟨_, rfl⟩
  obtain ⟨C2, hC2_def⟩ : ∃ val, val = thmC2 X f Lf η B ν := ⟨_, rfl⟩
  obtain ⟨ε, hε_def⟩ : ∃ fn : ℕ → Ω → ℝ,
      fn = fun r ω ↦ consensusError X Lf (fun s ↦ x s ω) (fun s i ↦ vHat s ω i) r := ⟨_, rfl⟩
  have hcons : ∀ ω r i, ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ ≤
      (N : ℝ) * Ctilde := fun ω r i ↦ by
    rw [hCtilde_def, hMH_def]
    exact norm_nsmul_vHat_sub_strategyAggregate_le (hmodel.traj ω) hgraph hgame hh_diff r i
  have hβ_pos : 0 < β := hβ_def ▸ validGraph_nedicBeta_pos hgraph
  have hβ_lt : β < 1 := hβ_def ▸ validGraph_nedicBeta_lt_one hgraph
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hMH_nn : 0 ≤ MH := hMH_def ▸ totalStrategyBound_nonneg hgame
  have hθN_pos : 0 < θN := hθN_def ▸ validGraph_nedicTheta_pos hgraph
  have hagg_exp : ∀ {k : ℕ}, 1 ≤ k → ∀ i,
      ∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P ≤
        θN * MH * (N : ℝ) * β ^ k +
        4 * θN * (N : ℝ) * S_cv *
          ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1) := by
    intro k hk i
    have hv_aes : AEStronglyMeasurable (fun ω ↦ vHat (k + 1) ω i) P :=
      hmodel.aestronglyMeasurable_vHat k i
    have haes_sum_vec : ∀ (s : Finset (Fin N)) (g : Fin N → Ω → StrategySpace m),
        (∀ j ∈ s, AEStronglyMeasurable (g j) P) →
        AEStronglyMeasurable (fun ω ↦ ∑ j ∈ s, g j ω) P := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using aestronglyMeasurable_const
      | insert a s ha ih =>
        have h1 : (fun ω ↦ ∑ j ∈ insert a s, g j ω) = fun ω ↦ g a ω + ∑ j ∈ s, g j ω :=
          funext fun ω ↦ Finset.sum_insert ha
        rw [h1]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    have hnorm_int : Integrable (fun ω ↦
        ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖) P := by
      have haes : AEStronglyMeasurable (fun ω ↦
          ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖) P := by
        simp only [strategyAggregate_def]
        exact ((haes_sum_vec (Finset.univ : Finset (Fin N)) (fun j ω ↦ x k ω j) fun j _ ↦
          (PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) j).comp_aestronglyMeasurable
            (hmodel.aestronglyMeasurable_x k)).sub (hv_aes.const_smul (N : ℝ))).norm
      refine Integrable.of_bound haes ((N : ℝ) * Ctilde)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
      exact hcons ω k i
    let rhsFn : Ω → ℝ := fun ω ↦
      θN * MH * (N : ℝ) * β ^ k +
      θN * (N : ℝ) * ∑ s ∈ Finset.Icc 1 k,
        β ^ (k - s) * α (s - 1) * ∑ j : Fin N,
          ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
            lam (s - 1) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 2) j‖ +
            (1 + lam (s - 1)) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 1) j‖)
    have hterm_int : ∀ s j, Integrable (fun ω ↦
        (1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
          lam (s - 1) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
            (fun r l ↦ qSample r ω l) (s - 2) j‖ +
          (1 + lam (s - 1)) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
            (fun r l ↦ qSample r ω l) (s - 1) j‖) P := by
      intro s j
      have hm1 : Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
          (fun r l ↦ qSample r ω l) (s - 2) j‖) P :=
        (hmodel.memLp_gradNoise_coord (s - 2) j).norm.integrable one_le_two
      have hm2 : Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
          (fun r l ↦ qSample r ω l) (s - 1) j‖) P :=
        (hmodel.memLp_gradNoise_coord (s - 1) j).norm.integrable one_le_two
      exact ((integrable_const _).add (hm1.const_mul _)).add (hm2.const_mul _)
    have hsum_int_and_eq : ∀ {ι : Type} (s : Finset ι) (g : ι → Ω → ℝ),
        (∀ i ∈ s, Integrable (g i) P) →
        Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
          ∫ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
      intro ι s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω :=
          funext fun ω ↦ Finset.sum_insert ha
        obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        have hint_a := hg a (Finset.mem_insert_self a s)
        rw [h1]
        exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, Finset.sum_insert ha, heq_s]⟩
    have hinner_int : ∀ s, Integrable (fun ω ↦ β ^ (k - s) * α (s - 1) * ∑ j : Fin N,
        ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
          lam (s - 1) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
            (fun r l ↦ qSample r ω l) (s - 2) j‖ +
          (1 + lam (s - 1)) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
            (fun r l ↦ qSample r ω l) (s - 1) j‖)) P :=
      fun s ↦
        (hsum_int_and_eq (Finset.univ : Finset (Fin N)) _ fun j _ ↦ hterm_int s j).1.const_mul _
    have hrhs_int : Integrable rhsFn P :=
      (integrable_const _).add ((hsum_int_and_eq (Finset.Icc (1 : ℕ) k) _ fun s _ ↦
        hinner_int s).1.const_mul _)
    have hm : ∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P ≤
        ∫ ω, rhsFn ω ∂P := by
      refine integral_mono hnorm_int hrhs_int fun ω ↦ ?_
      have hp2 := proposition2_consensus_aggregate_bound (hmodel.traj ω) hgraph hgame hlip hh_sc
        hh_diff hα_pos hlam_nn hk i
      simpa only [rhsFn, hθN_def, hMH_def, hβ_def] using hp2
    have hrhs_eq : ∫ ω, rhsFn ω ∂P =
        θN * MH * (N : ℝ) * β ^ k +
        θN * (N : ℝ) * ∑ s ∈ Finset.Icc 1 k,
          β ^ (k - s) * α (s - 1) * ∑ j : Fin N,
            ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
              lam (s - 1) * ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
                (fun r l ↦ qSample r ω l) (s - 2) j‖ ∂P +
              (1 + lam (s - 1)) * ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
                (fun r l ↦ qSample r ω l) (s - 1) j‖ ∂P) := by
      simp only [rhsFn]
      rw [integral_add (integrable_const _)
          ((hsum_int_and_eq (Finset.Icc (1 : ℕ) k) _ fun s _ ↦ hinner_int s).1.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        (hsum_int_and_eq (Finset.Icc (1 : ℕ) k) _ fun s _ ↦ hinner_int s).2]
      congr 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul,
        (hsum_int_and_eq (Finset.univ : Finset (Fin N)) _ fun j _ ↦ hterm_int s j).2]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm1 : Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
          (fun r l ↦ qSample r ω l) (s - 2) j‖) P :=
        (hmodel.memLp_gradNoise_coord (s - 2) j).norm.integrable one_le_two
      have hm2 : Integrable (fun ω ↦ ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
          (fun r l ↦ qSample r ω l) (s - 1) j‖) P :=
        (hmodel.memLp_gradNoise_coord (s - 1) j).norm.integrable one_le_two
      have ha12 : Integrable (fun ω ↦
          (1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
            lam (s - 1) * ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 2) j‖) P :=
        (integrable_const _).add (hm1.const_mul _)
      rw [integral_add ha12 (hm2.const_mul _),
        integral_add (integrable_const _) (hm1.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    rw [hrhs_eq] at hm
    have hinner_le : ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1) * ∑ j : Fin N,
          ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
            lam (s - 1) * ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 2) j‖ ∂P +
            (1 + lam (s - 1)) * ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 1) j‖ ∂P) ≤
        4 * S_cv *
          ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hC_nn : ∀ j : Fin N, 0 ≤ gradBound X f η B Lf j :=
        fun j ↦ gradBound_nonneg hgraph hgame hlip j
      have hjsum : ∑ j : Fin N, ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
            lam (s - 1) * ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 2) j‖ ∂P +
            (1 + lam (s - 1)) * ∫ ω, ‖gradNoise f (fun r ↦ x r ω) (fun r l ↦ vHat r ω l)
              (fun r l ↦ qSample r ω l) (s - 1) j‖ ∂P) ≤
          4 * S_cv := by
        rw [hScv_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := hmodel.integral_norm_gradNoise_le (s - 2) j (hν j)
        have h2 := hmodel.integral_norm_gradNoise_le (s - 1) j (hν j)
        have hlam0 := hlam_nn (s - 1)
        have hlam1 := hlam_le (s - 1)
        have hCj := hC_nn j
        have hνj := hν j
        nlinarith
      have hcoeff_nn : 0 ≤ β ^ (k - s) * α (s - 1) :=
        mul_nonneg (pow_nonneg hβ_pos.le _) (hα_pos (s - 1)).le
      calc β ^ (k - s) * α (s - 1) * ∑ j : Fin N, _
          ≤ β ^ (k - s) * α (s - 1) * (4 * S_cv) :=
            mul_le_mul_of_nonneg_left hjsum hcoeff_nn
        _ = 4 * S_cv * (β ^ (k - s) * α (s - 1)) := by ring
    have hmul_inner := mul_le_mul_of_nonneg_left hinner_le
      (mul_nonneg hθN_pos.le (Nat.cast_nonneg N))
    linarith
  have hbd_beta2 : ∑ k ∈ Finset.Icc 1 t, β ^ k / α k ≤
      μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2 :=
    schedule_geom_beta2_le hμ hc₀_ge hβ_pos.le hβ_lt hα t
  have hbd_beta3 : ∑ k ∈ Finset.Icc 1 t, (1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1) ≤
      (2 - β) * (t : ℝ) / (1 - β) ^ 2 :=
    schedule_geom_beta3_le hμ hc₀_ge hβ_pos.le hβ_lt hα t
  have hbd_beta4 : ∑ k ∈ Finset.Icc 1 t,
        (1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1) ≤
      (t : ℝ) / (1 - β) ^ 2 :=
    schedule_geom_beta4_le hμ hc₀_ge hβ_pos.le hβ_lt hα t
  -- Combine consensus error sums into c_1 + c_2 t.
  have hε_sum_le : ∑ k ∈ Finset.Icc 1 t, (∫ ω, ε (k + 1) ω ∂P) / α k ≤
      C1 + C2 * (t : ℝ) := by
    have hsplit_ε : ∑ k ∈ Finset.Icc 1 t, (∫ ω, ε (k + 1) ω ∂P) / α k =
        2 * ∑ i : Fin N, Lf i * playerBound (X i) *
          ((∑ k ∈ Finset.Icc 1 t,
              (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k) +
            (∑ k ∈ Finset.Icc 1 t,
              (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k)) := by
      have hε_k1 : ∀ k ∈ Finset.Icc 1 t, (∫ ω, ε (k + 1) ω ∂P) / α k =
          2 * ∑ i : Fin N, Lf i * playerBound (X i) *
            ((∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k +
              (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k) := by
        intro k _
        simp only [hε_def, consensusError_def, Nat.add_sub_cancel]
        have haes_sum_vec2 : ∀ (s : Finset (Fin N)) (g : Fin N → Ω → StrategySpace m),
            (∀ j ∈ s, AEStronglyMeasurable (g j) P) →
            AEStronglyMeasurable (fun ω ↦ ∑ j ∈ s, g j ω) P := by
          intro s g hg
          induction s using Finset.induction_on with
          | empty => simpa using aestronglyMeasurable_const
          | insert a s ha ih =>
            have h1 : (fun ω ↦ ∑ j ∈ insert a s, g j ω) = fun ω ↦ g a ω + ∑ j ∈ s, g j ω :=
              funext fun ω ↦ Finset.sum_insert ha
            rw [h1]
            exact (hg a (Finset.mem_insert_self a s)).add
              (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
        have hi_int : ∀ (r : ℕ) (i : Fin N), Integrable (fun ω ↦
            ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖) P := by
          intro r i
          have hv : AEStronglyMeasurable (fun ω ↦ vHat (r + 1) ω i) P :=
            hmodel.aestronglyMeasurable_vHat r i
          have hx_i : AEStronglyMeasurable (fun ω ↦ strategyAggregate (x r ω)) P := by
            simp only [strategyAggregate_def]
            exact haes_sum_vec2 (Finset.univ : Finset (Fin N)) (fun j ω ↦ x r ω j) fun j _ ↦
              (PiLp.continuous_apply 2
                (fun _ : Fin N ↦ StrategySpace m) j).comp_aestronglyMeasurable
                (hmodel.aestronglyMeasurable_x r)
          refine Integrable.of_bound (((hv.const_smul (N : ℝ)).sub hx_i).norm)
            ((N : ℝ) * Ctilde)
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hcons ω r i
        have hint_sum_eq : ∀ (s : Finset (Fin N)) (g : Fin N → Ω → ℝ),
            (∀ i ∈ s, Integrable (g i) P) →
            Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
              ∫ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
          intro s g hg
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω :=
              funext fun ω ↦ Finset.sum_insert ha
            obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
            have hint_a := hg a (Finset.mem_insert_self a s)
            rw [h1]
            exact ⟨hint_a.add hint_s,
              by rw [integral_add hint_a hint_s, Finset.sum_insert ha, heq_s]⟩
        have hgi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            Integrable (fun ω ↦ Lf i * playerBound (X i) *
              (‖(N : ℝ) • vHat (k + 1 + 1) ω i - strategyAggregate (x (k + 1) ω)‖ +
                ‖(N : ℝ) • vHat (k + 1) ω i - strategyAggregate (x k ω)‖)) P :=
          fun i _ ↦ ((hi_int (k + 1) i).add (hi_int k i)).const_mul _
        rw [integral_const_mul,
          (hint_sum_eq (Finset.univ : Finset (Fin N)) _ hgi).2,
          mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, integral_add (hi_int (k + 1) i) (hi_int k i)]
        have hrev1 : (fun ω ↦ ‖(N : ℝ) • vHat (k + 2) ω i - strategyAggregate (x (k + 1) ω)‖) =
            fun ω ↦ ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ :=
          funext fun ω ↦ norm_sub_rev _ _
        have hrev2 : (fun ω ↦ ‖(N : ℝ) • vHat (k + 1) ω i - strategyAggregate (x k ω)‖) =
            fun ω ↦ ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ :=
          funext fun ω ↦ norm_sub_rev _ _
        rw [hrev1, hrev2]
        ring
      rw [Finset.sum_congr rfl hε_k1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hC1_eq : C1 = 2 * θN * MH * (N : ℝ) * (1 + β) * μ * β *
        ((c₀ - 1) / (1 - β) + 1 / (1 - β) ^ 2) * S_lm := by
      rw [hC1_def, thmC1_def, ← hθN_def, ← hMH_def, ← hβ_def, ← hc₀, ← hSlm_def]
    have hC2_eq : C2 = (8 * θN * (N : ℝ) * (3 - β) * S_cv) / (1 - β) ^ 2 * S_lm := by
      rw [hC2_def, thmC2_def, ← hθN_def, ← hβ_def, ← hScv_def, ← hSlm_def]
    rw [hsplit_ε, hC1_eq, hC2_eq]
    have hS_lm_nn : 0 ≤ S_lm := by
      rw [hSlm_def]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
    have hS_cv_nn : 0 ≤ S_cv := by
      rw [hScv_def]
      exact Finset.sum_nonneg fun j _ ↦
        add_nonneg (gradBound_nonneg hgraph hgame hlip j) (hν j)
    have hsum_i_le : ∀ i : Fin N,
        (∑ k ∈ Finset.Icc 1 t,
            (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k) +
          (∑ k ∈ Finset.Icc 1 t,
            (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k) ≤
        θN * MH * (N : ℝ) * (1 + β) * μ * β *
          ((c₀ - 1) / (1 - β) + 1 / (1 - β) ^ 2) +
        (4 * θN * (N : ℝ) * (3 - β) * S_cv) / (1 - β) ^ 2 * (t : ℝ) := by
      intro i
      have h1 : ∑ k ∈ Finset.Icc 1 t,
            (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k ≤
          θN * MH * (N : ℝ) *
            (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2) +
          4 * θN * (N : ℝ) * S_cv * ((2 - β) * (t : ℝ) / (1 - β) ^ 2) := by
        have hstep : ∀ k ∈ Finset.Icc 1 t,
            (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k ≤
            θN * MH * (N : ℝ) * (β ^ k / α k) +
            4 * θN * (N : ℝ) * S_cv *
              ((1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1)) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hle := div_le_div_of_nonneg_right (hagg_exp hk1 i) (hα_pos k).le
          calc (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k
              ≤ (θN * MH * (N : ℝ) * β ^ k +
                  4 * θN * (N : ℝ) * S_cv *
                    ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1)) / α k := hle
            _ = θN * MH * (N : ℝ) * (β ^ k / α k) +
                  4 * θN * (N : ℝ) * S_cv *
                    ((1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1)) := by ring
        calc ∑ k ∈ Finset.Icc 1 t,
              (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k
            ≤ ∑ k ∈ Finset.Icc 1 t,
                (θN * MH * (N : ℝ) * (β ^ k / α k) +
                  4 * θN * (N : ℝ) * S_cv *
                    ((1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1))) :=
              Finset.sum_le_sum hstep
          _ = θN * MH * (N : ℝ) *
                (∑ k ∈ Finset.Icc 1 t, β ^ k / α k) +
              4 * θN * (N : ℝ) * S_cv *
                (∑ k ∈ Finset.Icc 1 t,
                  (1 / α k) * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * α (s - 1)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ θN * MH * (N : ℝ) *
                (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2) +
              4 * θN * (N : ℝ) * S_cv * ((2 - β) * (t : ℝ) / (1 - β) ^ 2) := by
              have hc1 : 0 ≤ θN * MH * (N : ℝ) := by positivity
              have hc2 : 0 ≤ 4 * θN * (N : ℝ) * S_cv := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left hbd_beta2 hc1)
                (mul_le_mul_of_nonneg_left hbd_beta3 hc2)
      have h2 : ∑ k ∈ Finset.Icc 1 t,
            (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k ≤
          θN * MH * (N : ℝ) *
            (β * (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2)) +
          4 * θN * (N : ℝ) * S_cv * ((t : ℝ) / (1 - β) ^ 2) := by
        have hstep : ∀ k ∈ Finset.Icc 1 t,
            (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k ≤
            θN * MH * (N : ℝ) * (β ^ (k + 1) / α k) +
            4 * θN * (N : ℝ) * S_cv *
              ((1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1)) := by
          intro k _
          have hle := div_le_div_of_nonneg_right (hagg_exp (by omega : 1 ≤ k + 1) i) (hα_pos k).le
          calc (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k
              ≤ (θN * MH * (N : ℝ) * β ^ (k + 1) +
                  4 * θN * (N : ℝ) * S_cv *
                    ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1)) / α k := hle
            _ = θN * MH * (N : ℝ) * (β ^ (k + 1) / α k) +
                  4 * θN * (N : ℝ) * S_cv *
                    ((1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1)) := by
                ring
        have hbd_beta2_succ : ∑ k ∈ Finset.Icc 1 t, β ^ (k + 1) / α k ≤
            β * (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2) := by
          calc ∑ k ∈ Finset.Icc 1 t, β ^ (k + 1) / α k
              = β * ∑ k ∈ Finset.Icc 1 t, β ^ k / α k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [pow_succ']
                ring
            _ ≤ β * (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2) :=
                mul_le_mul_of_nonneg_left hbd_beta2 hβ_pos.le
        calc ∑ k ∈ Finset.Icc 1 t,
              (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k
            ≤ ∑ k ∈ Finset.Icc 1 t,
                (θN * MH * (N : ℝ) * (β ^ (k + 1) / α k) +
                  4 * θN * (N : ℝ) * S_cv *
                    ((1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1))) :=
              Finset.sum_le_sum hstep
          _ = θN * MH * (N : ℝ) *
                (∑ k ∈ Finset.Icc 1 t, β ^ (k + 1) / α k) +
              4 * θN * (N : ℝ) * S_cv *
                (∑ k ∈ Finset.Icc 1 t,
                  (1 / α k) * ∑ s ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - s) * α (s - 1)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ θN * MH * (N : ℝ) *
                (β * (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2)) +
              4 * θN * (N : ℝ) * S_cv * ((t : ℝ) / (1 - β) ^ 2) := by
              have hc1 : 0 ≤ θN * MH * (N : ℝ) := by positivity
              have hc2 : 0 ≤ 4 * θN * (N : ℝ) * S_cv := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left hbd_beta2_succ hc1)
                (mul_le_mul_of_nonneg_left hbd_beta4 hc2)
      have hid1 : θN * MH * (N : ℝ) *
            (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2) +
          θN * MH * (N : ℝ) *
            (β * (μ * β * (c₀ - 1) / (1 - β) + μ * β / (1 - β) ^ 2)) =
          θN * MH * (N : ℝ) * (1 + β) * μ * β *
            ((c₀ - 1) / (1 - β) + 1 / (1 - β) ^ 2) := by ring
      have hid2 : 4 * θN * (N : ℝ) * S_cv * ((2 - β) * (t : ℝ) / (1 - β) ^ 2) +
          4 * θN * (N : ℝ) * S_cv * ((t : ℝ) / (1 - β) ^ 2) =
          (4 * θN * (N : ℝ) * (3 - β) * S_cv) / (1 - β) ^ 2 * (t : ℝ) := by ring
      linarith
    have hsum_all : ∑ i : Fin N, Lf i * playerBound (X i) *
          ((∑ k ∈ Finset.Icc 1 t,
              (∫ ω, ‖strategyAggregate (x k ω) - (N : ℝ) • vHat (k + 1) ω i‖ ∂P) / α k) +
            (∑ k ∈ Finset.Icc 1 t,
              (∫ ω, ‖strategyAggregate (x (k + 1) ω) - (N : ℝ) • vHat (k + 2) ω i‖ ∂P) / α k)) ≤
        S_lm * (θN * MH * (N : ℝ) * (1 + β) * μ * β *
          ((c₀ - 1) / (1 - β) + 1 / (1 - β) ^ 2) +
          (4 * θN * (N : ℝ) * (3 - β) * S_cv) / (1 - β) ^ 2 * (t : ℝ)) := by
      rw [hSlm_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoeff : 0 ≤ Lf i * playerBound (X i) :=
        mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
      exact mul_le_mul_of_nonneg_left (hsum_i_le i) hcoeff
    calc 2 * ∑ i : Fin N, Lf i * playerBound (X i) * _
        ≤ 2 * (S_lm * (θN * MH * (N : ℝ) * (1 + β) * μ * β *
            ((c₀ - 1) / (1 - β) + 1 / (1 - β) ^ 2) +
            (4 * θN * (N : ℝ) * (3 - β) * S_cv) / (1 - β) ^ 2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_all (by norm_num)
      _ = 2 * θN * MH * (N : ℝ) * (1 + β) * μ * β *
            ((c₀ - 1) / (1 - β) + 1 / (1 - β) ^ 2) * S_lm +
          (8 * θN * (N : ℝ) * (3 - β) * S_cv) / (1 - β) ^ 2 * S_lm * (t : ℝ) := by ring
  have hε_weighted : 2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k * ∫ ω, ε (k + 1) ω ∂P ≤
      4 / μ ^ 2 * (C1 + C2 * (t : ℝ)) := by
    have hε_nn : ∀ k, 0 ≤ ∫ ω, ε (k + 1) ω ∂P := fun k ↦ integral_nonneg fun ω ↦ by
      rw [hε_def]
      exact consensusError_nonneg hgame hlip (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (k + 1)
    have h1 : ∑ k ∈ Finset.Icc 1 t, θ k * α k * ∫ ω, ε (k + 1) ω ∂P ≤
        (2 / μ ^ 2) * ∑ k ∈ Finset.Icc 1 t, (∫ ω, ε (k + 1) ω ∂P) / α k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hterm : θ k * α k * ∫ ω, ε (k + 1) ω ∂P ≤
          (2 / (μ ^ 2 * α k)) * ∫ ω, ε (k + 1) ω ∂P :=
        mul_le_mul_of_nonneg_right (hθk_αk k hk1) (hε_nn k)
      have hring : (2 / (μ ^ 2 * α k)) * ∫ ω, ε (k + 1) ω ∂P =
          (2 / μ ^ 2) * ((∫ ω, ε (k + 1) ω ∂P) / α k) := by ring
      exact hterm.trans_eq hring
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have hmul_eq : 2 * ((2 / μ ^ 2) * ∑ k ∈ Finset.Icc 1 t, (∫ ω, ε (k + 1) ω ∂P) / α k) =
        (4 / μ ^ 2) * ∑ k ∈ Finset.Icc 1 t, (∫ ω, ε (k + 1) ω ∂P) / α k := by ring
    have h2 := mul_le_mul_of_nonneg_left hε_sum_le (by positivity : 0 ≤ 4 / μ ^ 2)
    exact (h1'.trans_eq hmul_eq).trans h2
  rw [hε_def, hC1_def, hC2_def] at hε_weighted
  exact hε_weighted

/-- Optimal $\mathcal{O}(1/t^2) + \mathcal{O}(1/t)$ mean-squared Bregman convergence rate of
Algorithm 1 (Theorem 1, `\eqref{result3}`). -/
theorem theorem1_optimal_convergence_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    {L μ η c₀ : ℝ} {B : ℕ} {Lf : Fin N → ℝ} {xStar : JointStrategy N m}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam qSample x v vHat ν)
    (hgraph : IsValidGraphSequence W η B)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hxStar : xStar ∈ jointStrategySet X)
    (hmono : IsStronglyMonotoneGame X f h xStar μ)
    (hμL : μ ≤ L) (hν : ∀ i, 0 ≤ ν i)
    (hc₀ : c₀ = 4 * L / μ)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    (hlam : ∀ k, lam k = ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2)))
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P ≤
      2 * (c₀ + 2) * (c₀ + 1) * (∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P) /
        (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
      8 * ((∑ i : Fin N, (ν i) ^ 2) + thmC1 X Lf L μ η B) /
        (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
      2 * c₀ * (c₀ + 1) * thmCe X Lf η B /
        (μ * (c₀ - 1) * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
      8 * (thmC2 X f Lf η B ν + 4 * ∑ i : Fin N, (ν i) ^ 2) * (t : ℝ) /
        (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) := by
  have hμ : 0 < μ := hmono.mu_pos
  have hc₀_ge : 4 ≤ c₀ := by
    rw [hc₀, le_div_iff₀ hμ]
    linarith
  have hc0_pos : 0 < c₀ := by linarith
  have hc0_sub1 : 0 < c₀ - 1 := by linarith
  have hc0_sub2 : 0 < c₀ - 2 := by linarith
  have hL_eq : L = μ * c₀ / 4 := by
    rw [hc₀]
    field_simp [hμ.ne']
  obtain ⟨θ, hθ_def⟩ : ∃ fn : ℕ → ℝ,
      fn = fun (k : ℕ) ↦ if k = 0 then 0 else ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀) := ⟨_, rfl⟩
  have hθ0 : θ 0 = 0 := by simp [hθ_def]
  have hθ_eq : ∀ k ≥ 1, θ k = ((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀) := fun k hk ↦ by
    simp [hθ_def, show k ≠ 0 by omega]
  have hθ_pos : ∀ k ≥ 1, 0 < θ k := fun k hk ↦ by
    rw [hθ_eq k hk]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    rw [hα]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < (k : ℝ) + c₀ - 1 := by linarith
    positivity
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ by
    rw [hlam]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < (k : ℝ) + c₀ - 1 := by linarith
    have h2 : 0 < (k : ℝ) + c₀ - 2 := by linarith
    positivity
  have hrela1 : ∀ k ≥ 1, θ (k + 1) * α (k + 1) * lam (k + 1) = θ k * α k :=
    fun _ hk ↦ schedule_rela1 hμ hc₀_ge hθ_eq hα hlam hk
  have hrela2 : ∀ k ≥ 2, 16 * α k ^ 2 * lam k ^ 2 * L ^ 2 * θ k ≤ θ (k - 1) :=
    fun _ hk ↦ schedule_rela2 hμ hc₀_ge hL_eq hθ_eq hα hlam hk
  have hθ_step : ∀ k ≥ 2, θ k ≤ θ (k - 1) * (2 * μ * α (k - 1) + 1) :=
    fun _ hk ↦ schedule_theta_step hμ hc₀_ge hθ_eq hα hk
  have hα_le : ∀ k ≥ 1, 8 * L ^ 2 * α k ^ 2 ≤ 1 :=
    fun _ hk ↦ schedule_alpha_sq_le hμ hc₀_ge hL_eq hα hk
  have hθt_low : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) / 2 *
      ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P ≤
      θ t * (2 * μ * α t + 1 / 2) * ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P := by
    rw [hθ_eq t ht]
    have hD_nn : 0 ≤ ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P :=
      integral_nonneg fun ω ↦ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _)).trans
        (jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x (t + 1) ω) xStar)
    have h1 : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) / 2 ≤
        ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) * (2 * μ * α t + 1 / 2) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hαt : 0 ≤ α t := (hα_pos t).le
      have hmul : 0 ≤ ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) * (2 * μ * α t) := by positivity
      have hexp : ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) * (2 * μ * α t + 1 / 2) =
          ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) * (2 * μ * α t) +
            (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) / 2 := by ring
      linarith only [hmul, hexp]
    exact mul_le_mul_of_nonneg_right h1 hD_nn
  have hstep_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (t - 1),
      (θ k / 4) * ∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    refine mul_nonneg (by linarith [hθ_pos k hk1]) ?_
    exact integral_nonneg fun ω ↦ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _)).trans
      (jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x k ω) (x (k + 1) ω))
  have hθt_αt2 : θ t * α t ^ 2 ≤ 2 / μ ^ 2 :=
    schedule_theta_alpha_sq_le hμ hc₀_ge hθ_eq hα ht
  have hsum_lam2 : ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 ≤ 2 * (t : ℝ) / μ ^ 2 :=
    schedule_sum_lam_sq_le hμ hc₀_ge hθ_eq hα hlam t
  obtain ⟨C1, hC1_def⟩ : ∃ val, val = thmC1 X Lf L μ η B := ⟨_, rfl⟩
  obtain ⟨C2, hC2_def⟩ : ∃ val, val = thmC2 X f Lf η B ν := ⟨_, rfl⟩
  obtain ⟨Ce, hCe_def⟩ : ∃ val, val = thmCe X Lf η B := ⟨_, rfl⟩
  obtain ⟨νSq, hνSq_def⟩ : ∃ val, val = ∑ i : Fin N, (ν i) ^ 2 := ⟨_, rfl⟩
  have hprp := proposition1_expected_bregman_bound hmodel hgraph hgame hlip hh_sc hh_diff
    hxStar hmono ht hθ0 hθ_pos (fun k _ ↦ hα_pos k)
    (fun k _ ↦ hlam_nn k) hrela1 hrela2 hθ_step hα_le
  have hε1_le :
      ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) 1 ∂P ≤ Ce := by
    have hpt : ∀ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) 1 ≤ Ce :=
      fun ω ↦ by
        rw [hCe_def]
        exact consensusError_le hgame hlip le_rfl fun r i ↦
          norm_nsmul_vHat_sub_strategyAggregate_le (hmodel.traj ω) hgraph hgame hh_diff r i
    calc ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) 1 ∂P
        ≤ ∫ _, Ce ∂P :=
          integral_mono (integrable_consensusError hmodel hgraph hgame hlip hh_diff le_rfl)
            (integrable_const _) hpt
      _ = Ce := by simp
  have hε_weighted : 2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k *
        ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (k + 1) ∂P ≤
      4 / μ ^ 2 * (C1 + C2 * (t : ℝ)) := by
    rw [hC1_def, hC2_def]
    exact expected_consensusError_weighted_sum_le hmodel hgraph hgame hlip hh_sc hh_diff
      hμ hc₀_ge hν hc₀ hθ_eq hα hlam t
  have hθ1_α1_lam1 : θ 1 * α 1 * lam 1 = c₀ * (c₀ + 1) / (μ * (c₀ - 1)) := by
    rw [hθ_eq 1 le_rfl, hα, hlam]
    push_cast
    have h1 : (1 : ℝ) + c₀ - 1 = c₀ := by ring
    have h2 : (1 : ℝ) + c₀ + 1 = c₀ + 2 := by ring
    have h3 : (1 : ℝ) + c₀ - 2 = c₀ - 1 := by ring
    rw [h1, h2, h3]
    field_simp [hμ.ne', show c₀ ≠ 0 by linarith, show c₀ + 2 ≠ 0 by linarith,
      show c₀ - 1 ≠ 0 by linarith]
    ring
  have hνSq_nn : 0 ≤ νSq := by
    rw [hνSq_def]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (ν i)
  have hθ1_eq : θ 1 = (c₀ + 2) * (c₀ + 1) := by
    rw [hθ_eq 1 le_rfl]; push_cast; ring
  have hden_t : 0 < ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    positivity
  have hcomb : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) / 2 *
        ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P ≤
      (c₀ + 2) * (c₀ + 1) * ∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P +
        4 * (νSq + C1) / μ ^ 2 +
        c₀ * (c₀ + 1) * Ce / (μ * (c₀ - 1)) +
        4 * (C2 + 4 * νSq) * (t : ℝ) / μ ^ 2 := by
    have hθ1_pos : 0 < θ 1 * α 1 * lam 1 := by
      rw [hθ1_α1_lam1]; positivity
    have h_e1 := mul_le_mul_of_nonneg_left hε1_le hθ1_pos.le
    have h_n1 := mul_le_mul_of_nonneg_left hsum_lam2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hνSq_nn)
    have h_n2 : 2 * θ t * α t ^ 2 * νSq ≤ 2 * (2 / μ ^ 2) * νSq := by
      have h1 : 0 ≤ 2 * νSq := by positivity
      nlinarith
    have hrhs_id :
        8 * νSq * (2 * (t : ℝ) / μ ^ 2) + 2 * (2 / μ ^ 2) * νSq +
          c₀ * (c₀ + 1) / (μ * (c₀ - 1)) * Ce + 4 / μ ^ 2 * (C1 + C2 * (t : ℝ)) =
        4 * (νSq + C1) / μ ^ 2 +
          c₀ * (c₀ + 1) * Ce / (μ * (c₀ - 1)) +
          4 * (C2 + 4 * νSq) * (t : ℝ) / μ ^ 2 := by ring
    simp only [← hνSq_def] at hprp
    rw [hθ1_α1_lam1] at hprp h_e1
    rw [hθ1_eq] at hprp
    linarith only [hprp, hθt_low, hstep_nn, h_e1, h_n1, h_n2, hε_weighted, hrhs_id]
  rw [← hC1_def, ← hCe_def, ← hC2_def, ← hνSq_def]
  calc ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P
      ≤ (2 * ((((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) / 2 *
          ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P)) /
          (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) := by
        have hnum : 2 * ((((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) / 2 *
            ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P) =
            (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) *
              ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P := by ring
        rw [hnum, mul_div_cancel_left₀ _ hden_t.ne']
    _ ≤ (2 * ((c₀ + 2) * (c₀ + 1) * ∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P +
          4 * (νSq + C1) / μ ^ 2 +
          c₀ * (c₀ + 1) * Ce / (μ * (c₀ - 1)) +
          4 * (C2 + 4 * νSq) * (t : ℝ) / μ ^ 2)) /
          (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by norm_num)) hden_t.le
    _ = 2 * (c₀ + 2) * (c₀ + 1) * (∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P) /
          (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
        8 * (νSq + C1) / (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
        2 * c₀ * (c₀ + 1) * Ce /
          (μ * (c₀ - 1) * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
        8 * (C2 + 4 * νSq) * (t : ℝ) /
          (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) := by
        field_simp [hμ.ne', show c₀ - 1 ≠ 0 by linarith, hden_t.ne']
        ring

/-- Iteration complexity bound of Algorithm 1 (Corollary 1):
$\mathcal{O}(\epsilon^{-1/2} + \epsilon^{-1})$ communication rounds / iterations suffice to achieve
$\mathbb{E}[\widehat{D}(\mathbf{x}_{t+1}, \mathbf{x}^*)] \le \epsilon$, with explicit universal
prefactor $\max(32, 8\sqrt{c_e})$. -/
theorem corollary1_iteration_complexity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    {L μ η c₀ ε : ℝ} {B : ℕ} {Lf : Fin N → ℝ} {xStar : JointStrategy N m}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam qSample x v vHat ν)
    (hgraph : IsValidGraphSequence W η B)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hxStar : xStar ∈ jointStrategySet X)
    (hmono : IsStronglyMonotoneGame X f h xStar μ)
    (hμL : μ ≤ L) (hν : ∀ i, 0 ≤ ν i)
    (hc₀ : c₀ = 4 * L / μ)
    (hα : ∀ k, α k = 1 / (μ * ((k : ℝ) + c₀ - 1)))
    (hlam : ∀ k, lam k = ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2)))
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    (ht_ge : max 32 (8 * Real.sqrt (thmCe X Lf η B)) *
      max (L * Real.sqrt (∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P) / (μ * Real.sqrt ε))
        (max (Real.sqrt ((∑ i : Fin N, (ν i) ^ 2) + thmC1 X Lf L μ η B) /
            (μ * Real.sqrt ε))
          (max (Real.sqrt L / (μ * Real.sqrt ε))
            ((thmC2 X f Lf η B ν + 4 * ∑ i : Fin N, (ν i) ^ 2) / (μ ^ 2 * ε)))) ≤ (t : ℝ)) :
    ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P ≤ ε := by
  have hthm := theorem1_optimal_convergence_rate hmodel hgraph hgame hlip hh_sc hh_diff
    hxStar hmono hμL hν hc₀ hα hlam ht
  have hμ : 0 < μ := hmono.mu_pos
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hc₀_ge : 4 ≤ c₀ := by rw [hc₀, le_div_iff₀ hμ]; linarith
  have hL_eq : L = μ * c₀ / 4 := by rw [hc₀]; field_simp [hμ.ne']
  obtain ⟨D0, hD0_def⟩ : ∃ val, val = ∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P := ⟨_, rfl⟩
  obtain ⟨νSq, hνSq_def⟩ : ∃ x, x = ∑ i : Fin N, (ν i) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c1, hc1_def⟩ : ∃ x, x = thmC1 X Lf L μ η B := ⟨_, rfl⟩
  obtain ⟨c2, hc2_def⟩ : ∃ x, x = thmC2 X f Lf η B ν := ⟨_, rfl⟩
  obtain ⟨ce, hce_def⟩ : ∃ x, x = thmCe X Lf η B := ⟨_, rfl⟩
  rw [← hD0_def, ← hνSq_def, ← hc1_def, ← hc2_def, ← hce_def] at hthm ht_ge
  have hD0_nn : 0 ≤ D0 := by
    rw [hD0_def]
    exact integral_nonneg fun ω ↦
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _)).trans
        (jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x 1 ω) xStar)
  have hνSq_nn : 0 ≤ νSq := by
    rw [hνSq_def]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (ν i)
  have hc1_nn : 0 ≤ c1 := by
    have hβ_pos : 0 < nedicBeta N η B := validGraph_nedicBeta_pos hgraph
    have h1β : 0 < 1 - nedicBeta N η B := sub_pos.mpr (validGraph_nedicBeta_lt_one hgraph)
    have hθN : 0 < nedicTheta N η := validGraph_nedicTheta_pos hgraph
    have hMH_nn : 0 ≤ totalStrategyBound X := totalStrategyBound_nonneg hgame
    have hSlm_nn : 0 ≤ ∑ i : Fin N, Lf i * playerBound (X i) := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
    rw [hc1_def, thmC1_def]
    have : 0 ≤ (4 * L / μ - 1) / (1 - nedicBeta N η B) + 1 / (1 - nedicBeta N η B) ^ 2 := by
      have h4 : 4 ≤ 4 * L / μ := by rw [le_div_iff₀ hμ]; linarith
      have hsub : 0 ≤ 4 * L / μ - 1 := by linarith
      positivity
    positivity
  have hce_nn : 0 ≤ ce := by
    have hC_nn : 0 ≤ consensusConstant N η B (totalStrategyBound X) :=
      validGraph_consensusConstant_nonneg hgraph (totalStrategyBound_nonneg hgame)
    have hSlm_nn : 0 ≤ ∑ i : Fin N, Lf i * playerBound (X i) := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
    rw [hce_def, thmCe_def]
    positivity
  have hc2_nn : 0 ≤ c2 := by
    have hβ_lt : nedicBeta N η B < 1 := validGraph_nedicBeta_lt_one hgraph
    have h1β : 0 < 1 - nedicBeta N η B := sub_pos.mpr hβ_lt
    have hθN : 0 < nedicTheta N η := validGraph_nedicTheta_pos hgraph
    have hSlm_nn : 0 ≤ ∑ i : Fin N, Lf i * playerBound (X i) := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
    rw [hc2_def, thmC2_def]
    have hScv : 0 ≤ ∑ i : Fin N, (gradBound X f η B Lf i + ν i) :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (gradBound_nonneg hgraph hgame hlip j) (hν j)
    have h3β : 0 ≤ 3 - nedicBeta N η B := by linarith
    positivity
  set M := max (L * Real.sqrt D0 / (μ * Real.sqrt ε))
    (max (Real.sqrt (νSq + c1) / (μ * Real.sqrt ε))
      (max (Real.sqrt L / (μ * Real.sqrt ε)) ((c2 + 4 * νSq) / (μ ^ 2 * ε))))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hM1 : L * Real.sqrt D0 / (μ * Real.sqrt ε) ≤ M := by dsimp only [M]; exact le_max_left _ _
  have hM2 : Real.sqrt (νSq + c1) / (μ * Real.sqrt ε) ≤ M := by
    dsimp only [M]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : Real.sqrt L / (μ * Real.sqrt ε) ≤ M := by
    dsimp only [M]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : (c2 + 4 * νSq) / (μ ^ 2 * ε) ≤ M := by
    dsimp only [M]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht)
  have hc01 : 0 < c₀ - 1 := by linarith
  have hden_ge : (t : ℝ) ^ 2 ≤ ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) := by nlinarith
  have hden_pos : 0 < ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀) :=
    lt_of_lt_of_le (sq_pos_of_pos ht_pos) hden_ge
  have hsqrtε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  -- Term 1 <= ε / 4
  have ht_m1 : 32 * (L * Real.sqrt D0 / (μ * Real.sqrt ε)) ≤ (t : ℝ) :=
    (mul_le_mul_of_nonneg_left hM1 (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left (32 : ℝ) (8 * Real.sqrt ce)) hM_nn).trans ht_ge)
  have hterm1 : 2 * (c₀ + 2) * (c₀ + 1) * D0 / (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) ≤ ε / 4 := by
    have ht1_sq : (32 * (L * Real.sqrt D0 / (μ * Real.sqrt ε))) ^ 2 ≤ (t : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_nonneg ht_pos.le]; exact ht_m1)
    have hsq1 : (32 * (L * Real.sqrt D0 / (μ * Real.sqrt ε))) ^ 2 =
        1024 * L ^ 2 * D0 / (μ ^ 2 * ε) := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hD0_nn, Real.sq_sqrt hε.le]; ring
    rw [hsq1] at ht1_sq
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hmul_den : 1024 * L ^ 2 * D0 ≤
        (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) := by
      have h := mul_le_mul_of_nonneg_right (ht1_sq.trans hden_ge) (by positivity : 0 ≤ μ ^ 2 * ε)
      rwa [div_mul_cancel₀ _ (by positivity)] at h
    have hnum_mu : (2 * (c₀ + 2) * (c₀ + 1) * D0 * 4) * μ ^ 2 ≤ 1024 * L ^ 2 * D0 := by
      rw [hL_eq]
      have h1 : 8 * (c₀ + 2) * (c₀ + 1) ≤ 64 * c₀ ^ 2 := by nlinarith
      have h2 : 1024 * (μ * c₀ / 4) ^ 2 * D0 = (64 * c₀ ^ 2 * D0) * μ ^ 2 := by ring
      rw [h2]
      have h3 : (2 * (c₀ + 2) * (c₀ + 1) * D0 * 4) * μ ^ 2 =
          (8 * (c₀ + 2) * (c₀ + 1)) * (D0 * μ ^ 2) := by ring
      have h4 : (64 * c₀ ^ 2 * D0) * μ ^ 2 = (64 * c₀ ^ 2) * (D0 * μ ^ 2) := by ring
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hD0_nn (sq_nonneg μ))
    have h5 : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) =
        (ε * (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀))) * μ ^ 2 := by ring
    exact le_of_mul_le_mul_right (hnum_mu.trans (hmul_den.trans_eq h5)) (sq_pos_of_pos hμ)
  -- Term 2 <= ε / 4
  have ht_m2 : 32 * (Real.sqrt (νSq + c1) / (μ * Real.sqrt ε)) ≤ (t : ℝ) :=
    (mul_le_mul_of_nonneg_left hM2 (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left (32 : ℝ) (8 * Real.sqrt ce)) hM_nn).trans ht_ge)
  have hterm2 : 8 * (νSq + c1) / (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) ≤ ε / 4 := by
    have ht2_sq : (32 * (Real.sqrt (νSq + c1) / (μ * Real.sqrt ε))) ^ 2 ≤ (t : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_nonneg ht_pos.le]; exact ht_m2)
    have hsq2 : (32 * (Real.sqrt (νSq + c1) / (μ * Real.sqrt ε))) ^ 2 =
        1024 * (νSq + c1) / (μ ^ 2 * ε) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hε.le]; ring
    rw [hsq2] at ht2_sq
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul_den : 1024 * (νSq + c1) ≤
        (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) := by
      have h := mul_le_mul_of_nonneg_right (ht2_sq.trans hden_ge) (by positivity : 0 ≤ μ ^ 2 * ε)
      rwa [div_mul_cancel₀ _ (by positivity)] at h
    have h1 : 8 * (νSq + c1) * 4 ≤ 1024 * (νSq + c1) := by linarith only [hνSq_nn, hc1_nn]
    have h2 : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) =
        ε * (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) := by ring
    linarith only [hmul_den, h1, h2]
  -- Term 3 <= ε / 4
  have ht_m3 : (8 * Real.sqrt ce) * (Real.sqrt L / (μ * Real.sqrt ε)) ≤ (t : ℝ) :=
    (mul_le_mul_of_nonneg_left hM3 (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right (32 : ℝ) (8 * Real.sqrt ce)) hM_nn).trans ht_ge)
  have hterm3 : 2 * c₀ * (c₀ + 1) * ce /
      (μ * (c₀ - 1) * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) ≤ ε / 4 := by
    have ht3_sq : ((8 * Real.sqrt ce) * (Real.sqrt L / (μ * Real.sqrt ε))) ^ 2 ≤ (t : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_nonneg ht_pos.le]; exact ht_m3)
    have hsq3 : ((8 * Real.sqrt ce) * (Real.sqrt L / (μ * Real.sqrt ε))) ^ 2 =
        64 * ce * L / (μ ^ 2 * ε) := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hce_nn, Real.sq_sqrt hL.le,
        Real.sq_sqrt hε.le]; ring
    rw [hsq3] at ht3_sq
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul_den : 64 * ce * L ≤ (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) := by
      have h := mul_le_mul_of_nonneg_right (ht3_sq.trans hden_ge) (by positivity : 0 ≤ μ ^ 2 * ε)
      rwa [div_mul_cancel₀ _ (by positivity)] at h
    rw [hL_eq] at hmul_den
    have hcoeff_le : 8 * c₀ * (c₀ + 1) ≤ 16 * c₀ * (c₀ - 1) := by nlinarith
    have h1 : (2 * c₀ * (c₀ + 1) * ce * 4) * μ = (8 * c₀ * (c₀ + 1)) * (ce * μ) := by ring
    have h2 : (16 * c₀ * (c₀ - 1)) * (ce * μ) = (64 * ce * (μ * c₀ / 4)) * (c₀ - 1) := by ring
    have h3 : (64 * ce * (μ * c₀ / 4)) * (c₀ - 1) ≤
        (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) * (c₀ - 1) :=
      mul_le_mul_of_nonneg_right hmul_den hc01.le
    have h4 : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) * (c₀ - 1) =
        (ε * (μ * (c₀ - 1) * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀))) * μ := by ring
    have hstep := mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg hce_nn hμ.le)
    rw [← h1, h2] at hstep
    exact le_of_mul_le_mul_right (hstep.trans (h3.trans_eq h4)) hμ
  -- Term 4 <= ε / 4
  have ht_m4 : 32 * ((c2 + 4 * νSq) / (μ ^ 2 * ε)) ≤ (t : ℝ) :=
    (mul_le_mul_of_nonneg_left hM4 (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left (32 : ℝ) (8 * Real.sqrt ce)) hM_nn).trans ht_ge)
  have hterm4 : 8 * (c2 + 4 * νSq) * (t : ℝ) /
      (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) ≤ ε / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul4 : 32 * (c2 + 4 * νSq) ≤ (t : ℝ) * (μ ^ 2 * ε) := by
      have h := mul_le_mul_of_nonneg_right ht_m4 (by positivity : 0 ≤ μ ^ 2 * ε)
      rwa [mul_assoc, div_mul_cancel₀ _ (by positivity)] at h
    have h1 := mul_le_mul_of_nonneg_right hmul4 ht_pos.le
    have h2 := mul_le_mul_of_nonneg_right hden_ge (by positivity : 0 ≤ μ ^ 2 * ε)
    have h3 : 8 * (c2 + 4 * νSq) * (t : ℝ) * 4 = 32 * (c2 + 4 * νSq) * (t : ℝ) := by ring
    have h4 : (t : ℝ) * (μ ^ 2 * ε) * (t : ℝ) = (t : ℝ) ^ 2 * (μ ^ 2 * ε) := by ring
    have h5 : (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) * (μ ^ 2 * ε) =
        ε * (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) := by ring
    linarith only [h1, h2, h3, h4, h5]
  linarith only [hthm, hterm1, hterm2, hterm3, hterm4]

end MainConvergence

end Papers.arxiv_2205_07003
