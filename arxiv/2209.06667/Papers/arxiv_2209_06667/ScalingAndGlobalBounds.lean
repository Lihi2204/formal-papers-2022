module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.ScalingAndKinetics

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Well-Posedness, A Priori Bounds, Exponential Decay, and Strict Substrate Decay

This module formalizes under standard Lean axioms the global well-posedness, automatic positivity,
Lemma 2.1, equilibrium convergence, and strict substrate decay from
Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner (`arXiv:2209.06667v1`).

## Main declarations

- `Papers.arxiv_2209_06667.IsSQSubsystemSolution.exp_neg_div_le_s`,
  `Papers.arxiv_2209_06667.IsSQSubsystemSolution.q_nonneg`,
  `Papers.arxiv_2209_06667.IsSQSubsystemSolution.q_pos`,
  `Papers.arxiv_2209_06667.existsUnique_lipolysisSolution`,
  `Papers.arxiv_2209_06667.lipolysisSolS`, `Papers.arxiv_2209_06667.lipolysisSolQ`,
  `Papers.arxiv_2209_06667.lipolysisSolP`, `Papers.arxiv_2209_06667.lipolysisSolF`,
  `Papers.arxiv_2209_06667.global_bounds_and_exp_decay`,
  `Papers.arxiv_2209_06667.q_le_qssaRoot_sMax`,
  `Papers.arxiv_2209_06667.s_le_one_and_q_le_qssaRoot_one`,
  `Papers.arxiv_2209_06667.q_le_qssaRoot_indep_of_L`,
  `Papers.arxiv_2209_06667.q_le_qssaRoot_indep_of_L_ge_one`,
  `Papers.arxiv_2209_06667.IsLipolysisSolution.tendsto_equilibrium`,
  `Papers.arxiv_2209_06667.IsSQSubsystemSolution.s_deriv_neg`,
  `Papers.arxiv_2209_06667.IsSQSubsystemSolution.strictAntiOn_s`: automatic positivity,
  canonical global flow on `[0, ∞)`, a priori bounds and Lyapunov exponential decay, `L`-uniform
  upper-solution bounds on `q`, convergence to `(0, 0, 1 + q(0)/L, 2 + q(0)/L)`, and unconditional
  strict decay of `s(t)` whenever `V * κ * q(0) ^ 2 < m1 K (s(0))`.

## Source correspondence

- `ArXiv.tex`, Section 1 (`\eqref{equilibrium}`):
  `existsUnique_dimLipolysisSolution`, `IsDimLipolysisSolution.tendsto_equilibrium`.
- `ArXiv.tex`, Section 2 (Lemma 2.1 `\label{lem:globalbounds}`,
  lines 600–683): `IsSQSubsystemSolution.exp_neg_div_le_s`, `IsSQSubsystemSolution.q_pos`,
  `existsUnique_lipolysisSolution`, `global_bounds_and_exp_decay`, `lyapunov_exp_decay`,
  `q_le_qssaRoot_sMax`, `s_le_one_and_q_le_qssaRoot_one`, `q_le_qssaRoot_indep_of_L`,
  `q_le_qssaRoot_indep_of_L_ge_one`, `IsLipolysisSolution.tendsto_equilibrium`,
  `IsSQSubsystemSolution.s_deriv_neg`, `IsSQSubsystemSolution.strictAntiOn_s`.

## Formalization Notes

None. Note: in Lemma 2.1, the `L`-independent upper bound
`q(t) ≤ qssaRoot K V κ sMax` requires that the QSSA root at `sMax` exists, i.e.,
`0 < κ ∨ m1 K sMax < V` (as explicitly noted by the authors when introducing `\eqref{QSSA}` on
lines 873–874), which is included explicitly in `q_le_qssaRoot_sMax`,
`s_le_one_and_q_le_qssaRoot_one`, `q_le_qssaRoot_indep_of_L`, and
`q_le_qssaRoot_indep_of_L_ge_one`.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 4. Automatic Positivity, Global Well-Posedness, Lemma 2.1, and Equilibrium Convergence -/

private lemma hasDerivAt_min_zero_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[𝓝 r] fun x ↦ x ^ 2 := by
      filter_upwards [Iio_mem_nhds hr] with x hx; simp [min_eq_left hx.le]
    rw [min_eq_left hr.le]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      convert (hasDerivAt_id r).mul (hasDerivAt_id r) using 1
      · ext x; simp [sq]
      · simp [two_mul]
    exact hd.congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx; simp [min_eq_right hx.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma sq_nonneg_energy_deriv_le {K L V κ r sτ qτ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (hKr : 0 < K - r) (h1r : 0 < 1 - r) (hs_low : -r ≤ sτ) (hq_low : -r ≤ qτ) :
    2 * min sτ 0 * (-m1 K sτ + V * κ * qτ ^ 2) +
      2 * min qτ 0 * (L * (m1 K sτ - V * dgLoss κ qτ)) ≤
    (L / (K - r) + (2 * L * V / (1 - r) + 4 * L * V * κ * r)) *
      ((min sτ 0) ^ 2 + (min qτ 0) ^ 2) := by
  let Eτ : ℝ := (min sτ 0) ^ 2 + (min qτ 0) ^ 2
  have hKs_pos : 0 < K + sτ := by linarith
  have h1q_pos : 0 < 1 + qτ := by linarith
  have ht1 : 2 * min sτ 0 * (-m1 K sτ + V * κ * qτ ^ 2) ≤ 0 := by
    have hVK : min sτ 0 * (V * κ * qτ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by positivity)
    have hm1_term : min sτ 0 * (-m1 K sτ) ≤ 0 := by
      rcases le_or_gt sτ 0 with hs_le | hs_gt
      · rw [min_eq_left hs_le]; simp only [m1_def]
        have heq : sτ * (-(sτ / (K + sτ))) = -(sτ ^ 2 / (K + sτ)) := by ring
        rw [heq]; exact neg_nonpos.mpr (div_nonneg (_root_.sq_nonneg _) hKs_pos.le)
      · rw [min_eq_right hs_gt.le, zero_mul]
    linarith
  have ht2_m1 : 2 * min qτ 0 * (L * m1 K sτ) ≤ (L / (K - r)) * Eτ := by
    by_cases hq_le : qτ ≤ 0
    · by_cases hs_le : sτ ≤ 0
      · rw [min_eq_left hq_le]
        have h_m1_bound : -m1 K sτ ≤ (-min sτ 0) / (K - r) := by
          rw [min_eq_left hs_le]; simp only [m1_def]
          have h1 : -(sτ / (K + sτ)) = (-sτ) / (K + sτ) := by ring
          rw [h1]; exact div_le_div_of_nonneg_left (by linarith) hKr (by linarith)
        have hq_nn : 0 ≤ -min qτ 0 := by rw [min_eq_left hq_le]; linarith
        have hmul : 2 * qτ * (L * m1 K sτ) = 2 * L * ((-min qτ 0) * (-m1 K sτ)) := by
          rw [min_eq_left hq_le]; ring
        rw [hmul]
        calc 2 * L * ((-min qτ 0) * (-m1 K sτ))
          _ ≤ 2 * L * ((-min qτ 0) * ((-min sτ 0) / (K - r))) := by gcongr
          _ = (L / (K - r)) * (2 * (-min qτ 0) * (-min sτ 0)) := by ring
          _ ≤ (L / (K - r)) * Eτ := by
              have h2ab : 2 * (-min qτ 0) * (-min sτ 0) ≤ Eτ := by
                simp only [Eτ]; nlinarith [_root_.sq_nonneg (min sτ 0 - min qτ 0)]
              exact mul_le_mul_of_nonneg_left h2ab (div_nonneg hL.le hKr.le)
      · push Not at hs_le
        have hle0 : 2 * min qτ 0 * (L * m1 K sτ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right qτ 0])
            (mul_nonneg hL.le (m1_nonneg hK hs_le.le))
        have hCE : 0 ≤ (L / (K - r)) * Eτ :=
          mul_nonneg (div_nonneg hL.le hKr.le)
            (add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _))
        linarith
    · push Not at hq_le
      rw [min_eq_right hq_le.le, mul_zero, zero_mul]
      exact mul_nonneg (div_nonneg hL.le hKr.le)
        (add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _))
  have ht2_dg : 2 * min qτ 0 * (-L * V * dgLoss κ qτ) ≤
      (2 * L * V / (1 - r) + 4 * L * V * κ * r) * (min qτ 0) ^ 2 := by
    rcases le_or_gt qτ 0 with hq_le | hq_gt
    · rw [min_eq_left hq_le]
      have hκ_term : 2 * qτ * (-L * V * (2 * κ * qτ ^ 2)) ≤ 4 * L * V * κ * r * qτ ^ 2 := by
        have heq : 2 * qτ * (-L * V * (2 * κ * qτ ^ 2)) = 4 * L * V * κ * (-qτ) * qτ ^ 2 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (_root_.sq_nonneg _)
      have hm2_term : 2 * qτ * (-L * V * m2 qτ) ≤ (2 * L * V / (1 - r)) * qτ ^ 2 := by
        simp only [m2_def]
        have h1 : 2 * qτ * (-L * V * (qτ / (1 + qτ))) = -(2 * L * V * qτ ^ 2 / (1 + qτ)) := by ring
        have hpos_m : 0 ≤ 2 * L * V * qτ ^ 2 / (1 + qτ) := div_nonneg (by positivity) h1q_pos.le
        have hpos_r : 0 ≤ (2 * L * V / (1 - r)) * qτ ^ 2 :=
          mul_nonneg (div_nonneg (by positivity) h1r.le) (_root_.sq_nonneg _)
        linarith
      have hdg_split : 2 * qτ * (-L * V * dgLoss κ qτ) =
          2 * qτ * (-L * V * m2 qτ) + 2 * qτ * (-L * V * (2 * κ * qτ ^ 2)) := by
        simp only [dgLoss_def]; ring
      linarith
    · rw [min_eq_right hq_gt.le, mul_zero, zero_mul, sq, mul_zero, mul_zero]
  have hq_le_E : (min qτ 0) ^ 2 ≤ Eτ := le_add_of_nonneg_left (_root_.sq_nonneg _)
  have h2LV_nn : 0 ≤ 2 * L * V / (1 - r) + 4 * L * V * κ * r :=
    add_nonneg (div_nonneg (by positivity) h1r.le) (by positivity)
  calc 2 * min sτ 0 * (-m1 K sτ + V * κ * qτ ^ 2) +
        2 * min qτ 0 * (L * (m1 K sτ - V * dgLoss κ qτ))
    _ ≤ 0 + (2 * min qτ 0 * (L * m1 K sτ) + 2 * min qτ 0 * (-L * V * dgLoss κ qτ)) := by linarith
    _ ≤ (L / (K - r)) * Eτ +
          (2 * L * V / (1 - r) + 4 * L * V * κ * r) * (min qτ 0) ^ 2 := by linarith
    _ ≤ (L / (K - r)) * Eτ + (2 * L * V / (1 - r) + 4 * L * V * κ * r) * Eτ := by gcongr
    _ = (L / (K - r) + (2 * L * V / (1 - r) + 4 * L * V * κ * r)) * Eτ := by ring

/-- On `[0, ∞)`, any solution of the closed `(s, q)` subsystem with `0 < K`, `0 < L`, `0 < V`,
`0 ≤ κ`, `0 ≤ s 0`, and `0 ≤ q 0` stays nonnegative: `0 ≤ s t` and `0 ≤ q t` for all `t ≥ 0`. -/
theorem IsSQSubsystemSolution.sq_nonneg {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : 0 ≤ s 0) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ s t ∧ 0 ≤ q t := by
  classical
  let r : ℝ := min (K / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hK) (by norm_num)
  have hKr : 0 < K - r := by have := min_le_left (K / 2) (1 / 2); linarith
  have h1r : 0 < 1 - r := by have := min_le_right (K / 2) (1 / 2); linarith
  let Φ : ℝ → ℝ := fun τ ↦ min (s τ) (q τ)
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
    (hsq.continuousOn_s.mono Icc_subset_Ici_self).inf
      (hsq.continuousOn_q.mono Icc_subset_Ici_self)
  suffices hΦ_nn : ∀ τ ∈ Icc 0 t, 0 ≤ Φ τ by
    have hτ := hΦ_nn t ⟨ht, le_rfl⟩
    exact ⟨hτ.trans (min_le_left _ _), hτ.trans (min_le_right _ _)⟩
  by_contra hneg_ex
  push Not at hneg_ex
  obtain ⟨t₁, ht₁, hΦ₁⟩ := hneg_ex
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (by rintro rfl; linarith [le_min hs0 hq0])
  let g : ℝ → ℝ := fun τ ↦ Φ τ + r
  have hg_cont : ContinuousOn g (Icc 0 t₁) :=
    (hΦ_cont.mono (Icc_subset_Icc_right ht₁.2)).add continuousOn_const
  let S : Set ℝ := {τ ∈ Icc 0 t₁ | g τ ≤ 0}
  let T_hit : ℝ := if ∀ τ ∈ Icc 0 t₁, 0 ≤ g τ then t₁ else sInf S
  have hT_mem : T_hit ∈ Ioc 0 t₁ := by
    by_cases hall : ∀ τ ∈ Icc 0 t₁, 0 ≤ g τ
    · have hTeq : T_hit = t₁ := ite_eq_left_iff.mpr fun h ↦ absurd hall h
      rw [hTeq]
      exact ⟨ht₁_pos, le_rfl⟩
    · have hTeq : T_hit = sInf S := ite_eq_right_iff.mpr fun h ↦ absurd h hall
      rw [hTeq]
      push Not at hall
      obtain ⟨τ₀, hτ₀, hτ₀_neg⟩ := hall
      have hS_closed : IsClosed S :=
        hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨τ₀, hτ₀, hτ₀_neg.le⟩ ⟨0, fun _ h ↦ h.1.1⟩
      have h0_lt : 0 < sInf S := lt_of_le_of_ne hS_mem.1.1 (by
        rintro heq
        have hg0 : g 0 ≤ 0 := heq ▸ hS_mem.2
        have : 0 ≤ Φ 0 := le_min hs0 hq0
        linarith)
      exact ⟨h0_lt, hS_mem.1.2⟩
  have hlow : ∀ τ ∈ Ico 0 T_hit, -r ≤ s τ ∧ -r ≤ q τ := fun τ hτ ↦ by
    have hτ_mem : τ ∈ Icc 0 t₁ := ⟨hτ.1, hτ.2.le.trans hT_mem.2⟩
    have hgτ : 0 ≤ g τ := by
      by_cases hall : ∀ x ∈ Icc 0 t₁, 0 ≤ g x
      · exact hall τ hτ_mem
      · by_contra hlt
        push Not at hlt
        have hT_def : T_hit = sInf S := ite_eq_right_iff.mpr fun h ↦ absurd h hall
        have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
        have hmemS : τ ∈ S := ⟨hτ_mem, hlt.le⟩
        have hle : sInf S ≤ τ := csInf_le hbdd hmemS
        linarith [hτ.2, hT_def]
    have hΦ_ge : -r ≤ Φ τ := by linarith
    exact ⟨hΦ_ge.trans (min_le_left _ _), hΦ_ge.trans (min_le_right _ _)⟩
  have hΦ_T : Φ T_hit < 0 := by
    by_cases hall : ∀ τ ∈ Icc 0 t₁, 0 ≤ g τ
    · have hTeq : T_hit = t₁ := ite_eq_left_iff.mpr fun h ↦ absurd hall h
      rwa [hTeq]
    · push Not at hall
      obtain ⟨τ₀, hτ₀, hτ₀_neg⟩ := hall
      have hS_closed : IsClosed S :=
        hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨τ₀, hτ₀, hτ₀_neg.le⟩ ⟨0, fun _ h ↦ h.1.1⟩
      have hTeq : T_hit = sInf S := ite_eq_right_iff.mpr fun h ↦ absurd h fun h0 ↦
        not_lt.mpr (h0 τ₀ hτ₀) hτ₀_neg
      have hgT : g T_hit ≤ 0 := hTeq ▸ hS_mem.2
      linarith
  let E : ℝ → ℝ := fun τ ↦ (min (s τ) 0) ^ 2 + (min (q τ) 0) ^ 2
  let C : ℝ := L / (K - r) + (2 * L * V / (1 - r) + 4 * L * V * κ * r)
  have hE_cont : ContinuousOn E (Icc 0 T_hit) :=
    (ContinuousOn.pow ((hsq.continuousOn_s.mono Icc_subset_Ici_self).inf continuousOn_const) 2).add
      (ContinuousOn.pow ((hsq.continuousOn_q.mono Icc_subset_Ici_self).inf continuousOn_const) 2)
  have hE_deriv : ∀ τ ∈ Ioo 0 T_hit,
      HasDerivAt E (2 * min (s τ) 0 * (-m1 K (s τ) + V * κ * q τ ^ 2) +
        2 * min (q τ) 0 * (L * (m1 K (s τ) - V * dgLoss κ (q τ)))) τ := fun τ hτ ↦
    ((hasDerivAt_min_zero_sq (s τ)).comp τ (hsq.hasDerivAt_s hτ.1)).add
      ((hasDerivAt_min_zero_sq (q τ)).comp τ (hsq.hasDerivAt_q hτ.1))
  have hE_le : ∀ τ ∈ Ioo 0 T_hit, deriv E τ ≤ C * E τ := fun τ hτ ↦ by
    rw [(hE_deriv τ hτ).deriv]
    obtain ⟨hs_low, hq_low⟩ := hlow τ ⟨hτ.1.le, hτ.2⟩
    exact sq_nonneg_energy_deriv_le hK hL hV hκ hr_pos.le hKr h1r hs_low hq_low
  have hE0 : E 0 = 0 := by simp [E, min_eq_right hs0, min_eq_right hq0]
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun τ hτ ↦ (hE_deriv τ hτ).differentiableAt) hE0
    (fun _ _ ↦ add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _)) hE_le
  have hET := hE_zero ⟨hT_mem.1.le, le_rfl⟩
  have hsq_pos : 0 < E T_hit := by
    rcases min_choice (s T_hit) (q T_hit) with hm | hm
    · have hsT : s T_hit < 0 := by simpa [Φ, hm] using hΦ_T
      have hs_sq : 0 < (min (s T_hit) 0) ^ 2 := by rw [min_eq_left hsT.le]; exact sq_pos_of_neg hsT
      exact add_pos_of_pos_of_nonneg hs_sq (_root_.sq_nonneg _)
    · have hqT : q T_hit < 0 := by simpa [Φ, hm] using hΦ_T
      have hq_sq : 0 < (min (q T_hit) 0) ^ 2 := by rw [min_eq_left hqT.le]; exact sq_pos_of_neg hqT
      exact add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) hq_sq
  linarith

/-- Lower exponential bound `Real.exp (-t / K) ≤ s t` (and hence `0 < s t`) for any `(s, q)`
subsystem solution with `s 0 = 1`, `0 ≤ q 0`, `0 < K`, `0 < L`, `0 < V`, `0 ≤ κ`. -/
theorem IsSQSubsystemSolution.exp_neg_div_le_s {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / K) ≤ s t := by
  have hs_nn : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ s τ := fun τ hτ ↦
    (hsq.sq_nonneg hK hL hV hκ (by linarith) hq0 hτ).1
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    (f := s) (f' := fun τ ↦ -m1 K (s τ) + V * κ * q τ ^ 2) (q := fun _ ↦ 1 / K)
    (hsq.continuousOn_s.mono Icc_subset_Ici_self) continuousOn_const intervalIntegrable_const
    (fun τ hτ ↦ hsq.hasDerivAt_s hτ.1)
    (fun τ hτ ↦ by
      have hsτ : 0 ≤ s τ := hs_nn τ hτ.1.le
      have hKs : K ≤ K + s τ := by linarith
      have hm1_le : m1 K (s τ) ≤ s τ / K := by
        simp only [m1_def]; exact div_le_div_of_nonneg_left hsτ hK hKs
      have hVK_nn : 0 ≤ V * κ * q τ ^ 2 := by positivity
      calc 0 ≤ -(s τ / K) + V * κ * q τ ^ 2 + (1 / K) * s τ := by ring_nf; exact hVK_nn
        _ ≤ (-m1 K (s τ) + V * κ * q τ ^ 2) + (1 / K) * s τ := by linarith)
  simpa [hs0, intervalIntegral.integral_const, smul_eq_mul, neg_div, mul_comm, div_eq_mul_inv]
    using hcomp

/-- Strict positivity `0 < s t` for all `t ≥ 0`. -/
theorem IsSQSubsystemSolution.s_pos {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < s t :=
  (Real.exp_pos (-t / K)).trans_le (hsq.exp_neg_div_le_s hK hL hV hκ hs0 hq0 ht)

/-- Nonnegativity of `q t` for all `t ≥ 0`. -/
theorem IsSQSubsystemSolution.q_nonneg {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : 0 ≤ s 0) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ q t :=
  (hsq.sq_nonneg hK hL hV hκ hs0 hq0 ht).2

/-- Strict positivity `0 < q t` for ALL `t > 0` whenever `s 0 = 1` and `0 ≤ q 0`. -/
theorem IsSQSubsystemSolution.q_pos {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 < t) :
    0 < q t := by
  obtain ⟨qMax, hqMax⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsq.continuousOn_q.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
  let R : ℝ := L * V * (1 + 2 * κ * max qMax 0)
  let c : ℝ := L * m1 K (Real.exp (-t / K))
  have hc_pos : 0 < c := mul_pos hL (m1_pos hK (Real.exp_pos _))
  have hineq : ∀ τ ∈ Ioo 0 t,
      c ≤ L * (m1 K (s τ) - V * dgLoss κ (q τ)) + R * q τ := by
    intro τ hτ
    have hqτ_nn : 0 ≤ q τ := hsq.q_nonneg hK hL hV hκ (by linarith) hq0 hτ.1.le
    have hqτ_le : q τ ≤ max qMax 0 := by
      have habs : |q τ| ≤ qMax := by
        simpa [Real.norm_eq_abs] using hqMax τ (Ioo_subset_Icc_self hτ)
      exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
    have hsτ_ge : Real.exp (-t / K) ≤ s τ := by
      have hexp_le : Real.exp (-t / K) ≤ Real.exp (-τ / K) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hτ.2]) hK.le)
      exact hexp_le.trans (hsq.exp_neg_div_le_s hK hL hV hκ hs0 hq0 hτ.1.le)
    have hm1_ge : m1 K (Real.exp (-t / K)) ≤ m1 K (s τ) :=
      (strictMonoOn_m1_Ici hK).monotoneOn (Real.exp_pos _).le
        ((Real.exp_pos _).le.trans hsτ_ge) hsτ_ge
    have hdg_le : dgLoss κ (q τ) ≤ (1 + 2 * κ * max qMax 0) * q τ := by
      simp only [dgLoss_def, m2_def]
      have hm2_le : q τ / (1 + q τ) ≤ q τ := div_le_self hqτ_nn (by linarith)
      have hsq_le : 2 * κ * q τ ^ 2 ≤ 2 * κ * max qMax 0 * q τ := by
        have hmul : 2 * κ * q τ ≤ 2 * κ * max qMax 0 :=
          mul_le_mul_of_nonneg_left hqτ_le (mul_nonneg (by norm_num) hκ)
        calc 2 * κ * q τ ^ 2 = (2 * κ * q τ) * q τ := by ring
          _ ≤ (2 * κ * max qMax 0) * q τ := mul_le_mul_of_nonneg_right hmul hqτ_nn
      linarith
    have hLV_dg : L * V * dgLoss κ (q τ) ≤ R * q τ :=
      (mul_le_mul_of_nonneg_left hdg_le (mul_pos hL hV).le).trans_eq (by simp only [R]; ring)
    have h1 : c ≤ L * m1 K (s τ) := mul_le_mul_of_nonneg_left hm1_ge hL.le
    linarith
  let f : ℝ → ℝ := fun τ ↦ q τ * Real.exp (R * τ)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (hsq.continuousOn_q.mono Icc_subset_Ici_self).mul
      (by fun_prop : Continuous fun τ ↦ Real.exp (R * τ)).continuousOn
  have hf_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt f ((L * (m1 K (s τ) - V * dgLoss κ (q τ)) + R * q τ) * Real.exp (R * τ)) τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun u ↦ Real.exp (R * u)) (Real.exp (R * τ) * (R * 1)) τ :=
      ((hasDerivAt_id τ).const_mul R).exp
    convert (hsq.hasDerivAt_q hτ.1).mul hexp using 1; ring
  have hmono : StrictMonoOn f (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hf_cont fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    rw [(hf_deriv τ hτ).deriv]
    exact mul_pos (lt_of_lt_of_le hc_pos (hineq τ hτ)) (Real.exp_pos _)
  have h0_lt := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hf0_nn : 0 ≤ f 0 := by simp [f, hq0]
  exact pos_of_mul_pos_left (hf0_nn.trans_lt h0_lt) (Real.exp_pos _).le

/-- Nonnegativity of `p` and `f` on `[0, ∞)` when `p 0 = 0`, `f 0 = 0`, `s 0 = 1`, `0 ≤ q 0`. -/
theorem IsLipolysisSolution.p_nonneg_f_nonneg {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ p t ∧ 0 ≤ f t := by
  have hsq := hsol.toSQSubsystem
  have hp_mono : MonotoneOn p (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hsol.continuousOn_p
      (fun τ hτ ↦ (hsol τ (interior_subset hτ)).2.2.1.mono interior_subset) fun τ hτ ↦ ?_
    have hq_nn := hsq.q_nonneg hK hL hV hκ (by linarith) hq0 (interior_subset hτ)
    exact mul_nonneg hV.le (add_nonneg (m2_nonneg hq_nn) (by positivity))
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hsol.continuousOn_f
      (fun τ hτ ↦ (hsol τ (interior_subset hτ)).2.2.2.mono interior_subset) fun τ hτ ↦ ?_
    have hτ' := interior_subset hτ
    have hs_nn := (hsq.sq_nonneg hK hL hV hκ (by linarith) hq0 hτ').1
    have hq_nn := hsq.q_nonneg hK hL hV hκ (by linarith) hq0 hτ'
    exact add_nonneg (m1_nonneg hK hs_nn) (mul_nonneg hV.le (m2_nonneg hq_nn))
  exact ⟨hp0 ▸ hp_mono (le_refl 0) ht ht, hf0 ▸ hf_mono (le_refl 0) ht ht⟩

private lemma lipschitz_projIcc_real {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(Set.projIcc a b hab x : ℝ) - (Set.projIcc a b hab y : ℝ)| ≤ |x - y| := by
  simpa [Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc hab).dist_le_mul x y

private def clampedSQField (K L V κ sMax qMax : ℝ) (hsMax : 0 ≤ sMax) (hqMax : 0 ≤ qMax)
    (_ : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let s : ℝ := Set.projIcc 0 sMax hsMax u.1
  let q : ℝ := Set.projIcc 0 qMax hqMax u.2
  (-m1 K s + V * κ * q ^ 2, L * (m1 K s - V * dgLoss κ q))

private lemma clampedSQField_lipschitz {K L V κ sMax qMax : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsMax : 0 ≤ sMax) (hqMax : 0 ≤ qMax) :
    ∃ Lip : ℝ, 0 ≤ Lip ∧ ∀ t u v,
      ‖clampedSQField K L V κ sMax qMax hsMax hqMax t u -
        clampedSQField K L V κ sMax qMax hsMax hqMax t v‖ ≤ Lip * ‖u - v‖ := by
  let Ls : ℝ := 1 / K
  let Lq : ℝ := V * (1 + 4 * κ * qMax)
  refine ⟨max (Ls + V * 2 * κ * qMax) (L * (Ls + Lq)), by positivity, fun _ u v ↦ ?_⟩
  let su : ℝ := Set.projIcc 0 sMax hsMax u.1
  let sv : ℝ := Set.projIcc 0 sMax hsMax v.1
  let qu : ℝ := Set.projIcc 0 qMax hqMax u.2
  let qv : ℝ := Set.projIcc 0 qMax hqMax v.2
  have hsu : su ∈ Icc 0 sMax := (Set.projIcc 0 sMax hsMax u.1).2
  have hsv : sv ∈ Icc 0 sMax := (Set.projIcc 0 sMax hsMax v.1).2
  have hqu : qu ∈ Icc 0 qMax := (Set.projIcc 0 qMax hqMax u.2).2
  have hqv : qv ∈ Icc 0 qMax := (Set.projIcc 0 qMax hqMax v.2).2
  have hsu0 : 0 ≤ su := hsu.1
  have hsv0 : 0 ≤ sv := hsv.1
  have hqu0 : 0 ≤ qu := hqu.1
  have hqv0 : 0 ≤ qv := hqv.1
  have hm1_lip : |m1 K su - m1 K sv| ≤ Ls * |u.1 - v.1| := by
    have hdiff : m1 K su - m1 K sv = K * (su - sv) / ((K + su) * (K + sv)) := by
      simp only [m1_def]
      have h1 : K + su ≠ 0 := by linarith
      have h2 : K + sv ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    have hden : K ^ 2 ≤ (K + su) * (K + sv) := by nlinarith
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
    have hKsu : 0 < K + su := add_pos_of_pos_of_nonneg hK hsu0
    have hKsv : 0 < K + sv := add_pos_of_pos_of_nonneg hK hsv0
    calc |m1 K su - m1 K sv|
      _ = K * |su - sv| / ((K + su) * (K + sv)) := by
          rw [hdiff, abs_div, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos hKsu hKsv)]
      _ ≤ K * |su - sv| / K ^ 2 := div_le_div_of_nonneg_left (by positivity) hK2 hden
      _ = Ls * |su - sv| := by simp only [Ls]; field_simp [hK.ne']
      _ ≤ Ls * |u.1 - v.1| := mul_le_mul_of_nonneg_left (lipschitz_projIcc_real hsMax u.1 v.1)
          (by positivity)
  have hm2_lip : |m2 qu - m2 qv| ≤ |u.2 - v.2| := by
    have hdiff : m2 qu - m2 qv = (qu - qv) / ((1 + qu) * (1 + qv)) := by
      simp only [m2_def]
      have h1 : (1 : ℝ) + qu ≠ 0 := by linarith
      have h2 : (1 : ℝ) + qv ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    have hden : 1 ≤ (1 + qu) * (1 + qv) := by nlinarith
    have h1qu : 0 < (1 : ℝ) + qu := add_pos_of_pos_of_nonneg zero_lt_one hqu0
    have h1qv : 0 < (1 : ℝ) + qv := add_pos_of_pos_of_nonneg zero_lt_one hqv0
    calc |m2 qu - m2 qv|
      _ = |qu - qv| / ((1 + qu) * (1 + qv)) := by
          rw [hdiff, abs_div, abs_of_pos (mul_pos h1qu h1qv)]
      _ ≤ |qu - qv| := div_le_self (abs_nonneg _) hden
      _ ≤ |u.2 - v.2| := lipschitz_projIcc_real hqMax u.2 v.2
  have hq2_lip : |qu ^ 2 - qv ^ 2| ≤ 2 * qMax * |u.2 - v.2| := by
    have hdiff : qu ^ 2 - qv ^ 2 = (qu + qv) * (qu - qv) := by ring
    have hquM : qu ≤ qMax := hqu.2
    have hqvM : qv ≤ qMax := hqv.2
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg hqu0 hqv0)]
    calc (qu + qv) * |qu - qv|
      _ ≤ (2 * qMax) * |qu - qv| := mul_le_mul_of_nonneg_right (by linarith)
          (abs_nonneg _)
      _ ≤ 2 * qMax * |u.2 - v.2| := mul_le_mul_of_nonneg_left (lipschitz_projIcc_real hqMax u.2 v.2)
          (by positivity)
  have hu1 : |u.1 - v.1| ≤ ‖u - v‖ := (norm_fst_le (u - v))
  have hu2 : |u.2 - v.2| ≤ ‖u - v‖ := (norm_snd_le (u - v))
  have hc1 : |(-m1 K su + V * κ * qu ^ 2) - (-m1 K sv + V * κ * qv ^ 2)| ≤
      (Ls + V * 2 * κ * qMax) * ‖u - v‖ := by
    have hrew : (-m1 K su + V * κ * qu ^ 2) - (-m1 K sv + V * κ * qv ^ 2) =
        -(m1 K su - m1 K sv) + V * κ * (qu ^ 2 - qv ^ 2) := by ring
    rw [hrew]
    calc |-(m1 K su - m1 K sv) + V * κ * (qu ^ 2 - qv ^ 2)|
      _ ≤ |-(m1 K su - m1 K sv)| + |V * κ * (qu ^ 2 - qv ^ 2)| := abs_add_le _ _
      _ = |m1 K su - m1 K sv| + V * κ * |qu ^ 2 - qv ^ 2| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hV.le hκ)]
      _ ≤ Ls * |u.1 - v.1| + V * κ * (2 * qMax * |u.2 - v.2|) := by gcongr
      _ ≤ Ls * ‖u - v‖ + V * κ * (2 * qMax * ‖u - v‖) := by gcongr
      _ = (Ls + V * 2 * κ * qMax) * ‖u - v‖ := by ring
  have hc2 : |L * (m1 K su - V * dgLoss κ qu) - L * (m1 K sv - V * dgLoss κ qv)| ≤
      (L * (Ls + Lq)) * ‖u - v‖ := by
    have hrew : L * (m1 K su - V * dgLoss κ qu) - L * (m1 K sv - V * dgLoss κ qv) =
        L * ((m1 K su - m1 K sv) - V * ((m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2))) := by
      simp only [dgLoss_def]; ring
    rw [hrew, abs_mul, abs_of_pos hL]
    have hdg : |V * ((m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2))| ≤ Lq * ‖u - v‖ := by
      rw [abs_mul, abs_of_pos hV]
      have htri : |(m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2)| ≤
          |m2 qu - m2 qv| + 2 * κ * |qu ^ 2 - qv ^ 2| := by
        calc |(m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2)|
          _ ≤ |m2 qu - m2 qv| + |2 * κ * (qu ^ 2 - qv ^ 2)| := abs_add_le _ _
          _ = |m2 qu - m2 qv| + 2 * κ * |qu ^ 2 - qv ^ 2| := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hκ)]
      calc V * |(m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2)|
        _ ≤ V * (|m2 qu - m2 qv| + 2 * κ * |qu ^ 2 - qv ^ 2|) := by gcongr
        _ ≤ V * (|u.2 - v.2| + 2 * κ * (2 * qMax * |u.2 - v.2|)) := by gcongr
        _ ≤ V * (‖u - v‖ + 2 * κ * (2 * qMax * ‖u - v‖)) := by gcongr
        _ = Lq * ‖u - v‖ := by simp only [Lq]; ring
    calc L * |(m1 K su - m1 K sv) - V * ((m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2))|
      _ ≤ L * (|m1 K su - m1 K sv| + |V * ((m2 qu - m2 qv) + 2 * κ * (qu ^ 2 - qv ^ 2))|) := by
          gcongr; exact abs_sub _ _
      _ ≤ L * (Ls * ‖u - v‖ + Lq * ‖u - v‖) := by
          gcongr; exact hm1_lip.trans (mul_le_mul_of_nonneg_left hu1 (by positivity))
      _ = (L * (Ls + Lq)) * ‖u - v‖ := by ring
  rw [Prod.norm_def]
  exact max_le (hc1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hc2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma sq_box_bounds_of_sol {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q) (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0)
    {t : ℝ} (ht : 0 ≤ t) :
    s t ≤ 1 + 2 * q 0 / (3 * L) ∧ q t ≤ L + q 0 := by
  have hsol := hsq.toLipolysisSolution
    (fun τ hτ ↦ by linarith [(hsq.sq_nonneg hK hL hV hκ (by linarith) hq0 hτ).1])
    (fun τ hτ ↦ by linarith [(hsq.sq_nonneg hK hL hV hκ (by linarith) hq0 hτ).2])
  have hp0 : (fun τ ↦ ∫ u in (0 : ℝ)..τ, V * (m2 (q u) + κ * q u ^ 2)) 0 = 0 :=
    intervalIntegral.integral_same
  have hf0 : (fun τ ↦ ∫ u in (0 : ℝ)..τ, (m1 K (s u) + V * m2 (q u))) 0 = 0 :=
    intervalIntegral.integral_same
  have hfa := nondim_fattyAcid_conservation hL hsol hs0 hp0 hf0 ht
  have hgl := nondim_glycerol_conservation hL hsol hs0 hp0 ht
  have ⟨hs_nn, hq_nn⟩ := hsq.sq_nonneg hK hL hV hκ (by linarith) hq0 ht
  have ⟨hp_nn, hf_nn⟩ := hsol.p_nonneg_f_nonneg hK hL hV hκ hs0 hq0 hp0 hf0 ht
  have h2qL_nn : 0 ≤ 2 * q t / L := div_nonneg (by linarith) hL.le
  constructor
  · have h3s : 3 * s t ≤ 3 + 2 * q 0 / L := by linarith
    have hmul := div_le_div_of_nonneg_right h3s (by norm_num : (0 : ℝ) ≤ 3)
    linarith [show (3 + 2 * q 0 / L) / 3 = 1 + 2 * q 0 / (3 * L) by ring]
  · have hq_div_le : q t / L ≤ 1 + q 0 / L := by linarith
    have hmul := mul_le_mul_of_nonneg_left hq_div_le hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at hmul
    linarith [show L * (1 + q 0 / L) = L + q 0 by field_simp [hL.ne']]

private lemma clampedSQ_nonneg {K L V κ q₀ sMax qMax : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀)
    (hsMax : 0 ≤ sMax) (hqMax : 0 ≤ qMax) {u : ℝ → ℝ × ℝ}
    (hu : ODE.IsGlobalODESolutionIci (clampedSQField K L V κ sMax qMax hsMax hqMax) (1, q₀) u)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    0 ≤ (u t).1 ∧ 0 ≤ (u t).2 := by
  let f := clampedSQField K L V κ sMax qMax hsMax hqMax
  let s : ℝ → ℝ := fun τ ↦ (u τ).1
  let q : ℝ → ℝ := fun τ ↦ (u τ).2
  have hu0s : s 0 = 1 := congrArg Prod.fst hu.apply_zero
  have hu0q : q 0 = q₀ := congrArg Prod.snd hu.apply_zero
  have hs_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt s (f τ (u τ)).1 (Ici 0) τ := fun τ hτ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt hτ)
  have hq_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt q (f τ (u τ)).2 (Ici 0) τ := fun τ hτ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt hτ)
  have hus_cont : ContinuousOn s (Ici 0) := continuous_fst.comp_continuousOn hu.continuousOn
  have huq_cont : ContinuousOn q (Ici 0) := continuous_snd.comp_continuousOn hu.continuousOn
  let E : ℝ → ℝ := fun τ ↦ (min (s τ) 0) ^ 2 + (min (q τ) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    (ContinuousOn.pow ((hus_cont.mono Icc_subset_Ici_self).inf continuousOn_const) 2).add
      (ContinuousOn.pow ((huq_cont.mono Icc_subset_Ici_self).inf continuousOn_const) 2)
  have hE_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt E (2 * min (s τ) 0 * (f τ (u τ)).1 + 2 * min (q τ) 0 * (f τ (u τ)).2) τ :=
    fun τ hτ ↦
      ((hasDerivAt_min_zero_sq (s τ)).comp τ
        ((hs_deriv τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1))).add
        ((hasDerivAt_min_zero_sq (q τ)).comp τ
          ((hq_deriv τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)))
  let C : ℝ := L / K + 2 * L * V
  have hE_le : ∀ τ ∈ Ioo 0 t, deriv E τ ≤ C * E τ := fun τ hτ ↦ by
    rw [(hE_deriv τ hτ).deriv]
    let sc : ℝ := Set.projIcc 0 sMax hsMax (s τ)
    let qc : ℝ := Set.projIcc 0 qMax hqMax (q τ)
    have hsc_nn : 0 ≤ sc := (Set.projIcc 0 sMax hsMax (s τ)).2.1
    have hqc_nn : 0 ≤ qc := (Set.projIcc 0 qMax hqMax (q τ)).2.1
    have ht1 : 2 * min (s τ) 0 * (-m1 K sc + V * κ * qc ^ 2) ≤ 0 := by
      have hVK : min (s τ) 0 * (V * κ * qc ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by positivity)
      have hm1_t : min (s τ) 0 * (-m1 K sc) ≤ 0 := by
        rcases le_or_gt (s τ) 0 with hs_le | hs_gt
        · have hsc0 : sc = 0 := congrArg Subtype.val (Set.projIcc_of_le_left hsMax hs_le)
          simp [hsc0]
        · rw [min_eq_right hs_gt.le, zero_mul]
      linarith
    have ht2 : 2 * min (q τ) 0 * (L * (m1 K sc - V * dgLoss κ qc)) ≤ 0 := by
      rcases le_or_gt (q τ) 0 with hq_le | hq_gt
      · have hqc0 : qc = 0 := congrArg Subtype.val (Set.projIcc_of_le_left hqMax hq_le)
        have hm1_nn : 0 ≤ m1 K sc := m1_nonneg hK hsc_nn
        have hdg0 : dgLoss κ qc = 0 := by simp [hqc0]
        rw [hdg0, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (q τ) 0])
          (mul_nonneg hL.le hm1_nn)
      · rw [min_eq_right hq_gt.le, mul_zero, zero_mul]
    have hCE : 0 ≤ C * E τ :=
      mul_nonneg (by positivity) (add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _))
    change 2 * min (s τ) 0 * (-m1 K sc + V * κ * qc ^ 2) +
        2 * min (q τ) 0 * (L * (m1 K sc - V * dgLoss κ qc)) ≤ C * E τ
    linarith
  have hE0 : E 0 = 0 := by simp [E, hu0s, hu0q, min_eq_right hq₀]
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun τ hτ ↦ (hE_deriv τ hτ).differentiableAt) hE0
    (fun _ _ ↦ add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _)) hE_le
  have hEt := hE_zero ⟨ht, le_rfl⟩
  have hs_sq : (min (s t) 0) ^ 2 = 0 := by
    have : 0 ≤ (min (q t) 0) ^ 2 := _root_.sq_nonneg _
    linarith [_root_.sq_nonneg (min (s t) 0)]
  have hq_sq : (min (q t) 0) ^ 2 = 0 := by
    have : 0 ≤ (min (s t) 0) ^ 2 := _root_.sq_nonneg _
    linarith [_root_.sq_nonneg (min (q t) 0)]
  exact ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp hs_sq),
         min_eq_right_iff.mp (sq_eq_zero_iff.mp hq_sq)⟩

/-- Canonical global `(s, q)` existence and uniqueness on `[0, ∞)` with `s 0 = 1, q 0 = q₀ ≥ 0`. -/
theorem existsUnique_sqSubsystemSolution {K L V κ q₀ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀) :
    ∃ (s q : ℝ → ℝ), IsSQSubsystemSolution K L V κ s q ∧ s 0 = 1 ∧ q 0 = q₀ ∧
      ∀ (s' q' : ℝ → ℝ), IsSQSubsystemSolution K L V κ s' q' → s' 0 = 1 → q' 0 = q₀ →
        EqOn s' s (Ici 0) ∧ EqOn q' q (Ici 0) := by
  let sMax : ℝ := 1 + 2 * q₀ / (3 * L)
  let qMax : ℝ := L + q₀
  have hsMax : 0 ≤ sMax := by positivity
  have hqMax : 0 ≤ qMax := by linarith
  obtain ⟨Lip, _, hLip⟩ := clampedSQField_lipschitz hK hL hV hκ hsMax hqMax
  let f := clampedSQField K L V κ sMax qMax hsMax hqMax
  obtain ⟨u, hu⟩ := ODE.exists_isGlobalODESolutionIci (f := f) (L := fun _ ↦ Lip)
    continuousOn_const (fun _ ↦ continuousOn_const) (fun t _ ↦ hLip t) ((1 : ℝ), q₀)
  let s : ℝ → ℝ := fun t ↦ (u t).1
  let q : ℝ → ℝ := fun t ↦ (u t).2
  have hu0s : s 0 = 1 := congrArg Prod.fst hu.apply_zero
  have hu0q : q 0 = q₀ := congrArg Prod.snd hu.apply_zero
  have hs_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (f t (u t)).1 (Ici 0) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hq_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (f t (u t)).2 (Ici 0) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hus_cont : ContinuousOn s (Ici 0) := continuous_fst.comp_continuousOn hu.continuousOn
  have huq_cont : ContinuousOn q (Ici 0) := continuous_snd.comp_continuousOn hu.continuousOn
  have hsq_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ s t ∧ 0 ≤ q t :=
    fun _ ht ↦ clampedSQ_nonneg hK hL hV hκ hq₀ hsMax hqMax hu ht
  have hbox : ∀ t ∈ Ici (0 : ℝ), s t ≤ sMax ∧ q t ≤ qMax := by
    intro t ht
    have hcomb1 : AntitoneOn (fun τ ↦ s τ + q τ / L) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (hus_cont.add (huq_cont.div_const L))
        (fun τ hτ ↦ ((hs_deriv τ (interior_subset hτ)).add
          ((hq_deriv τ (interior_subset hτ)).div_const L)).mono interior_subset)
        fun τ hτ ↦ ?_
      let sc : ℝ := Set.projIcc 0 sMax hsMax (s τ)
      let qc : ℝ := Set.projIcc 0 qMax hqMax (q τ)
      have hqc_nn : 0 ≤ qc := (Set.projIcc 0 qMax hqMax (q τ)).2.1
      change (-m1 K sc + V * κ * qc ^ 2) + L * (m1 K sc - V * dgLoss κ qc) / L ≤ 0
      have heq : (-m1 K sc + V * κ * qc ^ 2) + L * (m1 K sc - V * dgLoss κ qc) / L =
          -V * (m2 qc + κ * qc ^ 2) := by
        simp only [dgLoss_def]; field_simp [hL.ne']; ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (add_nonneg (m2_nonneg hqc_nn) (by positivity))
    have hcomb2 : AntitoneOn (fun τ ↦ 3 * s τ + 2 * q τ / L) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        ((continuousOn_const.mul hus_cont).add ((continuousOn_const.mul huq_cont).div_const L))
        (fun τ hτ ↦ (((hs_deriv τ (interior_subset hτ)).const_mul 3).add
          (((hq_deriv τ (interior_subset hτ)).const_mul 2).div_const L)).mono interior_subset)
        fun τ hτ ↦ ?_
      let sc : ℝ := Set.projIcc 0 sMax hsMax (s τ)
      let qc : ℝ := Set.projIcc 0 qMax hqMax (q τ)
      have hsc_nn : 0 ≤ sc := (Set.projIcc 0 sMax hsMax (s τ)).2.1
      have hqc_nn : 0 ≤ qc := (Set.projIcc 0 qMax hqMax (q τ)).2.1
      change 3 * (-m1 K sc + V * κ * qc ^ 2) + 2 * (L * (m1 K sc - V * dgLoss κ qc)) / L ≤ 0
      have heq : 3 * (-m1 K sc + V * κ * qc ^ 2) + 2 * (L * (m1 K sc - V * dgLoss κ qc)) / L =
          -(m1 K sc + V * (2 * m2 qc + κ * qc ^ 2)) := by
        simp only [dgLoss_def]; field_simp [hL.ne']; ring
      rw [heq]
      exact neg_nonpos.mpr (add_nonneg (m1_nonneg hK hsc_nn)
        (mul_nonneg hV.le (add_nonneg (mul_nonneg (by norm_num) (m2_nonneg hqc_nn))
          (by positivity))))
    have h1 := hcomb1 (le_refl 0) ht ht
    have h2 := hcomb2 (le_refl 0) ht ht
    dsimp only at h1 h2
    rw [hu0s, hu0q] at h1 h2
    obtain ⟨hs_nn, hq_nn⟩ := hsq_nn t ht
    have hq_div_le : q t / L ≤ 1 + q₀ / L := by linarith
    have hq_le : q t ≤ qMax := by
      have hm := mul_le_mul_of_nonneg_left hq_div_le hL.le
      rw [mul_div_cancel₀ _ hL.ne'] at hm
      linarith [show L * (1 + q₀ / L) = qMax by simp only [qMax]; field_simp [hL.ne']]
    have hs_le : s t ≤ sMax := by
      have h2q_nn : 0 ≤ 2 * q t / L := div_nonneg (by positivity) hL.le
      have h3s : 3 * s t ≤ 3 + 2 * q₀ / L := by linarith
      linarith [show sMax = (3 + 2 * q₀ / L) / 3 by simp only [sMax]; field_simp [hL.ne']]
    exact ⟨hs_le, hq_le⟩
  have hsq : IsSQSubsystemSolution K L V κ s q := by
    intro t ht
    obtain ⟨hs_nn, hq_nn⟩ := hsq_nn t ht
    obtain ⟨hs_le, hq_le⟩ := hbox t ht
    have hsc : (Set.projIcc 0 sMax hsMax (u t).1 : ℝ) = s t :=
      congrArg Subtype.val (Set.projIcc_of_mem hsMax ⟨hs_nn, hs_le⟩)
    have hqc : (Set.projIcc 0 qMax hqMax (u t).2 : ℝ) = q t :=
      congrArg Subtype.val (Set.projIcc_of_mem hqMax ⟨hq_nn, hq_le⟩)
    refine ⟨(hs_deriv t ht).congr_deriv ?_, (hq_deriv t ht).congr_deriv ?_⟩
    · dsimp only [f, clampedSQField]; rw [hsc, hqc]
    · dsimp only [f, clampedSQField]; rw [hsc, hqc]
  refine ⟨s, q, hsq, hu0s, hu0q, fun s' q' hsq' hs'0 hq'0 ↦ ?_⟩
  have hu' : ODE.IsGlobalODESolutionIci f (1, q₀) (fun t ↦ (s' t, q' t)) := by
    refine ⟨hsq'.continuousOn_s.prodMk hsq'.continuousOn_q, by simp [hs'0, hq'0], fun t ht ↦ ?_⟩
    obtain ⟨hs_nn, hq_nn⟩ := hsq'.sq_nonneg hK hL hV hκ (by linarith [hs'0]) (by linarith [hq'0]) ht
    obtain ⟨hs_le, hq_le⟩ := sq_box_bounds_of_sol hK hL hV hκ hsq' hs'0 (by linarith [hq'0]) ht
    have hsc : (Set.projIcc 0 sMax hsMax (s' t) : ℝ) = s' t :=
      congrArg Subtype.val (Set.projIcc_of_mem hsMax ⟨hs_nn, by simpa [hq'0] using hs_le⟩)
    have hqc : (Set.projIcc 0 qMax hqMax (q' t) : ℝ) = q' t :=
      congrArg Subtype.val (Set.projIcc_of_mem hqMax ⟨hq_nn, by simpa [hq'0] using hq_le⟩)
    have hd1 : HasDerivWithinAt s' (f t (s' t, q' t)).1 (Ici 0) t :=
      (hsq' t ht).1.congr_deriv (by dsimp only [f, clampedSQField]; rw [hsc, hqc])
    have hd2 : HasDerivWithinAt q' (f t (s' t, q' t)).2 (Ici 0) t :=
      (hsq' t ht).2.congr_deriv (by dsimp only [f, clampedSQField]; rw [hsc, hqc])
    exact hd1.prodMk hd2
  have heq := ODE.eqOn_of_isGlobalODESolutionIci (L := fun _ ↦ Lip) continuousOn_const
    (fun t _ ↦ hLip t) hu' hu
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-- Canonical global `s(t)` solution on `[0, ∞)` with `s(0) = 1, q(0) = q₀`. -/
noncomputable def lipolysisSolS (K L V κ q₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ then
    (existsUnique_sqSubsystemSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 0

/-- Canonical global `q(t)` solution on `[0, ∞)` with `s(0) = 1, q(0) = q₀`. -/
noncomputable def lipolysisSolQ (K L V κ q₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ then
    (existsUnique_sqSubsystemSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.choose
  else 0

/-- Canonical global `p(t)` solution on `[0, ∞)` with `p(0) = 0`. -/
noncomputable def lipolysisSolP (K L V κ q₀ : ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, V * (m2 (lipolysisSolQ K L V κ q₀ τ) + κ * lipolysisSolQ K L V κ q₀ τ ^ 2)

/-- Canonical global `f(t)` solution on `[0, ∞)` with `f(0) = 0`. -/
noncomputable def lipolysisSolF (K L V κ q₀ : ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (m1 K (lipolysisSolS K L V κ q₀ τ) + V * m2 (lipolysisSolQ K L V κ q₀ τ))

/-- Defining properties of the canonical four-species global nondimensional solution
`(lipolysisSolS, lipolysisSolQ, lipolysisSolP, lipolysisSolF)`. -/
theorem isLipolysisSolution_lipolysisSol {K L V κ q₀ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀) :
    IsLipolysisSolution K L V κ
      (lipolysisSolS K L V κ q₀) (lipolysisSolQ K L V κ q₀)
      (lipolysisSolP K L V κ q₀) (lipolysisSolF K L V κ q₀) ∧
    lipolysisSolS K L V κ q₀ 0 = 1 ∧ lipolysisSolQ K L V κ q₀ 0 = q₀ ∧
    lipolysisSolP K L V κ q₀ 0 = 0 ∧ lipolysisSolF K L V κ q₀ 0 = 0 := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ := ⟨hK, hL, hV, hκ, hq₀⟩
  have hspec := (existsUnique_sqSubsystemSolution hK hL hV hκ hq₀).choose_spec.choose_spec
  have hS : lipolysisSolS K L V κ q₀ =
      (existsUnique_sqSubsystemSolution hK hL hV hκ hq₀).choose :=
    dite_eq_left_of_eq_true (eq_true h)
  have hQ : lipolysisSolQ K L V κ q₀ =
      (existsUnique_sqSubsystemSolution hK hL hV hκ hq₀).choose_spec.choose :=
    dite_eq_left_of_eq_true (eq_true h)
  have hsq : IsSQSubsystemSolution K L V κ
      (lipolysisSolS K L V κ q₀) (lipolysisSolQ K L V κ q₀) := by
    rw [hS, hQ]; exact hspec.1
  have hs0 : lipolysisSolS K L V κ q₀ 0 = 1 := by rw [hS]; exact hspec.2.1
  have hq0 : lipolysisSolQ K L V κ q₀ 0 = q₀ := by rw [hQ]; exact hspec.2.2.1
  have hsol := hsq.toLipolysisSolution
    (fun t ht ↦ by linarith [(hsq.sq_nonneg hK hL hV hκ (by linarith) (by linarith) ht).1])
    (fun t ht ↦ by linarith [(hsq.sq_nonneg hK hL hV hκ (by linarith) (by linarith) ht).2])
  exact ⟨hsol, hs0, hq0, intervalIntegral.integral_same, intervalIntegral.integral_same⟩

/-- Uniqueness of any four-species `IsLipolysisSolution` on `[0, ∞)` against the canonical global
solution `(lipolysisSolS, lipolysisSolQ, lipolysisSolP, lipolysisSolF)`. -/
theorem eqOn_lipolysisSol {K L V κ q₀ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : q 0 = q₀) (hp0 : p 0 = 0) (hf0 : f 0 = 0) :
    EqOn s (lipolysisSolS K L V κ q₀) (Ici 0) ∧
    EqOn q (lipolysisSolQ K L V κ q₀) (Ici 0) ∧
    EqOn p (lipolysisSolP K L V κ q₀) (Ici 0) ∧
    EqOn f (lipolysisSolF K L V κ q₀) (Ici 0) := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ := ⟨hK, hL, hV, hκ, hq₀⟩
  have hspec := (existsUnique_sqSubsystemSolution hK hL hV hκ hq₀).choose_spec.choose_spec
  have hS : lipolysisSolS K L V κ q₀ =
      (existsUnique_sqSubsystemSolution hK hL hV hκ hq₀).choose :=
    dite_eq_left_of_eq_true (eq_true h)
  have hQ : lipolysisSolQ K L V κ q₀ =
      (existsUnique_sqSubsystemSolution hK hL hV hκ hq₀).choose_spec.choose :=
    dite_eq_left_of_eq_true (eq_true h)
  have heqSQ := hspec.2.2.2 s q hsol.toSQSubsystem hs0 hq0
  have heqS : EqOn s (lipolysisSolS K L V κ q₀) (Ici 0) := by rw [hS]; exact heqSQ.1
  have heqQ : EqOn q (lipolysisSolQ K L V κ q₀) (Ici 0) := by rw [hQ]; exact heqSQ.2
  have ⟨hcan, hsC0, hqC0, hpC0, hfC0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀
  have hp_eq : EqOn p (lipolysisSolP K L V κ q₀) (Ici 0) := fun t ht ↦ by
    have hp_const := eq_zero_on_Ici_of_hasDerivWithinAt_zero
      (g := fun τ ↦ p τ - lipolysisSolP K L V κ q₀ τ) (fun τ hτ ↦ by
        have hqτ : q τ = lipolysisSolQ K L V κ q₀ τ := heqQ hτ
        have hd := ((hsol τ hτ).2.2.1.sub (hcan τ hτ).2.2.1)
        refine hd.congr_deriv ?_; rw [hqτ, sub_self]) ht
    linarith [hp_const, hp0, hpC0]
  have hf_eq : EqOn f (lipolysisSolF K L V κ q₀) (Ici 0) := fun t ht ↦ by
    have hf_const := eq_zero_on_Ici_of_hasDerivWithinAt_zero
      (g := fun τ ↦ f τ - lipolysisSolF K L V κ q₀ τ) (fun τ hτ ↦ by
        have hsτ : s τ = lipolysisSolS K L V κ q₀ τ := heqS hτ
        have hqτ : q τ = lipolysisSolQ K L V κ q₀ τ := heqQ hτ
        have hd := ((hsol τ hτ).2.2.2.sub (hcan τ hτ).2.2.2)
        refine hd.congr_deriv ?_; rw [hsτ, hqτ, sub_self]) ht
    linarith [hf_const, hf0, hfC0]
  exact ⟨heqS, heqQ, hp_eq, hf_eq⟩

/-- Global existence and uniqueness for the nondimensional four-species lipolysis ODE system on
`[0, ∞)` for any `0 < K`, `0 < L`, `0 < V`, `0 ≤ κ`, and `0 ≤ q₀`. -/
theorem existsUnique_lipolysisSolution {K L V κ q₀ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀) :
    ∃ s q p f : ℝ → ℝ,
      IsLipolysisSolution K L V κ s q p f ∧ s 0 = 1 ∧ q 0 = q₀ ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∀ s' q' p' f' : ℝ → ℝ,
        IsLipolysisSolution K L V κ s' q' p' f' → s' 0 = 1 → q' 0 = q₀ → p' 0 = 0 → f' 0 = 0 →
        EqOn s' s (Ici 0) ∧ EqOn q' q (Ici 0) ∧ EqOn p' p (Ici 0) ∧ EqOn f' f (Ici 0) :=
  ⟨lipolysisSolS K L V κ q₀, lipolysisSolQ K L V κ q₀,
   lipolysisSolP K L V κ q₀, lipolysisSolF K L V κ q₀,
   (isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀).1,
   (isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀).2.1,
   (isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀).2.2.1,
   (isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀).2.2.2.1,
   (isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀).2.2.2.2,
   fun _ _ _ _ hsol hs0 hq0 hp0 hf0 ↦ eqOn_lipolysisSol hK hL hV hκ hq₀ hsol hs0 hq0 hp0 hf0⟩

/-- Global existence and uniqueness for the dimensional four-species lipolysis ODE system on
`[0, ∞)` for `0 < V₁`, `0 < K₁`, `0 < V₂`, `0 < K₂`, `0 ≤ σ`, `0 < s₀`, and `0 ≤ q₀`. -/
theorem existsUnique_dimLipolysisSolution {V₁ K₁ V₂ K₂ σ s₀ q₀ : ℝ}
    (hV₁ : 0 < V₁) (hK₁ : 0 < K₁) (hV₂ : 0 < V₂) (hK₂ : 0 < K₂) (hσ : 0 ≤ σ)
    (hs₀ : 0 < s₀) (hq₀ : 0 ≤ q₀) :
    ∃ s q p f : ℝ → ℝ,
      IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f ∧
      s 0 = s₀ ∧ q 0 = q₀ ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∀ s' q' p' f' : ℝ → ℝ,
        IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s' q' p' f' →
        s' 0 = s₀ → q' 0 = q₀ → p' 0 = 0 → f' 0 = 0 →
        EqOn s' s (Ici 0) ∧ EqOn q' q (Ici 0) ∧ EqOn p' p (Ici 0) ∧ EqOn f' f (Ici 0) := by
  let K := K₁ / s₀
  let L := s₀ / K₂
  let V := V₂ / V₁
  let κ := σ * K₂ ^ 2 / V₂
  have hK : 0 < K := div_pos hK₁ hs₀
  have hL : 0 < L := div_pos hs₀ hK₂
  have hV : 0 < V := div_pos hV₂ hV₁
  have hκ : 0 ≤ κ := div_nonneg (mul_nonneg hσ (_root_.sq_nonneg _)) hV₂.le
  have hq0_nd : 0 ≤ q₀ / K₂ := div_nonneg hq₀ hK₂.le
  obtain ⟨S, Q, P, F, hsol, hS0, hQ0, hP0, hF0, huniq⟩ :=
    existsUnique_lipolysisSolution hK hL hV hκ hq0_nd
  let T_ref := s₀ / V₁
  have hT_pos : 0 < T_ref := div_pos hs₀ hV₁
  let s : ℝ → ℝ := fun t ↦ s₀ * S (t / T_ref)
  let q : ℝ → ℝ := fun t ↦ K₂ * Q (t / T_ref)
  let p : ℝ → ℝ := fun t ↦ s₀ * P (t / T_ref)
  let f : ℝ → ℝ := fun t ↦ s₀ * F (t / T_ref)
  have hiff := (isDimLipolysisSolution_iff_nondim (K₁ := K₁) (σ := σ) hV₁ hV₂ hK₂ hs₀
    (s := s) (q := q) (p := p) (f := f)).mpr
  have hS_eq : (fun τ ↦ s (T_ref * τ) / s₀) = S := by
    ext τ; simp only [s, T_ref]; field_simp [hs₀.ne', hV₁.ne']
  have hQ_eq : (fun τ ↦ q (T_ref * τ) / K₂) = Q := by
    ext τ; simp only [q, T_ref]; field_simp [hs₀.ne', hV₁.ne', hK₂.ne']
  have hP_eq : (fun τ ↦ p (T_ref * τ) / s₀) = P := by
    ext τ; simp only [p, T_ref]; field_simp [hs₀.ne', hV₁.ne']
  have hF_eq : (fun τ ↦ f (T_ref * τ) / s₀) = F := by
    ext τ; simp only [f, T_ref]; field_simp [hs₀.ne', hV₁.ne']
  have hdim : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f := by
    apply hiff; rw [hS_eq, hQ_eq, hP_eq, hF_eq]; exact hsol
  refine ⟨s, q, p, f, hdim, ?_, ?_, ?_, ?_, fun s' q' p' f' hdim' hs'0 hq'0 hp'0 hf'0 ↦ ?_⟩
  · simp [s, hS0]
  · simp [q, hQ0, mul_div_cancel₀ _ hK₂.ne']
  · simp [p, hP0]
  · simp [f, hF0]
  · have hnd' := (isDimLipolysisSolution_iff_nondim hV₁ hV₂ hK₂ hs₀ (s := s') (q := q')
      (p := p') (f := f')).mp hdim'
    obtain ⟨eS, eQ, eP, eF⟩ := huniq _ _ _ _ hnd'
      (by simp [hs'0, div_self hs₀.ne']) (by simp [hq'0]) (by simp [hp'0]) (by simp [hf'0])
    have heq_fn : ∀ (g G : ℝ → ℝ) (c : ℝ), (∀ t, g t = c * G (t / T_ref)) →
        ∀ (g' : ℝ → ℝ), EqOn (fun τ ↦ g' (T_ref * τ) / c) G (Ici 0) → c ≠ 0 →
        EqOn g' g (Ici 0) := fun g G c hc g' he hcn t ht ↦ by
      have hdiv_mem : t / T_ref ∈ Ici 0 := div_nonneg ht hT_pos.le
      have h1 := he hdiv_mem
      dsimp only at h1
      rw [mul_div_cancel₀ t hT_pos.ne'] at h1
      rw [hc t, ← h1, mul_div_cancel₀ _ hcn]
    exact ⟨heq_fn s S s₀ (fun _ ↦ rfl) s' eS hs₀.ne',
           heq_fn q Q K₂ (fun _ ↦ rfl) q' eQ hK₂.ne',
           heq_fn p P s₀ (fun _ ↦ rfl) p' eP hs₀.ne',
           heq_fn f F s₀ (fun _ ↦ rfl) f' eF hs₀.ne'⟩

/-- Explicit global bounds `s t ≤ 1 + 2 * q 0 / (3 * L)` and `q t ≤ L + q 0` for any
nondimensional lipolysis solution with `s 0 = 1` and `0 ≤ q 0`. -/
theorem IsLipolysisSolution.explicit_bounds {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 ≤ t) :
    (0 ≤ s t ∧ s t ≤ 1 + 2 * q 0 / (3 * L)) ∧ (0 ≤ q t ∧ q t ≤ L + q 0) := by
  have ⟨hs_nn, hq_nn⟩ := hsol.toSQSubsystem.sq_nonneg hK hL hV hκ (by linarith) hq0 ht
  have ⟨hs_le, hq_le⟩ := sq_box_bounds_of_sol hK hL hV hκ hsol.toSQSubsystem hs0 hq0 ht
  exact ⟨⟨hs_nn, hs_le⟩, ⟨hq_nn, hq_le⟩⟩

/-- Explicit Lyapunov exponential decay of `(α * L * s t + β * q t)` for any `0 < β < α ≤ 2 * β`
whenever `0 ≤ s t ≤ sMax` and `0 ≤ q t ≤ qMax` on `[0, ∞)`. -/
theorem lyapunov_exp_decay {K L V κ sMax qMax α β : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (hβα : β < α) (hαβ : α ≤ 2 * β)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs_bd : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ sMax)
    (hq_bd : ∀ t ≥ 0, 0 ≤ q t ∧ q t ≤ qMax) {t : ℝ} (ht : 0 ≤ t) :
    let C₂ := min ((α - β) / (α * (K + sMax))) (L * V / (1 + qMax))
    α * L * s t + β * q t ≤ (α * L * s 0 + β * q 0) * Real.exp (-C₂ * t) := by
  intro C₂
  let W : ℝ → ℝ := fun τ ↦ α * L * s τ + β * q τ
  have hW_cont : ContinuousOn W (Ici 0) :=
    (continuousOn_const.mul hsq.continuousOn_s).add (continuousOn_const.mul hsq.continuousOn_q)
  have hW_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt W
      (-((α - β) * L * m1 K (s τ)) - β * L * V * m2 (q τ) -
        (2 * β - α) * L * V * κ * q τ ^ 2) (Ici 0) τ := fun τ hτ ↦ by
    obtain ⟨hs, hq⟩ := hsq τ hτ
    refine ((hs.const_mul (α * L)).add (hq.const_mul β)).congr_deriv ?_
    simp only [dgLoss_def]; ring
  have hW_le : ∀ τ ∈ Ici (0 : ℝ),
      -((α - β) * L * m1 K (s τ)) - β * L * V * m2 (q τ) -
        (2 * β - α) * L * V * κ * q τ ^ 2 ≤ -C₂ * W τ := fun τ hτ ↦ by
    obtain ⟨hs_nn, hs_le⟩ := hs_bd τ hτ
    obtain ⟨hq_nn, hq_le⟩ := hq_bd τ hτ
    have hm1_lb : s τ / (K + sMax) ≤ m1 K (s τ) := by
      simp only [m1_def]
      exact div_le_div_of_nonneg_left hs_nn (add_pos_of_pos_of_nonneg hK hs_nn) (by linarith)
    have hm2_lb : q τ / (1 + qMax) ≤ m2 (q τ) := by
      simp only [m2_def]
      exact div_le_div_of_nonneg_left hq_nn (add_pos_of_pos_of_nonneg zero_lt_one hq_nn)
        (by linarith)
    have hq2_nn : 0 ≤ (2 * β - α) * L * V * κ * q τ ^ 2 := by
      have : 0 ≤ 2 * β - α := by linarith
      positivity
    have hα_pos : 0 < α := hβ.trans hβα
    have hα_sub : 0 < α - β := sub_pos.mpr hβα
    have hc1 : C₂ * (α * L * s τ) ≤ (α - β) * L * m1 K (s τ) := by
      have hC1 : C₂ ≤ (α - β) / (α * (K + sMax)) := min_le_left _ _
      calc C₂ * (α * L * s τ)
        _ ≤ ((α - β) / (α * (K + sMax))) * (α * L * s τ) :=
            mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = (α - β) * L * (s τ / (K + sMax)) := by
            field_simp [hα_pos.ne', (by linarith : K + sMax ≠ 0)]
        _ ≤ (α - β) * L * m1 K (s τ) :=
            mul_le_mul_of_nonneg_left hm1_lb (by positivity)
    have hc2 : C₂ * (β * q τ) ≤ β * L * V * m2 (q τ) := by
      have hC2 : C₂ ≤ L * V / (1 + qMax) := min_le_right _ _
      calc C₂ * (β * q τ)
        _ ≤ (L * V / (1 + qMax)) * (β * q τ) :=
            mul_le_mul_of_nonneg_right hC2 (by positivity)
        _ = β * L * V * (q τ / (1 + qMax)) := by ring
        _ ≤ β * L * V * m2 (q τ) := mul_le_mul_of_nonneg_left hm2_lb (by positivity)
    change _ ≤ -C₂ * (α * L * s τ + β * q τ)
    linarith
  have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont
    (fun τ hτ ↦ (hW_deriv τ hτ).mono (Ici_subset_Ici.mpr hτ)) hW_le ht
  simpa [W] using hdec

/-- Global a priori bounds and exponential decay: for any nondimensional lipolysis solution
subject to `s 0 = 1`, `0 ≤ q 0`, `p 0 = 0`, `f 0 = 0`, there exist positive constants
`sMax, qMax, C₁, C₂` such that for all `t ≥ 0`, `0 ≤ s t ≤ sMax`, `0 ≤ q t ≤ qMax`,
`s t ≤ C₁ * exp (-C₂ * t)`, and `q t ≤ C₁ * exp (-C₂ * t)`. -/
theorem global_bounds_and_exp_decay {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) (hf0 : f 0 = 0) :
    ∃ sMax > 0, ∃ qMax > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
      (0 ≤ s t ∧ s t ≤ sMax) ∧ (0 ≤ q t ∧ q t ≤ qMax) ∧
      s t ≤ C₁ * Real.exp (-C₂ * t) ∧ q t ≤ C₁ * Real.exp (-C₂ * t) := by
  let sMax := 1 + 2 * q 0 / (3 * L)
  let qMax := L + q 0
  have hsMax : 0 < sMax := by positivity
  have hqMax : 0 < qMax := by linarith
  let C₂ := min ((1 - (1 / 2 : ℝ)) / (1 * (K + sMax))) (L * V / (1 + qMax))
  let C₁ := max (1 + q 0 / (2 * L)) (2 * L + q 0)
  have hC₂_pos : 0 < C₂ :=
    lt_min (div_pos (by norm_num) (by linarith)) (div_pos (mul_pos hL hV) (by linarith))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨sMax, hsMax, qMax, hqMax, C₁, hC₁_pos, C₂, hC₂_pos, fun t ht ↦ ?_⟩
  have hbd : ∀ τ ≥ 0, (0 ≤ s τ ∧ s τ ≤ sMax) ∧ (0 ≤ q τ ∧ q τ ≤ qMax) := fun τ hτ ↦ by
    obtain ⟨hs_nn, hq_nn⟩ := hsol.toSQSubsystem.sq_nonneg hK hL hV hκ (by linarith) hq0 hτ
    obtain ⟨hp_nn, hf_nn⟩ := hsol.p_nonneg_f_nonneg hK hL hV hκ hs0 hq0 hp0 hf0 hτ
    have hgl := nondim_glycerol_conservation hL hsol hs0 hp0 hτ
    have hfa := nondim_fattyAcid_conservation hL hsol hs0 hp0 hf0 hτ
    have h2q_nn : 0 ≤ 2 * q τ / L := div_nonneg (by positivity) hL.le
    have h3s : 3 * s τ ≤ 3 + 2 * q 0 / L := by linarith
    have hs_le : s τ ≤ sMax := by
      linarith [show sMax = (3 + 2 * q 0 / L) / 3 by simp only [sMax]; field_simp [hL.ne']]
    have hq_div : q τ / L ≤ 1 + q 0 / L := by linarith
    have hq_le : q τ ≤ qMax := by
      have hm := mul_le_mul_of_nonneg_left hq_div hL.le
      rw [mul_div_cancel₀ _ hL.ne'] at hm
      linarith [show L * (1 + q 0 / L) = qMax by simp only [qMax]; field_simp [hL.ne']]
    exact ⟨⟨hs_nn, hs_le⟩, ⟨hq_nn, hq_le⟩⟩
  have hlyap := lyapunov_exp_decay hK hL hV hκ
    (α := 1) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    hsol.toSQSubsystem (fun τ hτ ↦ (hbd τ hτ).1) (fun τ hτ ↦ (hbd τ hτ).2) ht
  have hW0 : 1 * L * s 0 + (1 / 2 : ℝ) * q 0 = L + q 0 / 2 := by rw [hs0]; ring
  have hC1_1 : (L + q 0 / 2) / L ≤ C₁ := by
    calc (L + q 0 / 2) / L = 1 + q 0 / (2 * L) := by field_simp [hL.ne']
      _ ≤ C₁ := le_max_left _ _
  have hC1_2 : (L + q 0 / 2) / (1 / 2) ≤ C₁ := by
    calc (L + q 0 / 2) / (1 / 2) = 2 * L + q 0 := by ring
      _ ≤ C₁ := le_max_right _ _
  have hW_le : L * s t + (1 / 2 : ℝ) * q t ≤ (L + q 0 / 2) * Real.exp (-C₂ * t) := by
    dsimp only at hlyap
    calc L * s t + (1 / 2 : ℝ) * q t
      _ = 1 * L * s t + (1 / 2 : ℝ) * q t := by ring
      _ ≤ (1 * L * s 0 + (1 / 2 : ℝ) * q 0) * Real.exp (-C₂ * t) := hlyap
      _ = (L + q 0 / 2) * Real.exp (-C₂ * t) := by rw [hW0]
  have hs_exp : s t ≤ C₁ * Real.exp (-C₂ * t) := by
    have hs1 : L * s t ≤ (L + q 0 / 2) * Real.exp (-C₂ * t) := by
      linarith [(hbd t ht).2.1]
    have hs2 : s t ≤ (L + q 0 / 2) * Real.exp (-C₂ * t) / L := by
      have := div_le_div_of_nonneg_right hs1 hL.le
      rwa [mul_div_cancel_left₀ _ hL.ne'] at this
    calc s t ≤ ((L + q 0 / 2) / L) * Real.exp (-C₂ * t) := by
          linarith [show (L + q 0 / 2) * Real.exp (-C₂ * t) / L =
            ((L + q 0 / 2) / L) * Real.exp (-C₂ * t) by ring]
      _ ≤ C₁ * Real.exp (-C₂ * t) := mul_le_mul_of_nonneg_right hC1_1 (Real.exp_pos _).le
  have hq_exp : q t ≤ C₁ * Real.exp (-C₂ * t) := by
    have hq1 : (1 / 2 : ℝ) * q t ≤ (L + q 0 / 2) * Real.exp (-C₂ * t) := by
      have hs_nn := (hbd t ht).1.1
      linarith [mul_nonneg hL.le hs_nn]
    have hq3 : q t ≤ (2 * L + q 0) * Real.exp (-C₂ * t) := by linarith
    exact hq3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  exact ⟨(hbd t ht).1, (hbd t ht).2, hs_exp, hq_exp⟩

private theorem q_le_qssaRoot_on_Icc {K L V κ sMax T : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hsMax : 0 ≤ sMax)
    (hcond : 0 < κ ∨ m1 K sMax < V)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hT : 0 ≤ T) (hs_bd : ∀ τ ∈ Icc 0 T, 0 ≤ s τ ∧ s τ ≤ sMax)
    (hq0_nn : 0 ≤ q 0) (hq0_le : q 0 ≤ qssaRoot K V κ sMax) :
    ∀ τ ∈ Icc 0 T, q τ ≤ qssaRoot K V κ sMax := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; exact hq0_le
  let qstar := qssaRoot K V κ sMax
  obtain ⟨qMax, hqMax⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsq.continuousOn_q.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
  let M : ℝ := max qMax qstar
  let Lip : ℝ := L * V * (1 + 4 * κ * max M 0)
  let F : ℝ → ℝ → ℝ := fun τ y ↦ L * (m1 K (s τ) - V * dgLoss κ (max (min y M) 0))
  have hF_lip : ∀ τ ∈ Ioo 0 t, ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ →
      F τ y₁ - F τ y₂ ≤ Lip * (y₁ - y₂) := fun τ _ y₁ y₂ hy ↦ by
    let z₁ := max (min y₁ M) 0
    let z₂ := max (min y₂ M) 0
    have hz_le : z₂ ≤ z₁ := max_le_max (min_le_min hy le_rfl) le_rfl
    have hdg_nn : 0 ≤ dgLoss κ z₁ - dgLoss κ z₂ :=
      sub_nonneg.mpr ((strictMonoOn_dgLoss hκ).monotoneOn (le_max_right _ _)
        (le_max_right _ _) hz_le)
    have hdiff_eq : F τ y₁ - F τ y₂ = -(L * V * (dgLoss κ z₁ - dgLoss κ z₂)) := by
      simp only [F]; ring
    rw [hdiff_eq]
    have : 0 ≤ L * V * (dgLoss κ z₁ - dgLoss κ z₂) := mul_nonneg (by positivity) hdg_nn
    have : 0 ≤ Lip * (y₁ - y₂) := mul_nonneg (by positivity) (sub_nonneg.mpr hy)
    linarith
  have h1_le : ∀ τ ∈ Ioo 0 t, L * (m1 K (s τ) - V * dgLoss κ (q τ)) ≤ F τ (q τ) := fun τ hτ ↦ by
    have hq_nn : 0 ≤ q τ := hsq.q_nonneg hK hL hV hκ (hs_bd 0 ⟨le_rfl, hT⟩).1 hq0_nn hτ.1.le
    have hq_le_M : q τ ≤ M := by
      have habs : |q τ| ≤ qMax := by
        simpa [Real.norm_eq_abs] using hqMax τ (Ioo_subset_Icc_self hτ)
      exact ((le_abs_self _).trans habs).trans (le_max_left _ _)
    simp only [F, min_eq_left hq_le_M, max_eq_left hq_nn, le_rfl]
  have h2_ge : ∀ τ ∈ Ioo 0 t, F τ qstar ≤ 0 := fun τ hτ ↦ by
    have hqstar_nn : 0 ≤ qstar := qssaRoot_nonneg K V κ sMax
    have hclamp : max (min qstar M) 0 = qstar := by
      rw [min_eq_left (le_max_right qMax qstar), max_eq_left hqstar_nn]
    simp only [F, hclamp]
    have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    have hm1_le : m1 K (s τ) ≤ m1 K sMax :=
      (strictMonoOn_m1_Ici hK).monotoneOn (hs_bd τ hτ_mem).1 hsMax (hs_bd τ hτ_mem).2
    have hspec := qssaRoot_spec hK hV hκ hsMax hcond
    exact mul_nonpos_of_nonneg_of_nonpos hL.le (by linarith)
  exact ODE.ode_comparison_le_of_le (by positivity) (hsq.continuousOn_q.mono Icc_subset_Ici_self)
    continuousOn_const (fun τ hτ ↦ hsq.hasDerivAt_q hτ.1)
    (fun τ _ ↦ hasDerivAt_const τ qstar) hF_lip h1_le h2_ge hq0_le t ⟨ht.1, le_rfl⟩

/-- Upper-solution comparison for `q`: whenever `q 0 ≤ qssaRoot K V κ sMax` (with
`0 < κ ∨ m1 K sMax < V`) and `0 ≤ s t ≤ sMax` for all `t ≥ 0`, then `q t ≤ qssaRoot K V κ sMax`
for all `t ≥ 0`. -/
theorem q_le_qssaRoot_sMax {K L V κ sMax : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hsMax : 0 ≤ sMax)
    (hcond : 0 < κ ∨ m1 K sMax < V)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs_bd : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ sMax)
    (hq0_nn : 0 ≤ q 0) (hq0_le : q 0 ≤ qssaRoot K V κ sMax) :
    ∀ t ≥ 0, q t ≤ qssaRoot K V κ sMax := fun t ht ↦
  q_le_qssaRoot_on_Icc hK hL hV hκ hsMax hcond hsq ht (fun τ hτ ↦ hs_bd τ hτ.1)
    hq0_nn hq0_le t ⟨ht, le_rfl⟩

/-- Forward invariance of `[0, 1] × [0, qssaRoot K V κ 1]` completely independent of `L > 0`
(including when `q 0 = 0`!): if `0 < κ ∨ m1 K 1 < V` and `q 0 ≤ qssaRoot K V κ 1`, then
`s t ≤ 1` and `q t ≤ qssaRoot K V κ 1` for all `L > 0` and `t ≥ 0`. -/
theorem s_le_one_and_q_le_qssaRoot_one {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hcond : 0 < κ ∨ m1 K 1 < V)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0_nn : 0 ≤ q 0) (hq0_le : q 0 ≤ qssaRoot K V κ 1) :
    ∀ t ≥ 0, s t ≤ 1 ∧ q t ≤ qssaRoot K V κ 1 := by
  let qstar := qssaRoot K V κ 1
  have hq_lt_of_s_lt : ∀ {t : ℝ}, 0 ≤ t → (∀ τ ∈ Icc 0 t, s τ ≤ 1) →
      q t ≤ qstar := fun {t} ht hs_le ↦
    q_le_qssaRoot_on_Icc hK hL hV hκ zero_le_one hcond hsq ht
      (fun τ hτ ↦ ⟨(hsq.sq_nonneg hK hL hV hκ (by linarith) hq0_nn hτ.1).1, hs_le τ hτ⟩)
      hq0_nn hq0_le t ⟨ht, le_rfl⟩
  have hs_le_one : ∀ t ≥ 0, s t ≤ 1 := by
    intro t ht
    by_contra hnot
    push Not at hnot
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ 1 + ε ≤ s t ∧
        (0 < κ ∨ m1 K (1 + ε) < V) ∧ m1 K (1 + ε) < 2 * m1 K 1 := by
      have hm1_cont : ContinuousAt (m1 K) 1 := (hasDerivAt_m1 (by linarith)).continuousAt
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
        Metric.continuousAt_iff.mp hm1_cont (m1 K 1) (m1_pos hK zero_lt_one)
      rcases hcond with hκ_pos | hm1_lt
      · let ε := min ((s t - 1) / 2) (δ₁ / 2)
        have hε_pos : 0 < ε := lt_min (by linarith) (half_pos hδ₁)
        refine ⟨ε, hε_pos, by have := min_le_left ((s t - 1) / 2) (δ₁ / 2); linarith,
          Or.inl hκ_pos, ?_⟩
        have hd : dist (1 + ε) 1 < δ₁ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
          exact (min_le_right _ _).trans_lt (by linarith)
        have h1 := hδ₁_spec hd; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
      · obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
          Metric.continuousAt_iff.mp hm1_cont (V - m1 K 1) (by linarith)
        let ε := min ((s t - 1) / 2) (min (δ₁ / 2) (δ₂ / 2))
        have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (half_pos hδ₁) (half_pos hδ₂))
        refine ⟨ε, hε_pos, by have := min_le_left ((s t - 1) / 2) (min (δ₁ / 2) (δ₂ / 2)); linarith,
          Or.inr ?_, ?_⟩
        · have hd : dist (1 + ε) 1 < δ₂ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
            exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
          have h1 := hδ₂_spec hd; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
        · have hd : dist (1 + ε) 1 < δ₁ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
          have h1 := hδ₁_spec hd; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
    obtain ⟨ε, hε_pos, hε_st, hcond_ε, hm1_ε⟩ := hε_ex
    have h1ε_nn : (0 : ℝ) ≤ 1 + ε := by positivity
    let S : Set ℝ := {τ ∈ Icc 0 t | 1 + ε ≤ s τ}
    have hS_closed : IsClosed S :=
      (hsq.continuousOn_s.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hT_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hε_st⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
    let T := sInf S
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 (by
      rintro heq; have h1 : 1 + ε ≤ s 0 := heq ▸ hT_mem.2; linarith [hs0])
    have hs_on_T : ∀ τ ∈ Icc 0 T, s τ ≤ 1 + ε := fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · by_contra hgt; push Not at hgt
        have hcont_s : ContinuousWithinAt s (Ico 0 T) T :=
          (hsq.continuousOn_s T hT_mem.1.1).mono fun _ hx ↦ hx.1
        have hne : (𝓝[Ico 0 T] T).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT_pos]; infer_instance
        have hle_T : s T ≤ 1 + ε :=
          le_of_tendsto hcont_s (eventually_nhdsWithin_of_forall fun u hu ↦ by
            by_contra hge
            push Not at hge
            exact (not_le_of_gt hu.2) (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩
              ⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, hge.le⟩))
        linarith
      · by_contra hgt
        push Not at hgt
        exact (not_le_of_gt hlt) (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩
          ⟨⟨hτ.1, hlt.le.trans hT_mem.1.2⟩, hgt.le⟩)
    let qstar_ε := qssaRoot K V κ (1 + ε)
    have hqstar_ε_ge : qstar ≤ qstar_ε :=
      (strictMonoOn_qssaRoot hK hV hκ).monotoneOn ⟨zero_le_one, hcond⟩
        ⟨h1ε_nn, hcond_ε⟩ (by linarith)
    have hq_on_T : ∀ τ ∈ Icc 0 T, q τ ≤ qstar_ε :=
      q_le_qssaRoot_on_Icc hK hL hV hκ h1ε_nn hcond_ε hsq hT_pos.le
        (fun τ hτ ↦ ⟨(hsq.sq_nonneg hK hL hV hκ (by linarith) hq0_nn hτ.1).1, hs_on_T τ hτ⟩)
        hq0_nn (hq0_le.trans hqstar_ε_ge)
    have hcont_sT : ContinuousWithinAt s (Ico 0 T) T :=
      (hsq.continuousOn_s T hT_mem.1.1).mono fun _ hx ↦ hx.1
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp hcont_sT (ε / 2) (half_pos hε_pos)
    let τ₀ := max 0 (T - δ / 2)
    have hτ₀_lt : τ₀ < T := max_lt hT_pos (by linarith)
    have hτ₀_nn : 0 ≤ τ₀ := le_max_left _ _
    have hs_on_sub : ∀ u ∈ Icc τ₀ T, 1 ≤ s u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · linarith [hT_mem.2]
      · have hd : dist u T < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
          linarith [hu.1, le_max_right 0 (T - δ / 2)]
        have hsu := hδ_spec ⟨hτ₀_nn.trans hu.1, hu_lt⟩ hd
        rw [Real.dist_eq] at hsu
        linarith [(abs_lt.mp hsu).1, hT_mem.2]
    have hs_anti : AntitoneOn s (Icc τ₀ T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u ↦ -m1 K (s u) + V * κ * q u ^ 2)
        (convex_Icc τ₀ T) (hsq.continuousOn_s.mono (fun _ hu ↦ hτ₀_nn.trans hu.1)) ?_ fun u hu ↦ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hsq.hasDerivAt_s (hτ₀_nn.trans_lt hu.1)).hasDerivWithinAt
      · rw [interior_Icc] at hu
        have hu_mem : u ∈ Icc 0 T := ⟨hτ₀_nn.trans hu.1.le, hu.2.le⟩
        have hsu_ge : 1 ≤ s u := hs_on_sub u ⟨hu.1.le, hu.2.le⟩
        have hm1_ge : m1 K 1 ≤ m1 K (s u) :=
          (strictMonoOn_m1_Ici hK).monotoneOn zero_le_one (zero_le_one.trans hsu_ge) hsu_ge
        have hqu_nn : 0 ≤ q u := hsq.q_nonneg hK hL hV hκ (by linarith) hq0_nn hu_mem.1
        have hqu_le : q u ≤ qstar_ε := hq_on_T u hu_mem
        have hVκ_le : V * κ * q u ^ 2 ≤ m1 K (1 + ε) / 2 := by
          have hsq_le : q u ^ 2 ≤ qstar_ε ^ 2 := by nlinarith [hqu_nn, hqu_le]
          have hspec_ε := qssaRoot_spec hK hV hκ h1ε_nn hcond_ε
          have hm2_nn : 0 ≤ m2 qstar_ε := m2_nonneg (qssaRoot_nonneg _ _ _ _)
          have hdg_ge : 2 * κ * qstar_ε ^ 2 ≤ dgLoss κ qstar_ε := by
            simp only [dgLoss_def]; linarith
          have hVκ_star : V * κ * qstar_ε ^ 2 ≤ m1 K (1 + ε) / 2 := by nlinarith [hV]
          calc V * κ * q u ^ 2 ≤ V * κ * qstar_ε ^ 2 := by gcongr
            _ ≤ m1 K (1 + ε) / 2 := hVκ_star
        linarith
    have hsT_le_s0 : s T ≤ s τ₀ := hs_anti ⟨le_rfl, hτ₀_lt.le⟩ ⟨hτ₀_lt.le, le_rfl⟩ hτ₀_lt.le
    have hsτ₀_lt : s τ₀ < 1 + ε := by
      by_contra hge
      push Not at hge
      exact (not_le_of_gt hτ₀_lt) (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩
        ⟨⟨hτ₀_nn, hτ₀_lt.le.trans hT_mem.1.2⟩, hge⟩)
    linarith [hT_mem.2]
  exact fun t ht ↦ ⟨hs_le_one t ht, hq_lt_of_s_lt ht fun τ hτ ↦ hs_le_one τ hτ.1⟩

/-- Uniform-in-`L` global upper bound on `q`: if `0 < κ ∨ m1 K 1 < V` and `q 0 ≤ qssaRoot K V κ 1`,
then `q t ≤ qssaRoot K V κ 1` for all `L > 0` and `t ≥ 0`. -/
theorem q_le_qssaRoot_indep_of_L {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hcond : 0 < κ ∨ m1 K 1 < V)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0_nn : 0 ≤ q 0) (hq0_le : q 0 ≤ qssaRoot K V κ 1) :
    ∀ t ≥ 0, q t ≤ qssaRoot K V κ 1 := fun t ht ↦
  (s_le_one_and_q_le_qssaRoot_one hK hL hV hκ hcond hsq hs0 hq0_nn hq0_le t ht).2

/-- Uniform-in-`L ≥ 1` global upper bound on `q` for arbitrary `q 0 ≥ 0`: since
`sMax = 1 + 2 * q 0 / (3 * L) ≤ 1 + 2 * q 0 / 3` when `1 ≤ L`, whenever
`0 < κ ∨ m1 K (1 + 2 * q 0 / 3) < V` and `q 0 ≤ qssaRoot K V κ (1 + 2 * q 0 / 3)`, we have
`q t ≤ qssaRoot K V κ (1 + 2 * q 0 / 3)` uniformly for all `L ≥ 1` and `t ≥ 0`. -/
theorem q_le_qssaRoot_indep_of_L_ge_one {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 1 ≤ L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hcond : 0 < κ ∨ m1 K (1 + 2 * q 0 / 3) < V)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0_nn : 0 ≤ q 0)
    (hq0_le : q 0 ≤ qssaRoot K V κ (1 + 2 * q 0 / 3)) :
    ∀ t ≥ 0, q t ≤ qssaRoot K V κ (1 + 2 * q 0 / 3) := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  refine q_le_qssaRoot_sMax hK hL_pos hV hκ (by positivity) hcond hsq (fun t ht ↦ ?_)
    hq0_nn hq0_le
  have hs_nn := (hsq.sq_nonneg hK hL_pos hV hκ (by linarith) hq0_nn ht).1
  have hs_le := (sq_box_bounds_of_sol hK hL_pos hV hκ hsq hs0 hq0_nn ht).1
  have hdiv : 2 * q 0 / (3 * L) ≤ 2 * q 0 / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  exact ⟨hs_nn, by linarith⟩

/-- Asymptotic convergence to equilibrium as `t → ∞`:
`s(t) → 0`, `q(t) → 0`, `p(t) → 1 + q(0) / L`, and `f(t) → 2 + q(0) / L`. -/
theorem IsLipolysisSolution.tendsto_equilibrium {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) (hf0 : f 0 = 0) :
    Tendsto s atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      Tendsto p atTop (𝓝 (1 + q 0 / L)) ∧ Tendsto f atTop (𝓝 (2 + q 0 / L)) := by
  obtain ⟨_, _, _, _, C₁, _, C₂, hC₂, hbd⟩ :=
    global_bounds_and_exp_decay hK hL hV hκ hsol hs0 hq0 hp0 hf0
  have hexp0 : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-C₂ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -C₂ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hC₂) tendsto_id
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul C₁
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht).1.1⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht).2.2.1⟩)
  have hq_tendsto : Tendsto q atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht).2.1.1⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht).2.2.2⟩)
  have hp_tendsto : Tendsto p atTop (𝓝 (1 + q 0 / L)) := by
    have hev : (fun t ↦ (1 + q 0 / L) - s t - q t / L) =ᶠ[atTop] p := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      linarith [nondim_glycerol_conservation hL hsol hs0 hp0 ht]
    have hlim : Tendsto (fun t ↦ (1 + q 0 / L) - s t - q t / L) atTop (𝓝 (1 + q 0 / L)) := by
      simpa using ((tendsto_const_nhds.sub hs_tendsto).sub (hq_tendsto.div_const L))
    exact hlim.congr' hev
  have hf_tendsto : Tendsto f atTop (𝓝 (2 + q 0 / L)) := by
    have hev : (fun t ↦ (2 + q 0 / L) - 2 * s t - q t / L) =ᶠ[atTop] f := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      linarith [nondim_reduced_fattyAcid_conservation hL hsol hs0 hp0 hf0 ht]
    have hlim : Tendsto (fun t ↦ (2 + q 0 / L) - 2 * s t - q t / L) atTop (𝓝 (2 + q 0 / L)) := by
      simpa using ((tendsto_const_nhds.sub (hs_tendsto.const_mul 2)).sub
        (hq_tendsto.div_const L))
    exact hlim.congr' hev
  exact ⟨hs_tendsto, hq_tendsto, hp_tendsto, hf_tendsto⟩

/-- Asymptotic convergence of the dimensional lipolysis system to equilibrium `(0, 0, s₀ + q₀, 2 *
s₀ + q₀)` as `t → ∞`. -/
theorem IsDimLipolysisSolution.tendsto_equilibrium {V₁ K₁ V₂ K₂ σ s₀ q₀ : ℝ}
    {s q p f : ℝ → ℝ}
    (hV₁ : 0 < V₁) (hK₁ : 0 < K₁) (hV₂ : 0 < V₂) (hK₂ : 0 < K₂) (hσ : 0 ≤ σ)
    (hs₀ : 0 < s₀) (hq₀ : 0 ≤ q₀)
    (hdim : IsDimLipolysisSolution V₁ K₁ V₂ K₂ σ s q p f)
    (hs0 : s 0 = s₀) (hq0 : q 0 = q₀) (hp0 : p 0 = 0) (hf0 : f 0 = 0) :
    Tendsto s atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      Tendsto p atTop (𝓝 (s₀ + q₀)) ∧ Tendsto f atTop (𝓝 (2 * s₀ + q₀)) := by
  let T_ref := s₀ / V₁
  have hT_pos : 0 < T_ref := div_pos hs₀ hV₁
  have hnd := (isDimLipolysisSolution_iff_nondim hV₁ hV₂ hK₂ hs₀).mp hdim
  have hq0_nd : 0 ≤ q (T_ref * 0) / K₂ := by simp only [mul_zero, hq0]; exact div_nonneg hq₀ hK₂.le
  have ⟨hs_t, hq_t, hp_t, hf_t⟩ := hnd.tendsto_equilibrium
    (div_pos hK₁ hs₀) (div_pos hs₀ hK₂) (div_pos hV₂ hV₁)
    (div_nonneg (mul_nonneg hσ (_root_.sq_nonneg _)) hV₂.le)
    (by simp [hs0, div_self hs₀.ne']) hq0_nd
    (by simp [hp0]) (by simp [hf0])
  have hdiv : Tendsto (fun t : ℝ ↦ t / T_ref) atTop atTop :=
    Tendsto.atTop_div_const hT_pos tendsto_id
  have hs_id : (fun t : ℝ ↦ s₀ * (s (T_ref * (t / T_ref)) / s₀)) = s := by
    ext t; rw [mul_div_cancel₀ _ hT_pos.ne', mul_div_cancel₀ _ hs₀.ne']
  have hq_id : (fun t : ℝ ↦ K₂ * (q (T_ref * (t / T_ref)) / K₂)) = q := by
    ext t; rw [mul_div_cancel₀ _ hT_pos.ne', mul_div_cancel₀ _ hK₂.ne']
  have hp_id : (fun t : ℝ ↦ s₀ * (p (T_ref * (t / T_ref)) / s₀)) = p := by
    ext t; rw [mul_div_cancel₀ _ hT_pos.ne', mul_div_cancel₀ _ hs₀.ne']
  have hf_id : (fun t : ℝ ↦ s₀ * (f (T_ref * (t / T_ref)) / s₀)) = f := by
    ext t; rw [mul_div_cancel₀ _ hT_pos.ne', mul_div_cancel₀ _ hs₀.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (hs_t.comp hdiv).const_mul s₀
    simp only [mul_zero] at h
    exact hs_id ▸ h
  · have h := (hq_t.comp hdiv).const_mul K₂
    simp only [mul_zero] at h
    exact hq_id ▸ h
  · have h := (hp_t.comp hdiv).const_mul s₀
    have heq : s₀ * (1 + (q (T_ref * 0) / K₂) / (s₀ / K₂)) = s₀ + q₀ := by
      simp only [mul_zero, hq0]; field_simp [hs₀.ne', hK₂.ne']
    rw [heq] at h
    exact hp_id ▸ h
  · have h := (hf_t.comp hdiv).const_mul s₀
    have heq : s₀ * (2 + (q (T_ref * 0) / K₂) / (s₀ / K₂)) = 2 * s₀ + q₀ := by
      simp only [mul_zero, hq0]; field_simp [hs₀.ne', hK₂.ne']
    rw [heq] at h
    exact hf_id ▸ h

/-- Whenever `s 0 = 1`, `0 ≤ q 0`, and `-m1 K 1 + V * κ * q 0 ^ 2 < 0` (in particular whenever
`q 0 = 0`), the substrate velocity `-m1 K (s t) + V * κ * q t ^ 2` stays strictly negative for all
`t ≥ 0`. Indeed, at any putative first zero `t₁ > 0` of `φ(t) = -m1 K (s t) + V * κ * q t ^ 2`,
`V * κ * q(t₁) ^ 2 = m1 K (s(t₁)) > 0` forces `q'(t₁) < 0` and hence `φ'(t₁) < 0`, contradicting
`φ < 0` on `[0, t₁)`. -/
theorem IsSQSubsystemSolution.s_deriv_neg {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hinit : -m1 K 1 + V * κ * q 0 ^ 2 < 0)
    {t : ℝ} (ht : 0 ≤ t) :
    -m1 K (s t) + V * κ * q t ^ 2 < 0 := by
  let φ : ℝ → ℝ := fun τ ↦ -m1 K (s τ) + V * κ * q τ ^ 2
  have hφ0 : φ 0 < 0 := by simpa [φ, hs0] using hinit
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Ici 0) :=
      hsq.continuousOn_s.div (continuousOn_const.add hsq.continuousOn_s) fun τ hτ ↦ by
        linarith [(hsq.sq_nonneg hK hL hV hκ (by linarith) hq0 hτ).1]
    exact hm1_c.neg.add (continuousOn_const.mul (hsq.continuousOn_q.pow 2))
  by_contra hge
  push Not at hge
  let S : Set ℝ := {τ ∈ Icc 0 t | 0 ≤ φ τ}
  have hS_closed : IsClosed S :=
    (hφ_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hT_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
  let t₁ := sInf S
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne hT_mem.1.1 (by
    rintro heq; have h0 : 0 ≤ φ 0 := heq ▸ hT_mem.2; linarith)
  have hφ_lt : ∀ τ ∈ Ico 0 t₁, φ τ < 0 := fun τ hτ ↦ by
    by_contra hnn; push Not at hnn
    have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
    have hmem : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans hT_mem.1.2⟩, hnn⟩
    exact (not_le_of_gt hτ.2) (csInf_le hbdd hmem)
  have hφ_t₁ : φ t₁ = 0 := by
    apply le_antisymm _ hT_mem.2
    have hcont_left : ContinuousWithinAt φ (Ico 0 t₁) t₁ :=
      (hφ_cont t₁ hT_mem.1.1).mono fun _ hx ↦ hx.1
    have hne : (𝓝[Ico 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
    exact le_of_tendsto hcont_left (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hφ_lt τ hτ).le)
  have hs_pos : 0 < s t₁ := hsq.s_pos hK hL hV hκ hs0 hq0 hT_mem.1.1
  have hq_pos : 0 < q t₁ := hsq.q_pos hK hL hV hκ hs0 hq0 ht₁_pos
  have hm1_pos : 0 < m1 K (s t₁) := m1_pos hK hs_pos
  have hVKq2 : V * κ * q t₁ ^ 2 = m1 K (s t₁) := by dsimp only [φ] at hφ_t₁; linarith
  have hκ_pos : 0 < κ := by
    by_contra hκ0; have hκ_eq : κ = 0 := le_antisymm (not_lt.mp hκ0) hκ
    rw [hκ_eq] at hVKq2; linarith
  have hq'_neg : L * (m1 K (s t₁) - V * dgLoss κ (q t₁)) < 0 := by
    have hm2_pos : 0 < m2 (q t₁) := m2_pos hq_pos
    have hdg : m1 K (s t₁) - V * dgLoss κ (q t₁) = -V * m2 (q t₁) - V * κ * q t₁ ^ 2 := by
      simp only [dgLoss_def]; linarith
    rw [hdg]
    exact mul_neg_of_pos_of_neg hL (by nlinarith)
  have hφ_deriv : HasDerivAt φ
      (-(K / (K + s t₁) ^ 2) * φ t₁ +
        2 * V * κ * q t₁ * (L * (m1 K (s t₁) - V * dgLoss κ (q t₁)))) t₁ := by
    have hm1_d : HasDerivAt (fun τ ↦ m1 K (s τ)) ((K / (K + s t₁) ^ 2) * φ t₁) t₁ :=
      (hasDerivAt_m1 (by linarith)).comp t₁ (hsq.hasDerivAt_s ht₁_pos)
    have hq2_d : HasDerivAt (fun τ ↦ V * κ * q τ ^ 2)
        (2 * V * κ * q t₁ * (L * (m1 K (s t₁) - V * dgLoss κ (q t₁)))) t₁ := by
      have hsq_d : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * q t₁) (q t₁) := by
        convert (hasDerivAt_id (q t₁)).mul (hasDerivAt_id (q t₁)) using 1
        · ext x; simp [sq]
        · dsimp only [id]; ring
      exact ((hsq_d.comp t₁ (hsq.hasDerivAt_q ht₁_pos)).const_mul (V * κ)).congr_deriv (by ring)
    exact (hm1_d.neg.add hq2_d).congr_deriv (by ring)
  have hφ'_neg : -(K / (K + s t₁) ^ 2) * φ t₁ +
      2 * V * κ * q t₁ * (L * (m1 K (s t₁) - V * dgLoss κ (q t₁))) < 0 := by
    rw [hφ_t₁, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (by positivity) hq'_neg
  have hsl : Tendsto (slope φ t₁) (𝓝[<] t₁)
      (𝓝 (-(K / (K + s t₁) ^ 2) * φ t₁ +
        2 * V * κ * q t₁ * (L * (m1 K (s t₁) - V * dgLoss κ (q t₁))))) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t₁)).mp hφ_deriv.hasDerivWithinAt
  have hne : (𝓝[<] t₁).NeBot := inferInstance
  have hsl_nonneg : 0 ≤ -(K / (K + s t₁) ^ 2) * φ t₁ +
      2 * V * κ * q t₁ * (L * (m1 K (s t₁) - V * dgLoss κ (q t₁))) := by
    refine ge_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with τ hτ
    rw [slope_def_field, hφ_t₁, sub_zero]
    exact div_nonneg_of_nonpos (hφ_lt τ ⟨hτ.1.le, hτ.2⟩).le (by linarith [hτ.2])
  linarith

/-- Strict anti-monotonicity (`StrictAntiOn s (Ici 0)`) of the substrate concentration `s` on
`[0, ∞)` whenever `s 0 = 1`, `0 ≤ q 0`, and `-m1 K 1 + V * κ * q 0 ^ 2 < 0` (in particular whenever
`q 0 = 0`). -/
theorem IsSQSubsystemSolution.strictAntiOn_s {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hinit : -m1 K 1 + V * κ * q 0 ^ 2 < 0) :
    StrictAntiOn s (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hsq.continuousOn_s fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hsq.hasDerivAt_s ht).deriv]
  exact hsq.s_deriv_neg hK hL hV hκ hs0 hq0 hinit ht.le

end Papers.arxiv_2209_06667
end
