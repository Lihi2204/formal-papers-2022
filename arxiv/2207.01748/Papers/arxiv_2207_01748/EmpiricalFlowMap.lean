module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01748.EmpiricalFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Empirical Flow Continuity, Pushforward Identity, and Integral Representation

Continuity, measurability, the empirical-measure pushforward identity (Section 3.1, Eq. (11)),
and the variation-of-constants integral representation (Appendix A.1, Eq. (28)) for the empirical
flow `ŝ_N` of Della Noce and Cournède (`arXiv:2207.01748`).

## Main declarations

* `Papers.arxiv_2207_01748.continuousOn_empiricalFlow` — continuity of `z ↦ ŝ_N(t, z.1, z.2)`
  on the open invariant parameter tube.
* `Papers.arxiv_2207_01748.measurable_empiricalFlow` — Borel measurability of
  `z ↦ (ŝ_N(t, z.1, z.2), z.2)` for every `t : ℝ`.
* `Papers.arxiv_2207_01748.populationEmpiricalMeasure_eq_map_empiricalFlow` — Eq. (11)
  (`schneider_article.tex:427, 490`): pushforward representation of `μ̂_N(t)`.
* `Papers.arxiv_2207_01748.empiricalFlow_integral_eq` — Appendix A.1, Eq. (28)
  (`schneider_article.tex:1413-1419`): variation-of-constants integral identity.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

private lemma gronwall_sq_sub_le {t K M C₁ : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (_hM : 0 ≤ M)
    (hC₁ : 2 * K + 1 ≤ C₁) {r₁ r₂ d₁ d₂ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Icc 0 t)) (hr₂_cont : ContinuousOn r₂ (Icc 0 t))
    (hr₁_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt r₁ (d₁ τ) τ)
    (hr₂_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt r₂ (d₂ τ) τ)
    (hdiff : ∀ τ ∈ Ioo 0 t, |d₁ τ - d₂ τ| ≤ K * |r₁ τ - r₂ τ| + M) :
    (r₁ t - r₂ t) ^ 2 ≤ ((r₁ 0 - r₂ 0) ^ 2 + M ^ 2 / C₁) * Real.exp (C₁ * t) := by
  have hC₁_pos : 0 < C₁ := by linarith
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-C₁ * τ) * ((r₁ τ - r₂ τ) ^ 2 + M ^ 2 / C₁)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ContinuousOn.mul (by fun_prop)
      (ContinuousOn.add (ContinuousOn.pow (hr₁_cont.sub hr₂_cont) 2) continuousOn_const)
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
      (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [interior_Icc] at hτ
      have hd1 := (hr₁_deriv τ hτ).sub (hr₂_deriv τ hτ)
      have hsq : HasDerivAt (fun u ↦ (r₁ u - r₂ u) ^ 2 + M ^ 2 / C₁)
          (2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ)) τ := by
        simpa using ((hd1.pow 2).add_const (M ^ 2 / C₁))
      have hexp : HasDerivAt (fun u ↦ Real.exp (-C₁ * u)) (Real.exp (-C₁ * τ) * (-C₁)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-C₁)).exp
      exact (hexp.mul hsq).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hτ
      have hd1 := (hr₁_deriv τ hτ).sub (hr₂_deriv τ hτ)
      have hsq : HasDerivAt (fun u ↦ (r₁ u - r₂ u) ^ 2 + M ^ 2 / C₁)
          (2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ)) τ := by
        simpa using ((hd1.pow 2).add_const (M ^ 2 / C₁))
      have hexp : HasDerivAt (fun u ↦ Real.exp (-C₁ * u)) (Real.exp (-C₁ * τ) * (-C₁)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-C₁)).exp
      change deriv ((fun u ↦ Real.exp (-C₁ * u)) * fun u ↦ (r₁ u - r₂ u) ^ 2 + M ^ 2 / C₁) τ ≤ 0
      rw [(hexp.mul hsq).deriv]
      have h1 : 2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ) ≤ 2 * |r₁ τ - r₂ τ| * |d₁ τ - d₂ τ| := by
        have hle := le_abs_self (2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
        exact hle
      have h2 : 2 * |r₁ τ - r₂ τ| * |d₁ τ - d₂ τ| ≤
          2 * |r₁ τ - r₂ τ| * (K * |r₁ τ - r₂ τ| + M) := by
        gcongr
        exact hdiff τ hτ
      have h3 : 2 * |r₁ τ - r₂ τ| * M ≤ (r₁ τ - r₂ τ) ^ 2 + M ^ 2 := by
        have hsq0 := sq_nonneg (|r₁ τ - r₂ τ| - M)
        rw [sub_sq, sq_abs] at hsq0
        linarith
      have h4 : 2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ) ≤ C₁ * (r₁ τ - r₂ τ) ^ 2 + M ^ 2 := by
        calc 2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ)
            ≤ 2 * |r₁ τ - r₂ τ| * (K * |r₁ τ - r₂ τ| + M) := h1.trans h2
          _ = 2 * K * |r₁ τ - r₂ τ| ^ 2 + 2 * |r₁ τ - r₂ τ| * M := by ring
          _ ≤ 2 * K * (r₁ τ - r₂ τ) ^ 2 + ((r₁ τ - r₂ τ) ^ 2 + M ^ 2) := by
              rw [sq_abs]; linarith
          _ = (2 * K + 1) * (r₁ τ - r₂ τ) ^ 2 + M ^ 2 := by ring
          _ ≤ C₁ * (r₁ τ - r₂ τ) ^ 2 + M ^ 2 := by gcongr
      have hC₁_eq : C₁ * ((r₁ τ - r₂ τ) ^ 2 + M ^ 2 / C₁) = C₁ * (r₁ τ - r₂ τ) ^ 2 + M ^ 2 := by
        field_simp [hC₁_pos.ne']
      calc Real.exp (-C₁ * τ) * -C₁ * ((r₁ τ - r₂ τ) ^ 2 + M ^ 2 / C₁) +
            Real.exp (-C₁ * τ) * (2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ))
          = Real.exp (-C₁ * τ) *
              (2 * (r₁ τ - r₂ τ) * (d₁ τ - d₂ τ) - C₁ * ((r₁ τ - r₂ τ) ^ 2 + M ^ 2 / C₁)) := by
            ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hgt : g t ≤ g 0 := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at hgt
  rw [show (-C₁ * 0 : ℝ) = 0 by ring, Real.exp_zero, one_mul] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (C₁ * t)).le
  have hexp_cancel : Real.exp (C₁ * t) * Real.exp (-C₁ * t) = 1 := by
    rw [← Real.exp_add, show C₁ * t + -C₁ * t = 0 by ring, Real.exp_zero]
  have hrew : Real.exp (C₁ * t) * (Real.exp (-C₁ * t) * ((r₁ t - r₂ t) ^ 2 + M ^ 2 / C₁)) =
      (r₁ t - r₂ t) ^ 2 + M ^ 2 / C₁ := by
    calc _ = (Real.exp (C₁ * t) * Real.exp (-C₁ * t)) * ((r₁ t - r₂ t) ^ 2 + M ^ 2 / C₁) := by ring
      _ = (r₁ t - r₂ t) ^ 2 + M ^ 2 / C₁ := by rw [hexp_cancel, one_mul]
  rw [hrew] at hmul
  have hM_nn : 0 ≤ M ^ 2 / C₁ := div_nonneg (sq_nonneg M) hC₁_pos.le
  linarith

private noncomputable def clampedLogEmpField7 {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (r_sol : ℝ → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R₀ γ₀ : ℝ) (t r : ℝ) : ℝ :=
  let cr := max (-7 * Rₘ) (min (7 * Rₘ) r)
  let avg := (N : ℝ)⁻¹ * ∑ j : Fin N, logCompetitionPotential Rₘ σᵣ σₓ cr (r_sol t j) ‖x₀ - x j‖
  γ₀ * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * avg) - effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * r

private lemma clampedLogEmpField7_lipschitz {N : ℕ} (hN : 2 ≤ N) {Rₘ σᵣ : ℝ} (σₓ : ℝ)
    (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (r_sol : ℝ → Fin N → ℝ) (hr_sol : ∀ t : ℝ, ∀ j, r_sol t j ∈ Icc 0 Rₘ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R₀ γ₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < Rₘ)
    (hγ₀ : 0 < γ₀) (t : ℝ) (u v : ℝ) :
    |clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol x₀ R₀ γ₀ t u -
      clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol x₀ R₀ γ₀ t v| ≤
      (γ₀ * (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1)) * |u - v| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have heff := effectiveGamma_bounds hN zero_lt_one hRₘ (Real.one_lt_exp_iff.mpr hR₀_pos)
    (by simpa using Real.exp_lt_exp.mpr hR₀_lt) hγ₀
  have heff_pos : 0 < effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ := by linarith
  let Kpot : ℝ := 1 / Rₘ + 1 / (2 * σᵣ)
  have hKpot_nonneg : 0 ≤ Kpot := by positivity
  dsimp [clampedLogEmpField7]
  let cu : ℝ := max (-7 * Rₘ) (min (7 * Rₘ) u)
  let cv : ℝ := max (-7 * Rₘ) (min (7 * Rₘ) v)
  have hc_diff : |cu - cv| ≤ |u - v| := by
    have h := (clampBox_lipschitz (-7 * Rₘ) (7 * Rₘ)).dist_le_mul u v
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h
  have hsum_diff : |(N : ℝ)⁻¹ * ∑ j : Fin N,
        logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| ≤ Kpot * |u - v| := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum : |∑ j : Fin N, (logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
        logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖)| ≤
        (N : ℝ) * (Kpot * |u - v|) := by
      calc |∑ j : Fin N, _|
          ≤ ∑ j : Fin N, |logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
              logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (Kpot * |u - v|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hb := logCompetitionPotential_lipschitz_in_box (σₓ := σₓ)
              (r₁ := cu) (r₂ := cv) hRₘ hσᵣ ‖x₀ - x j‖ (hr_sol t j) (hr_sol t j)
            rw [sub_self, abs_zero, add_zero] at hb
            exact hb.trans (mul_le_mul_of_nonneg_left hc_diff hKpot_nonneg)
        _ = (N : ℝ) * (Kpot * |u - v|) := by simp
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Kpot * |u - v|)) := by gcongr
      _ = Kpot * |u - v| := inv_mul_cancel_left₀ hN_pos.ne' _
  have heq : (γ₀ * R₀ * (1 - (N : ℝ) / ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * ∑ j,
        logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖)) -
        effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * u) -
      (γ₀ * R₀ * (1 - (N : ℝ) / ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * ∑ j,
        logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖)) -
        effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * v) =
      γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
        ((N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖ -
         (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖) -
      effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v) := by ring
  rw [heq]
  have habs1 : |γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
      ((N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖ -
       (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖)| =
      γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
        |(N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
         (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
  have habs2 : |effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v)| =
      effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * |u - v| := by
    rw [abs_mul, abs_of_pos heff_pos]
  calc |γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * _ -
          effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v)|
      ≤ |γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * _| +
          |effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v)| := abs_sub _ _
    _ = γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
          |(N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
           (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| +
          effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * |u - v| := by rw [habs1, habs2]
    _ ≤ γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * (Kpot * |u - v|) +
          effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * |u - v| := by gcongr
    _ ≤ γ₀ * Rₘ * ((N : ℝ) / ((N : ℝ) - 1)) * (Kpot * |u - v|) + γ₀ * |u - v| := by
          gcongr; exact heff.2.le
    _ = (γ₀ * (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1)) * |u - v| := by
          dsimp [Kpot]; ring

private lemma log_empiricalFlow_sub_sq_bound {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hz₁ : sₘ < z₁.1 ∧ z₁.1 < z₁.2.2.1 ∧ z₁.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z₁.2.2.2)
    (hz₂ : sₘ < z₂.1 ∧ z₂.1 < z₂.2.2.1 ∧ z₂.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z₂.2.2.2)
    {t : ℝ} (ht : 0 ≤ t) :
    let f₁ := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2
    let f₂ := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z₂.1 z₂.2
    let C₁ : ℝ := 2 * (z₁.2.2.2 + z₂.2.2.2 + 1) *
      (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) + 1
    let M : ℝ := (z₁.2.2.2 + z₂.2.2.2 + 1) *
      (((N : ℝ) / ((N : ℝ) - 1) + 4) * |Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| +
        Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / σₓ ^ 2) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|)) +
      (Rₘ * ((N : ℝ) / ((N : ℝ) - 1)) + 7 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2|
    (Real.log (f₁ t / sₘ) - Real.log (f₂ t / sₘ)) ^ 2 ≤
      ((Real.log (z₁.1 / sₘ) - Real.log (z₂.1 / sₘ)) ^ 2 + M ^ 2 / C₁) * Real.exp (C₁ * t) := by
  intro f₁ f₂ C₁ M
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h2N3 : (0 : ℝ) < 2 * (N : ℝ) - 3 := by linarith
  obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℝ → ℝ, r₁ = fun τ ↦ Real.log (f₁ τ / sₘ) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂_def⟩ : ∃ r₂ : ℝ → ℝ, r₂ = fun τ ↦ Real.log (f₂ τ / sₘ) := ⟨_, rfl⟩
  obtain ⟨r_sol, hr_sol_def⟩ : ∃ r_sol : ℝ → Fin N → ℝ, r_sol = fun τ j ↦
      Real.log (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ τ j / sₘ) := ⟨_, rfl⟩
  have hr_sol_mem : ∀ τ : ℝ, ∀ j, r_sol τ j ∈ Icc 0 Rₘ := by
    intro τ j
    rw [hr_sol_def]
    rcases lt_or_ge τ 0 with hneg | hnn
    · have heq : finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ τ j = s₀ j :=
        congrFun ((existsUnique_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ).choose_spec.1.1 τ hneg) j
      dsimp only; rw [heq]
      refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr (hs₀_low j).le), ?_⟩
      rw [← Real.log_exp Rₘ]
      exact Real.log_le_log (div_pos (hsₘ.trans (hs₀_low j)) hsₘ)
        ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using
          ((hs₀_high j).trans (hS_high j)).le))
    · obtain ⟨hl, hh⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hnn j
      dsimp only
      refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr hl.le), ?_⟩
      calc Real.log (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ τ j / sₘ)
          ≤ Real.log (Real.exp Rₘ) :=
            Real.log_le_log (div_pos (hsₘ.trans hl) hsₘ)
              ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using (hh.trans (hS_high j)).le))
        _ = Rₘ := Real.log_exp Rₘ
  have hr_bound : ∀ (f : ℝ → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ),
      (sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2) →
      (f = empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ z.1 z.2) →
      ∀ τ ≥ 0, |Real.log (f τ / sₘ)| ≤ 7 * Rₘ := by
    intro f z hz hf τ hτ
    subst hf
    obtain ⟨hb1, hb2⟩ := empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hτ
    have hf_pos : 0 < empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2 τ :=
      lt_of_lt_of_le (mul_pos hsₘ (Real.exp_pos _)) hb1
    rw [abs_le]; constructor
    · have hle : Real.exp (-7 * Rₘ) ≤
          empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 τ / sₘ := by
        rw [le_div_iff₀ hsₘ]
        have hexp : Real.exp (-7 * Rₘ) ≤ Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [div_eq_mul_inv]
          have hinv : (2 * (N : ℝ) - 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          nlinarith [hRₘ]
        nlinarith [mul_comm sₘ (Real.exp (-7 * Rₘ))]
      have hl := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp] at hl
      linarith
    · have hle : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 τ / sₘ ≤ Real.exp (7 * Rₘ) := by
        rw [div_le_iff₀ hsₘ]
        have hexp : Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ) ≤ Real.exp (7 * Rₘ) := by
          refine Real.exp_le_exp.mpr ?_
          have hfrac : (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) ≤ 7 := by
            rw [div_le_iff₀ h2N3]; linarith
          nlinarith [hRₘ]
        nlinarith [mul_comm sₘ (Real.exp (7 * Rₘ))]
      have hl := Real.log_le_log (div_pos hf_pos hsₘ) hle
      rwa [Real.log_exp] at hl
  have hR_bound : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
      (sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2) →
      0 < Real.log (z.2.2.1 / sₘ) ∧ Real.log (z.2.2.1 / sₘ) < Rₘ := by
    intro z hz
    refine ⟨Real.log_pos ((one_lt_div hsₘ).mpr (hz.1.trans hz.2.1)), ?_⟩
    rw [← Real.log_exp Rₘ]
    exact Real.log_lt_log (div_pos (hsₘ.trans (hz.1.trans hz.2.1)) hsₘ)
      ((div_lt_iff₀ hsₘ).mpr (by simpa [mul_comm] using hz.2.2.1))
  have hr_deriv : ∀ (f : ℝ → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
      (hz : sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2)
      (hf : f = empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2)
      {τ : ℝ} (hτ : 0 ≤ τ),
      HasDerivWithinAt (fun u ↦ Real.log (f u / sₘ))
        (clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z.2.1 (Real.log (z.2.2.1 / sₘ)) z.2.2.2 τ
          (Real.log (f τ / sₘ))) (Ici 0) τ := by
    intro f z hz hf τ hτ
    subst hf
    have hfp : 0 < empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2 τ :=
      lt_of_lt_of_le (mul_pos hsₘ (Real.exp_pos _))
        (empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hτ).1
    have hd := ((hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hτ).div_const sₘ).log
      (div_pos hfp hsₘ).ne'
    have hb := hr_bound _ z hz rfl τ hτ
    rw [abs_le] at hb
    convert hd using 1
    dsimp [clampedLogEmpField7]
    rw [min_eq_right hb.2, max_eq_right (by linarith [hb.1]), empiricalFlowRhs_def,
      empiricalCompetitionIndex_def,
      meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ τ hfp z.2.1,
      competitionPotential_self_zero sₘ Rₘ σᵣ σₓ]
    have hpot : ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ
          (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 τ)
          (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ τ j) ‖z.2.1 - x j‖ =
        ∑ j : Fin N, logCompetitionPotential Rₘ σᵣ σₓ
          (Real.log (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 τ / sₘ))
          (r_sol τ j) ‖z.2.1 - x j‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfeq : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 τ =
          sₘ * Real.exp (Real.log (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 τ / sₘ)) := by
        rw [Real.exp_log (div_pos hfp hsₘ), mul_div_cancel₀ _ hsₘ.ne']
      have hsj_pos := hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ j).1
      have hsjeq : finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ τ j = sₘ * Real.exp (r_sol τ j) := by
        rw [hr_sol_def]; dsimp only
        rw [Real.exp_log (div_pos hsj_pos hsₘ), mul_div_cancel₀ _ hsₘ.ne']
      conv_lhs => rw [hfeq, hsjeq, competitionPotential_eq_logCompetitionPotential hsₘ]
    rw [hpot, effectiveGamma_def]
    rw [div_one, Real.log_exp]
    field_simp [hfp.ne', hsₘ.ne', hRₘ.ne', hN1.ne']
    ring
  let K : ℝ := (z₁.2.2.2 + z₂.2.2.2 + 1) *
    (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1)
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    have h1 := hz₁.2.2.2
    have h2 := hz₂.2.2.2
    positivity
  have hM_nn : 0 ≤ M := by
    have h1 := hz₁.2.2.2
    have h2 := hz₂.2.2.2
    have h3 : 0 ≤ 1 / σₓ ^ 2 := one_div_nonneg.mpr (sq_nonneg σₓ)
    have hsum : 0 ≤ ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]
    positivity
  have hsq := gronwall_sq_sub_le (C₁ := C₁) ht hK_nn hM_nn
    (le_of_eq (by dsimp [C₁, K]; ring))
    (fun τ hτ ↦ (hr_deriv f₁ z₁ hz₁ rfl hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hr_deriv f₂ z₂ hz₂ rfl hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hr_deriv f₁ z₁ hz₁ rfl hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1))
    (fun τ hτ ↦ (hr_deriv f₂ z₂ hz₂ rfl hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1))
    (fun τ hτ ↦ by
      have hlip_r := clampedLogEmpField7_lipschitz hN σₓ hRₘ hσᵣ x r_sol hr_sol_mem
        z₁.2.1 (hR_bound z₁ hz₁).1 (hR_bound z₁ hz₁).2 hz₁.2.2.2 τ (r₁ τ) (r₂ τ)
      have hvar_z :
          |clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z₁.2.1 (Real.log (z₁.2.2.1 / sₘ)) z₁.2.2.2 τ (r₂
            τ) -
           clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z₂.2.1 (Real.log (z₂.2.2.1 / sₘ)) z₂.2.2.2 τ (r₂
             τ)| ≤
            M := by
        dsimp [clampedLogEmpField7]; rw [effectiveGamma_def, effectiveGamma_def]
        rw [div_one, Real.log_exp, div_one, Real.log_exp]
        set rc := max (-7 * Rₘ) (min (7 * Rₘ) (r₂ τ))
        have hr₂_abs : |r₂ τ| ≤ 7 * Rₘ := by
          rw [hr₂_def]; exact hr_bound f₂ z₂ hz₂ rfl τ hτ.1.le
        obtain ⟨S₁, hS₁_def⟩ : ∃ S₁ : ℝ, S₁ = (N : ℝ)⁻¹ * ∑ j : Fin N,
          logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₁.2.1 - x j‖ := ⟨_, rfl⟩
        obtain ⟨S₂, hS₂_def⟩ : ∃ S₂ : ℝ, S₂ = (N : ℝ)⁻¹ * ∑ j : Fin N,
          logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₂.2.1 - x j‖ := ⟨_, rfl⟩
        have hpot_eq : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (j : Fin N),
            logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖x₀ - x j‖ =
              competitionPotential sₘ Rₘ σᵣ σₓ (sₘ * Real.exp rc)
                (sₘ * Real.exp (r_sol τ j)) ‖x₀ - x j‖ := fun x₀ j ↦
          (competitionPotential_eq_logCompetitionPotential hsₘ Rₘ σᵣ σₓ rc (r_sol τ j)
            ‖x₀ - x j‖).symm
        have hsj_box : ∀ j : Fin N,
            sₘ ≤ sₘ * Real.exp (r_sol τ j) ∧ sₘ * Real.exp (r_sol τ j) ≤ sₘ * Real.exp Rₘ := by
          intro j
          refine ⟨le_mul_of_one_le_right hsₘ.le (Real.one_le_exp (hr_sol_mem τ j).1), ?_⟩
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr_sol_mem τ j).2) hsₘ.le
        have hS₁_b : 0 ≤ S₁ ∧ S₁ ≤ 1 := by
          rw [hS₁_def]
          refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ ?_), ?_⟩
          · rw [hpot_eq]
            exact competitionPotential_nonneg hsₘ hRₘ (hsj_box j).1
          · calc (N : ℝ)⁻¹ * ∑ j : Fin N,
                    logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₁.2.1 - x j‖
                ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
                    (inv_nonneg.mpr hN_pos.le)
                  rw [hpot_eq]
                  exact competitionPotential_le_one hsₘ hRₘ (hsj_box j).1 (hsj_box j).2
              _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
        have hS₂_b : 0 ≤ S₂ ∧ S₂ ≤ 1 := by
          rw [hS₂_def]
          refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ ?_), ?_⟩
          · rw [hpot_eq]
            exact competitionPotential_nonneg hsₘ hRₘ (hsj_box j).1
          · calc (N : ℝ)⁻¹ * ∑ j : Fin N,
                    logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₂.2.1 - x j‖
                ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
                    (inv_nonneg.mpr hN_pos.le)
                  rw [hpot_eq]
                  exact competitionPotential_le_one hsₘ hRₘ (hsj_box j).1 (hsj_box j).2
              _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
        have hS_diff : |S₁ - S₂| ≤ (1 / σₓ ^ 2) *
            ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|) := by
          rw [hS₁_def, hS₂_def, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
          calc (N : ℝ)⁻¹ * |∑ j : Fin N,
                  logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₁.2.1 - x j‖ -
                ∑ j : Fin N,
                  logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₂.2.1 - x j‖|
              = (N : ℝ)⁻¹ * |∑ j : Fin N,
                  (logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₁.2.1 - x j‖ -
                   logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₂.2.1 - x j‖)| := by
                rw [Finset.sum_sub_distrib]
            _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
                  |logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₁.2.1 - x j‖ -
                   logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₂.2.1 - x j‖| := by
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr hN_pos.le)
            _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
                  (1 / σₓ ^ 2) * |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
                  (inv_nonneg.mpr hN_pos.le)
                have hbox : |logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₁.2.1 - x j‖ -
                    logCompetitionPotential Rₘ σᵣ σₓ rc (r_sol τ j) ‖z₂.2.1 - x j‖| ≤
                    (1 / σₓ ^ 2) * |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| := by
                  simp only [logCompetitionPotential_def]
                  let num := r_sol τ j * (1 + Real.tanh ((r_sol τ j - rc) / σᵣ))
                  let q₁ := 2 * Rₘ * (1 + ‖z₁.2.1 - x j‖ ^ 2 / σₓ ^ 2)
                  let q₂ := 2 * Rₘ * (1 + ‖z₂.2.1 - x j‖ ^ 2 / σₓ ^ 2)
                  have hq₁ : 2 * Rₘ ≤ q₁ := by
                    have hnn : 0 ≤ ‖z₁.2.1 - x j‖ ^ 2 / σₓ ^ 2 := by positivity
                    dsimp [q₁]; nlinarith only [hRₘ, hnn]
                  have hq₂ : 2 * Rₘ ≤ q₂ := by
                    have hnn : 0 ≤ ‖z₂.2.1 - x j‖ ^ 2 / σₓ ^ 2 := by positivity
                    dsimp [q₂]; nlinarith only [hRₘ, hnn]
                  have hq₁_pos : 0 < q₁ := by linarith only [hRₘ, hq₁]
                  have hq₂_pos : 0 < q₂ := by linarith only [hRₘ, hq₂]
                  have hnum_nn : 0 ≤ num :=
                    mul_nonneg (hr_sol_mem τ j).1 (one_add_tanh_nonneg _)
                  have hnum_le : num ≤ 2 * Rₘ := by
                    have ht2 := one_add_tanh_le_two ((r_sol τ j - rc) / σᵣ)
                    have ht0 := one_add_tanh_nonneg ((r_sol τ j - rc) / σᵣ)
                    have hr0 := (hr_sol_mem τ j).1
                    have hrR := (hr_sol_mem τ j).2
                    dsimp [num]; nlinarith only [hr0, hrR, ht0, ht2]
                  have hrew : r_sol τ j / q₁ * (1 + Real.tanh ((r_sol τ j - rc) / σᵣ)) -
                      r_sol τ j / q₂ * (1 + Real.tanh ((r_sol τ j - rc) / σᵣ)) =
                      num * ((q₂ - q₁) / (q₁ * q₂)) := by
                    dsimp [num]; field_simp [hq₁_pos.ne', hq₂_pos.ne']
                  rw [hrew, abs_mul, abs_of_nonneg hnum_nn, abs_div,
                    abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
                  have hq_diff : |q₂ - q₁| = (2 * Rₘ / σₓ ^ 2) *
                      |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| := by
                    dsimp [q₁, q₂]
                    rw [show 2 * Rₘ * (1 + ‖z₂.2.1 - x j‖ ^ 2 / σₓ ^ 2) -
                        2 * Rₘ * (1 + ‖z₁.2.1 - x j‖ ^ 2 / σₓ ^ 2) =
                        -(2 * Rₘ / σₓ ^ 2) * (‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2) by ring,
                      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
                  rw [hq_diff]
                  calc num * ((2 * Rₘ / σₓ ^ 2) * |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| /
                          (q₁ * q₂))
                      ≤ (2 * Rₘ) * ((2 * Rₘ / σₓ ^ 2) *
                          |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| / ((2 * Rₘ) * (2 * Rₘ))) := by
                        gcongr
                    _ = (1 / σₓ ^ 2) * |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2| := by
                        field_simp [hRₘ.ne']
                exact hbox
            _ = (1 / σₓ ^ 2) *
                  ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|) := by
                rw [← Finset.mul_sum]; ring
        have h1 : |1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₁| ≤ (N : ℝ) / ((N : ℝ) - 1) := by
          rw [abs_le]; constructor
          · have hmul : ((N : ℝ) / ((N : ℝ) - 1)) * S₁ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * 1 :=
              mul_le_mul_of_nonneg_left hS₁_b.2 (div_nonneg hN_pos.le hN1.le)
            linarith only [hmul]
          · have hnn : 0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * S₁ :=
              mul_nonneg (div_nonneg hN_pos.le hN1.le) hS₁_b.1
            have hge1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := by
              rw [one_le_div hN1]; linarith only [hN_ge2]
            linarith only [hnn, hge1]
        have hS₂_1 : |1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₂| ≤ (N : ℝ) / ((N : ℝ) - 1) := by
          rw [abs_le]; constructor
          · have hmul : ((N : ℝ) / ((N : ℝ) - 1)) * S₂ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * 1 :=
              mul_le_mul_of_nonneg_left hS₂_b.2 (div_nonneg hN_pos.le hN1.le)
            linarith only [hmul]
          · have hnn : 0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * S₂ :=
              mul_nonneg (div_nonneg hN_pos.le hN1.le) hS₂_b.1
            have hge1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := by
              rw [one_le_div hN1]; linarith only [hN_ge2]
            linarith only [hnn, hge1]
        have h2N1 : 2 ≤ 2 * ((N : ℝ) - 1) := by linarith only [hN_ge2]
        have hden2 : 0 < 2 * ((N : ℝ) - 1) * Rₘ := by positivity
        have hR_le_den2 : Rₘ ≤ 2 * ((N : ℝ) - 1) * Rₘ :=
          le_mul_of_one_le_left hRₘ.le (by linarith only [h2N1])
        have hz₂_log_nn : 0 ≤ Real.log (z₂.2.2.1 / sₘ) :=
          Real.log_nonneg ((one_le_div hsₘ).mpr (hz₂.1.trans hz₂.2.1).le)
        have hz₂_log_le : Real.log (z₂.2.2.1 / sₘ) ≤ Rₘ := by
          rw [← Real.log_exp Rₘ]
          exact Real.log_le_log (div_pos (hsₘ.trans (hz₂.1.trans hz₂.2.1)) hsₘ)
            ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hz₂.2.2.1.le))
        have heff2 : |1 - Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)| ≤ 1 := by
          have hnn : 0 ≤ Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) :=
            div_nonneg hz₂_log_nn hden2.le
          have hle1 : Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) ≤ 1 :=
            (div_le_one hden2).mpr (hz₂_log_le.trans hR_le_den2)
          rw [abs_le]; constructor <;> linarith only [hnn, hle1]
        have hr2_coeff : |r₂ τ| / (2 * ((N : ℝ) - 1) * Rₘ) ≤ 4 := by
          rw [div_le_iff₀ hden2]
          calc |r₂ τ| ≤ 7 * Rₘ := hr₂_abs
            _ ≤ 4 * (2 * Rₘ) := by linarith only [hRₘ]
            _ ≤ 4 * (2 * ((N : ℝ) - 1) * Rₘ) :=
                mul_le_mul_of_nonneg_left (by nlinarith only [hRₘ, hN1, hN_ge2]) (by norm_num)
        have hlog2_abs : |Real.log (z₂.2.2.1 / sₘ)| ≤ Rₘ :=
          abs_le.mpr ⟨by linarith only [(hR_bound z₂ hz₂).1, hRₘ], (hR_bound z₂ hz₂).2.le⟩
        have hsplit : z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ) *
              (1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₁) -
              z₁.2.2.2 * (1 - Real.log (z₁.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) * r₂ τ -
            (z₂.2.2.2 * Real.log (z₂.2.2.1 / sₘ) *
              (1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₂) -
              z₂.2.2.2 * (1 - Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) * r₂ τ) =
            z₁.2.2.2 * ((Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)) *
              (1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₁) +
              Real.log (z₂.2.2.1 / sₘ) * (((N : ℝ) / ((N : ℝ) - 1)) * (S₂ - S₁)) +
              (Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)) *
                (r₂ τ / (2 * ((N : ℝ) - 1) * Rₘ))) +
            (z₁.2.2.2 - z₂.2.2.2) *
              (Real.log (z₂.2.2.1 / sₘ) * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₂) -
                (1 - Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) * r₂ τ) := by
          ring
        have hpos_sum : 0 ≤ z₁.2.2.2 + z₂.2.2.2 + 1 := by
          linarith only [hz₁.2.2.2, hz₂.2.2.2]
        rw [← hS₁_def, ← hS₂_def]
        dsimp only [clampedLogEmpField7, M]
        calc |z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ) * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₁) -
                z₁.2.2.2 * (1 - Real.log (z₁.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) * r₂ τ -
              (z₂.2.2.2 * Real.log (z₂.2.2.1 / sₘ) * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₂) -
                z₂.2.2.2 * (1 - Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) * r₂ τ)|
            ≤ |z₁.2.2.2| * (|Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| *
                |1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₁| +
                |Real.log (z₂.2.2.1 / sₘ)| * (((N : ℝ) / ((N : ℝ) - 1)) * |S₁ - S₂|) +
                |Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| *
                  (|r₂ τ| / (2 * ((N : ℝ) - 1) * Rₘ))) +
              |z₁.2.2.2 - z₂.2.2.2| *
                (|Real.log (z₂.2.2.1 / sₘ)| * |1 - ((N : ℝ) / ((N : ℝ) - 1)) * S₂| +
                  |1 - Real.log (z₂.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)| * |r₂ τ|) := by
              rw [hsplit]
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]
                gcongr
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_mul]
                  · rw [abs_mul, abs_mul, abs_of_pos (div_pos hN_pos hN1), abs_sub_comm S₂]
                · rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * ((N : ℝ) - 1) * Rₘ)]
              · rw [abs_mul]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                refine (abs_sub _ _).trans (add_le_add ?_ ?_)
                · rw [abs_mul]
                · rw [abs_mul]
          _ ≤ (z₁.2.2.2 + z₂.2.2.2 + 1) *
                (|Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| *
                    ((N : ℝ) / ((N : ℝ) - 1)) +
                  Rₘ * (((N : ℝ) / ((N : ℝ) - 1)) * ((1 / σₓ ^ 2) *
                    ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|))) +
                  |Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| * 4) +
              |z₁.2.2.2 - z₂.2.2.2| * (Rₘ * ((N : ℝ) / ((N : ℝ) - 1)) + 1 * (7 * Rₘ)) := by
              rw [abs_of_pos hz₁.2.2.2]
              have hγ_le : z₁.2.2.2 ≤ z₁.2.2.2 + z₂.2.2.2 + 1 := by linarith only [hz₂.2.2.2]
              gcongr
          _ = _ := by ring
      rw [← congr_fun hr₁_def τ, ← congr_fun hr₂_def τ]
      calc _ ≤ |clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z₁.2.1
                  (Real.log (z₁.2.2.1 / sₘ)) z₁.2.2.2 τ (r₁ τ) -
                clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z₁.2.1
                  (Real.log (z₁.2.2.1 / sₘ)) z₁.2.2.2 τ (r₂ τ)| +
              |clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z₁.2.1
                  (Real.log (z₁.2.2.1 / sₘ)) z₁.2.2.2 τ (r₂ τ) -
                clampedLogEmpField7 Rₘ σᵣ σₓ x r_sol z₂.2.1
                  (Real.log (z₂.2.2.1 / sₘ)) z₂.2.2.2 τ (r₂ τ)| :=
            abs_sub_le _ _ _
        _ ≤ (z₁.2.2.2 *
              (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1)) *
              |r₁ τ - r₂ τ| + M :=
            add_le_add hlip_r hvar_z
        _ ≤ K * |r₁ τ - r₂ τ| + M := by
            dsimp [K]; gcongr; linarith only [hz₂.2.2.2])
  have hr₀_eq : Real.log (f₁ 0 / sₘ) - Real.log (f₂ 0 / sₘ) =
      Real.log (z₁.1 / sₘ) - Real.log (z₂.1 / sₘ) := by
    dsimp only [f₁, f₂]; simp [empiricalFlow_zero]
  dsimp only [C₁]
  rw [hr₀_eq] at hsq
  exact hsq

private lemma isOpen_empTube (sₘ Rₘ : ℝ) :
    IsOpen {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ |
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2} := by
  have h1 : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | sₘ < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | z.1 < z.2.2.1} :=
    isOpen_lt continuous_fst (by fun_prop)
  have h3 : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | z.2.2.1 < sₘ * Real.exp Rₘ} :=
    isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | 0 < z.2.2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have heq : {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ |
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2} =
      ({z | sₘ < z.1} ∩ {z | z.1 < z.2.2.1}) ∩
        ({z | z.2.2.1 < sₘ * Real.exp Rₘ} ∩ {z | 0 < z.2.2.2}) := by
    ext z; simp [and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

/-- Continuity of `z ↦ empiricalFlow ... z.1 z.2 t` on the open invariant parameter tube. -/
theorem continuousOn_empiricalFlow {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) (t : ℝ) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ z.1 z.2 t)
      {z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ |
        sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2} := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
    {z | sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2}
  have hU_open : IsOpen U := isOpen_empTube sₘ Rₘ
  rcases lt_or_ge t 0 with hlt | hge
  · exact continuous_fst.continuousOn.congr fun z _ ↦
      empiricalFlow_neg hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ z.1 z.2 hlt
  · rw [continuousOn_iff_continuous_domRestrict]
    rw [Metric.continuous_iff]
    intro ⟨z₁, hz₁⟩ ε hε
    let r_fn : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ := fun z ↦
      Real.log (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2 t / sₘ)
    have hf_eq : ∀ z ∈ U, empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2 t = sₘ * Real.exp (r_fn z) := by
      intro z hz
      have hfp := lt_of_lt_of_le (mul_pos hsₘ (Real.exp_pos _))
        (empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hge).1
      dsimp [r_fn]
      rw [Real.exp_log (div_pos hfp hsₘ), mul_div_cancel₀ _ hsₘ.ne']
    have hcont_r_at : ContinuousAt r_fn z₁ := by
      rw [Metric.continuousAt_iff]
      intro η hη
      let C₁_max : ℝ := 2 * (z₁.2.2.2 + (z₁.2.2.2 + 1) + 1) *
        (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) + 1
      have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
      have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have hC₁_max_pos : 0 < C₁_max := by
        dsimp [C₁_max]
        have h1 := hz₁.2.2.2
        positivity
      have hC₁_min_ge1 : ∀ z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ, 0 < z₂.2.2.2 →
          1 ≤ 2 * (z₁.2.2.2 + z₂.2.2.2 + 1) *
            (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) + 1 := by
        intro z₂ hz₂
        have h1 := hz₁.2.2.2
        have hnn : 0 ≤ 2 * (z₁.2.2.2 + z₂.2.2.2 + 1) *
            (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) := by positivity
        linarith
      let M_fn : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ := fun z₂ ↦
        (z₁.2.2.2 + z₂.2.2.2 + 1) *
          (((N : ℝ) / ((N : ℝ) - 1) + 4) * |Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| +
            Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / σₓ ^ 2) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|)) +
        (Rₘ * ((N : ℝ) / ((N : ℝ) - 1)) + 7 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2|
      have hM_cont : ContinuousAt M_fn z₁ := by
        dsimp [M_fn]
        refine ContinuousAt.add (ContinuousAt.mul (by fun_prop) (ContinuousAt.add ?_ ?_)) ?_
        · refine ContinuousAt.mul continuousAt_const
            (ContinuousAt.abs (ContinuousAt.sub continuousAt_const ?_))
          exact ContinuousAt.log (Continuous.continuousAt (by fun_prop))
            (div_pos (hsₘ.trans (hz₁.1.trans hz₁.2.1)) hsₘ).ne'
        · refine ContinuousAt.mul continuousAt_const
            (ContinuousAt.mul continuousAt_const ?_)
          classical
          refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by fun_prop)
            fun j _ hj ih ↦ ?_
          simp only [Finset.sum_insert hj]
          exact ContinuousAt.add
            (ContinuousAt.abs (ContinuousAt.sub continuousAt_const
              (Continuous.continuousAt (by fun_prop)))) ih
        · exact ContinuousAt.mul continuousAt_const
            (ContinuousAt.abs (ContinuousAt.sub continuousAt_const
              (Continuous.continuousAt (by fun_prop))))
      have hM_zero : M_fn z₁ = 0 := by dsimp [M_fn]; simp
      have hlog0_cont : ContinuousAt (fun z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
          Real.log (z₁.1 / sₘ) - Real.log (z₂.1 / sₘ)) z₁ :=
        ContinuousAt.sub continuousAt_const
          (ContinuousAt.log (Continuous.continuousAt (by fun_prop))
            (div_pos (hsₘ.trans hz₁.1) hsₘ).ne')
      have hB_cont : ContinuousAt (fun z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
          ((Real.log (z₁.1 / sₘ) - Real.log (z₂.1 / sₘ)) ^ 2 + M_fn z₂ ^ 2) *
            Real.exp (C₁_max * t)) z₁ :=
        ((hlog0_cont.pow 2).add (hM_cont.pow 2)).mul continuousAt_const
      have hB_zero : ((Real.log (z₁.1 / sₘ) - Real.log (z₁.1 / sₘ)) ^ 2 + M_fn z₁ ^ 2) *
          Real.exp (C₁_max * t) = 0 := by simp [hM_zero]
      obtain ⟨δ₁, hδ₁, hU_sub⟩ := Metric.isOpen_iff.mp hU_open z₁ hz₁
      have hγ_cont : ContinuousAt
          (fun z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z₂.2.2.2) z₁ :=
        Continuous.continuousAt (by fun_prop)
      obtain ⟨δ₂, hδ₂, hγ_sub⟩ := Metric.continuousAt_iff.mp hγ_cont 1 zero_lt_one
      obtain ⟨δ₃, hδ₃, hB_sub⟩ := Metric.continuousAt_iff.mp hB_cont (η ^ 2) (sq_pos_of_pos hη)
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun {z₂} hz₂_dist ↦ ?_⟩
      have hz₂_U : z₂ ∈ U := hU_sub ((lt_min_iff.mp hz₂_dist).1)
      have hz₂_γ : z₂.2.2.2 ≤ z₁.2.2.2 + 1 := by
        have h1 := hγ_sub ((lt_min_iff.mp (lt_min_iff.mp hz₂_dist).2).1)
        rw [Real.dist_eq, abs_lt] at h1; linarith
      have hB_lt := hB_sub ((lt_min_iff.mp (lt_min_iff.mp hz₂_dist).2).2)
      rw [hB_zero, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hB_lt
      have hsq_le := log_empiricalFlow_sub_sq_bound hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hz₁ hz₂_U hge
      set C₁_val := 2 * (z₁.2.2.2 + z₂.2.2.2 + 1) *
        (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) + 1
      have hC₁_ge1 : 1 ≤ C₁_val := hC₁_min_ge1 z₂ hz₂_U.2.2.2
      have hC₁_le : C₁_val ≤ C₁_max := by
        dsimp [C₁_val, C₁_max]; gcongr
      have hdiv_le : M_fn z₂ ^ 2 / C₁_val ≤ M_fn z₂ ^ 2 :=
        div_le_self (sq_nonneg _) hC₁_ge1
      have hexp_le : Real.exp (C₁_val * t) ≤ Real.exp (C₁_max * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₁_le hge)
      have hdiff_sq_lt : (r_fn z₁ - r_fn z₂) ^ 2 < η ^ 2 := by
        dsimp only [r_fn, M_fn, C₁_val] at hsq_le ⊢
        calc (Real.log (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                  hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 t / sₘ) -
                Real.log (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                  hs₀_low hs₀_high hS_high hγ z₂.1 z₂.2 t / sₘ)) ^ 2
            ≤ ((Real.log (z₁.1 / sₘ) - Real.log (z₂.1 / sₘ)) ^ 2 +
                ((z₁.2.2.2 + z₂.2.2.2 + 1) *
                  (((N : ℝ) / ((N : ℝ) - 1) + 4) *
                    |Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| +
                    Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / σₓ ^ 2) *
                      ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|)) +
                  (Rₘ * ((N : ℝ) / ((N : ℝ) - 1)) + 7 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2|) ^ 2 /
                (2 * (z₁.2.2.2 + z₂.2.2.2 + 1) *
                  (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) + 1)) *
                Real.exp ((2 * (z₁.2.2.2 + z₂.2.2.2 + 1) *
                  (Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / Rₘ + 1 / (2 * σᵣ)) + 1) + 1) * t) := hsq_le
          _ ≤ ((Real.log (z₁.1 / sₘ) - Real.log (z₂.1 / sₘ)) ^ 2 +
                ((z₁.2.2.2 + z₂.2.2.2 + 1) *
                  (((N : ℝ) / ((N : ℝ) - 1) + 4) *
                    |Real.log (z₁.2.2.1 / sₘ) - Real.log (z₂.2.2.1 / sₘ)| +
                    Rₘ * (N : ℝ) / ((N : ℝ) - 1) * (1 / σₓ ^ 2) *
                      ((N : ℝ)⁻¹ * ∑ j : Fin N, |‖z₁.2.1 - x j‖ ^ 2 - ‖z₂.2.1 - x j‖ ^ 2|)) +
                  (Rₘ * ((N : ℝ) / ((N : ℝ) - 1)) + 7 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2|) ^ 2) *
                Real.exp (C₁_max * t) := by gcongr
          _ < η ^ 2 := hB_lt
      rw [Real.dist_eq, abs_sub_comm]
      by_contra hle
      push Not at hle
      have hsq_ge : η ^ 2 ≤ (r_fn z₁ - r_fn z₂) ^ 2 := by
        rw [← sq_abs (r_fn z₁ - r_fn z₂)]
        exact pow_le_pow_left₀ hη.le hle 2
      linarith
    have hcont_at_z₁ : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
        sₘ * Real.exp (r_fn z)) z₁ :=
      continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hcont_r_at)
    obtain ⟨δ, hδ, h_ball⟩ := Metric.continuousAt_iff.mp hcont_at_z₁ ε hε
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    change dist y.1 z₁ < δ at hy
    have h1 := h_ball hy
    rwa [← hf_eq y.1 y.2, ← hf_eq z₁ hz₁] at h1

/-- Measurability of `(s⁰, θ) ↦ (ŝ_N(t, s⁰, θ, z⁰_{1:N}), θ)` for all `t : ℝ`. -/
theorem measurable_empiricalFlow {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) (t : ℝ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2 t, z.2)) := by
  classical
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
    {z | sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2}
  have hU_open : IsOpen U := isOpen_empTube sₘ Rₘ
  have hcont_U := continuousOn_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ t
  have hf_meas : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z.1 z.2 t) := by
    have heq : (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 t) =
        U.piecewise (fun z ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 t) Prod.fst := by
      ext z
      by_cases hz : z ∈ U
      · simp [Set.piecewise, hz]
      · simp only [Set.piecewise, hz, ↓reduceIte]
        exact empiricalFlow_of_not_mem hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 hz t
    rw [heq]
    exact hcont_U.measurable_piecewise continuous_fst.continuousOn hU_open.measurableSet
  exact hf_meas.prodMk measurable_snd

/-- **Equation (11) (`schneider_article.tex:427, 490`)**: the population empirical measure at time
`t` is the pushforward of `μ̂_N(0, z⁰_{1:N})` under `(s⁰, θ) ↦ (ŝ_N(t, s⁰, θ, z⁰_{1:N}), θ)`. -/
theorem populationEmpiricalMeasure_eq_map_empiricalFlow {N : ℕ} (hN : 2 ≤ N)
    (sₘ Rₘ σᵣ σₓ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) (t : ℝ) :
    populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ t =
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ 0).map
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
          (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 t, z.2)) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [populationEmpiricalMeasure_def, populationEmpiricalMeasure_def]
  rw [TauCeti.Probability.map_empiricalMeasureOfFintype
    (measurable_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t)]
  dsimp only
  congr 1
  funext i
  simp only [Function.comp_apply, finitePlantSol_zero, empiricalFlow_eq_finitePlantSol]

/-- **Equation (28) (`schneider_article.tex:1413-1419`)**: variation-of-constants integral
representation of the empirical flow `ŝ_N(t, s_init, θ₀, z⁰_{1:N})` with effective damping rate
`γ_N(θ₀)`. -/
theorem empiricalFlow_integral_eq {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (hs_init_low : sₘ < s_init) (hs_init_high : s_init < θ₀.2.1)
    (hS₀_high : θ₀.2.1 < sₘ * Real.exp Rₘ) (hγ₀ : 0 < θ₀.2.2)
    {t : ℝ} (ht : 0 ≤ t) :
    let f := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ
    let γN := effectiveGamma N sₘ Rₘ θ₀.2.1 θ₀.2.2
    f t = sₘ * (s_init / sₘ) ^ Real.exp (-γN * t) *
      Real.exp (θ₀.2.2 * Real.log (θ₀.2.1 / sₘ) *
        ∫ τ in (0 : ℝ)..t,
          (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
            meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f τ) θ₀.1 (μ τ)) *
          Real.exp (γN * (τ - t))) := by
  intro f μ γN
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hf_pos : ∀ τ ≥ 0, 0 < f τ := fun τ hτ ↦
    lt_of_lt_of_le (mul_pos hsₘ (Real.exp_pos _))
      (empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀ hτ).1
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    fun τ hτ ↦ (hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀ hτ.1
      ).continuousWithinAt.mono Icc_subset_Ici_self
  let g : ℝ → ℝ := fun τ ↦ Real.exp (γN * τ) * Real.log (f τ / sₘ)
  let rhs : ℝ → ℝ := fun τ ↦
    Real.exp (γN * τ) * (θ₀.2.2 * Real.log (θ₀.2.1 / sₘ) *
      (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
        meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f τ) θ₀.1 (μ τ)))
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    dsimp [g]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (hf_cont.div_const sₘ) ?_)
    intro τ hτ
    exact (div_pos (hf_pos τ hτ.1) hsₘ).ne'
  have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivWithinAt g (rhs τ) (Ioi τ) τ := by
    intro τ hτ
    have hpos : 0 < f τ / sₘ := div_pos (hf_pos τ hτ.1.le) hsₘ
    have hlog : HasDerivWithinAt (fun u ↦ Real.log (f u / sₘ))
        ((empiricalFlowRhs N sₘ Rₘ σᵣ σₓ (μ τ) θ₀ (f τ) / sₘ) / (f τ / sₘ)) (Ioi τ) τ :=
      (((hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀
        hτ.1.le).mono (Ioi_subset_Ici hτ.1.le)).div_const sₘ).log hpos.ne'
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (γN * u))
        (Real.exp (γN * τ) * γN) (Ioi τ) τ :=
      ((Real.hasDerivAt_exp (γN * τ)).comp τ
        (by simpa using (hasDerivAt_id τ).const_mul γN)).hasDerivWithinAt
    convert hexp.mul hlog using 1
    rw [empiricalFlowRhs_def, empiricalCompetitionIndex_def,
      competitionPotential_self_zero sₘ Rₘ σᵣ σₓ (f τ)]
    have hne : f τ ≠ 0 := (hf_pos τ hτ.1.le).ne'
    have hdiv2 : Real.log (f τ / sₘ) / (2 * Rₘ) / ((N : ℝ) - 1) =
        Real.log (f τ / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) := by
      rw [div_div, show 2 * Rₘ * ((N : ℝ) - 1) = 2 * ((N : ℝ) - 1) * Rₘ by ring]
    rw [hdiv2]
    dsimp only [rhs, γN]; rw [effectiveGamma_def]
    field_simp [hne, hsₘ.ne', hRₘ.ne', hN1.ne']
    ring
  have hrhs_cont : ContinuousOn rhs (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    dsimp [rhs]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul continuousOn_const
      (continuousOn_const.sub (ContinuousOn.mul continuousOn_const ?_)))
    have hmcp : ∀ τ ∈ Icc (0 : ℝ) t,
        meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f τ) θ₀.1 (μ τ) =
          (N : ℝ)⁻¹ * ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ (f τ)
            (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ τ j) ‖θ₀.1 - x j‖ :=
      fun τ hτ ↦ meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ τ (hf_pos τ hτ.1) θ₀.1
    refine ContinuousOn.congr ?_ hmcp
    refine ContinuousOn.mul continuousOn_const ?_
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [continuousOn_const])
      fun j S' hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    refine ContinuousOn.add ?_ ih
    simp_rw [competitionPotential_def]
    refine ContinuousOn.mul (ContinuousOn.div (ContinuousOn.log ?_ ?_) continuousOn_const
      (fun _ _ ↦ by positivity)) ?_
    · intro τ hτ
      exact (hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 j).continuousWithinAt.mono Icc_subset_Ici_self
        |>.div_const sₘ
    · intro τ hτ
      exact (div_pos (hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 j).1) hsₘ).ne'
    · refine continuousOn_const.add (Real.continuous_tanh.comp_continuousOn
        ((ContinuousOn.log ?_ ?_).div_const σᵣ))
      · intro τ hτ
        exact ((hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ hτ.1 j).continuousWithinAt.mono Icc_subset_Ici_self).div
          (hf_cont τ hτ) (hf_pos τ hτ.1).ne'
      · intro τ hτ
        exact (div_pos (hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ hτ.1 j).1) (hf_pos τ hτ.1)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv
    hrhs_cont.intervalIntegrable
  have hg0 : g 0 = Real.log (s_init / sₘ) := by
    simp [g, f, empiricalFlow_zero]
  rw [hg0] at hftc
  have hmul : Real.exp (-γN * t) * g t = Real.exp (-γN * t) *
      (Real.log (s_init / sₘ) + ∫ τ in (0 : ℝ)..t, rhs τ) := by
    congr 1; linarith
  have hgt_eq : Real.log (f t / sₘ) =
      Real.log (s_init / sₘ) * Real.exp (-γN * t) +
      θ₀.2.2 * Real.log (θ₀.2.1 / sₘ) *
        ∫ τ in (0 : ℝ)..t,
          (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
            meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f τ) θ₀.1 (μ τ)) *
          Real.exp (γN * (τ - t)) := by
    have h1 : Real.exp (-γN * t) * g t = Real.log (f t / sₘ) := by
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add, show -γN * t + γN * t = 0 by ring, Real.exp_zero, one_mul]
    rw [h1] at hmul
    have hint_pull : Real.exp (-γN * t) * ∫ τ in (0 : ℝ)..t, rhs τ =
        θ₀.2.2 * Real.log (θ₀.2.1 / sₘ) *
          ∫ τ in (0 : ℝ)..t,
            (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
              meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f τ) θ₀.1 (μ τ)) *
            Real.exp (γN * (τ - t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [rhs]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      have hexp_eq : -γN * t + γN * τ = γN * (τ - t) := by ring
      rw [hexp_eq]
      ring
    rw [hmul, mul_add, hint_pull]
    ring
  have hs0_pos : 0 < s_init / sₘ := div_pos (hsₘ.trans hs_init_low) hsₘ
  rw [Real.rpow_def_of_pos hs0_pos]
  have hexp := congrArg Real.exp hgt_eq
  rw [Real.exp_log (div_pos (hf_pos t ht) hsₘ), Real.exp_add] at hexp
  have := (div_eq_iff hsₘ.ne').mp hexp
  rw [this, mul_comm _ sₘ, ← mul_assoc]

end

end Papers.arxiv_2207_01748
