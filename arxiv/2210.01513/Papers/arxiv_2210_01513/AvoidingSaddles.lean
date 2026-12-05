module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter L. Bartlett, Philip M. Long, Olivier
   Bousquet, "The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting
   Towards Wide Minima", arXiv:2210.01513 (v2), https://arxiv.org/abs/2210.01513. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01513.EarlyDescent
public import Papers.arxiv_2210_01513.GradientDescentForm

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Avoiding Non-Minimal Stationary Points for Quadratic SAM

This module formalizes the first part of Subsection 3.4 (`\label{s:avoiding}`, `paper.tex:930-1138`)
of Bartlett, Long, and Bousquet (`arXiv:2210.01513v2`), covering `\label{l:tau_by_log_odds}` and
`\label{l:p_one_bigger}` together with a counterexample documenting source discrepancies discovered
during formalization. The remaining lemmas of Subsection 3.4 are formalized in
`Papers.«arxiv-2210.01513».OscillationConvergence`.

## Main declarations

* Lemma `\label{l:tau_by_log_odds}` (`paper.tex:940-963`):
  `Papers.«arxiv-2210.01513».samEnergyGap_nonneg`,
  `Papers.«arxiv-2210.01513».samEnergyGap_le_half_ratio`.
* Lemma `\label{l:p_one_bigger}` (`paper.tex:967-1138`):
  `Papers.«arxiv-2210.01513».samMu_pos`, `Papers.«arxiv-2210.01513».samMu_le_eta_lam_last`,
  `Papers.«arxiv-2210.01513».samMu_le_half`, `Papers.«arxiv-2210.01513».samMuThreshold`,
  `Papers.«arxiv-2210.01513».samBadStepBound`,
  `Papers.«arxiv-2210.01513».samGradStep_ratio_lt_iff_norm_div_samBeta_lt`,
  `Papers.«arxiv-2210.01513».samGradStep_ratio_le_of_norm_div_samBeta_lt`,
  `Papers.«arxiv-2210.01513».samGradStep_ratio_le_bad_of_norm_le_ball`,
  `Papers.«arxiv-2210.01513».not_p_one_bigger_iff_of_coord_zero_counterexample`,
  `Papers.«arxiv-2210.01513».one_add_mul_sq_lt_samMuThreshold`,
  `Papers.«arxiv-2210.01513».finite_bad_threshold_steps`,
  `Papers.«arxiv-2210.01513».ncard_bad_threshold_steps_le`,
  `Papers.«arxiv-2210.01513».ncard_bad_ratio_steps_le`,
  `Papers.«arxiv-2210.01513».samEnergyGap_le_of_ball_le`,
  `Papers.«arxiv-2210.01513».samEnergyGap_le_eps_of_ge`.

## Formalization notes

* Lemma `\label{l:p_one_bigger}` (`paper.tex:967-1018`): (i) the strict ratio equivalence requires
  `v_i ≠ 0` for all `i` (`not_p_one_bigger_iff_of_coord_zero_counterexample`); (ii) the bad-step
  bound inherits the repaired constant `4` from `\label{l:breakaway2}` (`samBadStepBound`);
  (iii) the exponential decay bounds apply to the shifted step count `t - T₀` after entering the
  absorbing ball.
-/

public section

namespace Papers.arxiv_2210_01513

/-! ### Lemma 10: Transverse Energy Gap via Log-Odds Ratio (`l:tau_by_log_odds`) -/

section EnergyGap

variable {d : ℕ}

/-- Nonnegativity `0 ≤ δ_t` of the transverse gradient-energy defect (`paper.tex:936-938`). -/
theorem samEnergyGap_nonneg [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ samEnergyGap v := by
  rw [samEnergyGap_def, sub_nonneg]
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [div_le_one hnv]
    have hsq : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      linarith [sq_zero_add_transverseSqSum v, transverseSqSum_nonneg v]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg v)] at habs

/-- Unconditional upper bound `δ_t ≤ (1 / 2) * (∑_{i ≥ 2} v_i² / v_1²)` whenever `v_1 ≠ 0`
(`paper.tex:940-963`). -/
theorem samEnergyGap_le_half_ratio [NeZero d] {v : EuclideanSpace ℝ (Fin d)} (hv0 : v 0 ≠ 0) :
    samEnergyGap v ≤ (1 / 2 : ℝ) * (transverseSqSum v / (v 0) ^ 2) := by
  rw [samEnergyGap_def]
  set α : ℝ := transverseSqSum v / (v 0) ^ 2
  have hα_nn : 0 ≤ α := div_nonneg (transverseSqSum_nonneg v) (sq_nonneg _)
  have hv0_abs : 0 < |v 0| := abs_pos.mpr hv0
  have h1α : 0 < 1 + α := by linarith
  have hnorm_eq : ‖v‖ = |v 0| * Real.sqrt (1 + α) := by
    refine (sq_eq_sq₀ (norm_nonneg v) (by positivity)).mp ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt h1α.le, ← sq_zero_add_transverseSqSum v]
    dsimp only [α]
    field_simp [pow_ne_zero 2 hv0]
  have hdiv_eq : |v 0| / ‖v‖ = 1 / Real.sqrt (1 + α) := by
    rw [hnorm_eq, div_mul_eq_div_div, div_self hv0_abs.ne']
  rw [hdiv_eq]
  rcases le_or_gt 2 α with h2 | h2
  · have hpos : 0 ≤ 1 / Real.sqrt (1 + α) := by positivity
    linarith
  · have hsub_pos : 0 < 1 - α / 2 := by linarith
    have hsq_le : (1 - α / 2) ^ 2 * (1 + α) ≤ 1 := by
      have hid : 1 - (1 - α / 2) ^ 2 * (1 + α) = α ^ 2 * (3 - α) / 4 := by ring
      have hnn : 0 ≤ α ^ 2 * (3 - α) / 4 := by
        have h3 : 0 ≤ 3 - α := by linarith
        positivity
      linarith
    have hsqrt_le : (1 - α / 2) * Real.sqrt (1 + α) ≤ 1 := by
      have hsq : ((1 - α / 2) * Real.sqrt (1 + α)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1α.le, one_pow]
        exact hsq_le
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity), abs_one] at habs
    have hle : 1 - α / 2 ≤ 1 / Real.sqrt (1 + α) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr h1α)).mpr hsqrt_le
    linarith

end EnergyGap

/-! ### Lemma 11: Contraction of Non-Leading Coordinates (`l:p_one_bigger`) -/

section RatioContraction

variable {d : ℕ}

private abbrev lastIdx (d : ℕ) [NeZero d] : Fin d :=
  ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

/-- Strict positivity `0 < μ` of `samMu` under `λ_1 > λ_2`, `λ_i > 0`, and `η > 0`. -/
theorem samMu_pos {lam : Fin d → ℝ} (hd : 2 ≤ d) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η : ℝ} (hη_pos : 0 < η) :
    0 < samMu lam hd η := by
  rw [samMu_def]
  refine lt_min (mul_pos hη_pos (hlam_pos _)) ?_
  have h1 : 1 < lam ⟨0, by omega⟩ / lam ⟨1, by omega⟩ :=
    (one_lt_div (hlam_pos _)).mpr hlam_lt
  nlinarith

/-- Upper bound `μ ≤ η λ_d` (`paper.tex:1137`). -/
theorem samMu_le_eta_lam_last (lam : Fin d → ℝ) (hd : 2 ≤ d) (η : ℝ) :
    samMu lam hd η ≤ η * lam ⟨d - 1, by omega⟩ := by
  rw [samMu_def]
  exact min_le_left _ _

/-- Upper bound `μ ≤ 1 / 2` under `Antitone lam`, `λ_1 > 0`, and `0 < η < 1 / (2 λ_1)`
(`paper.tex:1137`). -/
theorem samMu_le_half [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d) (hlam_anti : Antitone lam)
    (hlam0 : 0 < lam 0) {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    samMu lam hd η ≤ 1 / 2 := by
  have h1 := samMu_le_eta_lam_last lam hd η
  have h2 := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 ⟨d - 1, by omega⟩
  linarith

/-- Critical norm-ratio threshold separating strict transverse contraction from bad steps in
Lemma `\label{l:p_one_bigger}` (`paper.tex:978-981`). -/
noncomputable def samMuThreshold (lam : Fin d → ℝ) (hd : 2 ≤ d) (η : ℝ) : ℝ :=
  (2 - η * lam ⟨0, by omega⟩) /
      (2 - η * lam ⟨0, by omega⟩ - (η * lam ⟨d - 1, by omega⟩ - samMu lam hd η) -
        η * lam ⟨d - 1, by omega⟩ * samMu lam hd η) *
    (1 + (1 + samMu lam hd η) * (lam ⟨d - 1, by omega⟩ / lam ⟨0, by omega⟩) ^ 2)

/-- Definitional expansion of `samMuThreshold`. -/
theorem samMuThreshold_def (lam : Fin d → ℝ) (hd : 2 ≤ d) (η : ℝ) :
    samMuThreshold lam hd η =
      (2 - η * lam ⟨0, by omega⟩) /
          (2 - η * lam ⟨0, by omega⟩ - (η * lam ⟨d - 1, by omega⟩ - samMu lam hd η) -
            η * lam ⟨d - 1, by omega⟩ * samMu lam hd η) *
        (1 + (1 + samMu lam hd η) * (lam ⟨d - 1, by omega⟩ / lam ⟨0, by omega⟩) ^ 2) := by
  rw [samMuThreshold]

/-- Repaired upper bound `T_1 = 4 β_1 λ_1³ / (η β_d λ_d⁴)` on the number of post-`T₀` bad steps in
Lemma `\label{l:p_one_bigger}` (carrying the repaired constant `4` from `\label{l:breakaway2}`). -/
noncomputable def samBadStepBound [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) : ℝ :=
  4 * samBeta lam η ρ 0 * (lam 0) ^ 3 /
    (η * samBeta lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ *
      (lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) ^ 4)

/-- Definitional expansion of `samBadStepBound`. -/
theorem samBadStepBound_def [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) :
    samBadStepBound lam η ρ =
      4 * samBeta lam η ρ 0 * (lam 0) ^ 3 /
        (η * samBeta lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ *
          (lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) ^ 4) := by
  rw [samBadStepBound]

private lemma samBadStepBound_pos [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    0 < samBadStepBound lam η ρ := by
  rw [samBadStepBound_def]
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hbl := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos (lastIdx d))
  have hl0 := hlam_pos 0
  have hll := hlam_pos (lastIdx d)
  positivity

private lemma samMuThreshold_mul_samBeta_eq [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩) :
    samMuThreshold lam hd η * samBeta lam η ρ 0 =
      ((1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) * samGamma lam η ρ (lastIdx d)) /
        ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d))) := by
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hd2 := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hden_eq :
      2 - η * lam ⟨0, by omega⟩ - (η * lam ⟨d - 1, by omega⟩ - samMu lam hd η) -
          η * lam ⟨d - 1, by omega⟩ * samMu lam hd η =
        (1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) := by
    have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
    have hl : (⟨d - 1, by omega⟩ : Fin d) = lastIdx d := rfl
    rw [h0, hl]
    ring
  have hden_pos : 0 < (1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) := by
    positivity
  have hprod0 : (1 - η * lam 0) * samGamma lam η ρ 0 = η * ρ * (lam 0) ^ 2 := by
    rw [samGamma_def, mul_div_cancel₀ _ hw0.ne']
  have hprodl :
      (1 - η * lam (lastIdx d)) * samGamma lam η ρ (lastIdx d) =
        η * ρ * (lam (lastIdx d)) ^ 2 := by
    rw [samGamma_def, mul_div_cancel₀ _ hwl.ne']
  rw [samMuThreshold_def, hden_eq, samBeta_def]
  have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
  have hl : (⟨d - 1, by omega⟩ : Fin d) = lastIdx d := rfl
  rw [h0, hl]
  have hnum :
      (1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) * samGamma lam η ρ (lastIdx d) =
        η * ρ * (lam 0) ^ 2 * (1 + (1 + samMu lam hd η) * (lam (lastIdx d) / lam 0) ^ 2) := by
    rw [hprod0, mul_assoc (1 + samMu lam hd η), hprodl]
    field_simp [(hlam_pos 0).ne']
  rw [hnum]
  field_simp [hd2.ne', hden_pos.ne']

private lemma mu_weighted_gamma_antitone [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩) (i : Fin d) :
    ((1 - η * lam 0) * samGamma lam η ρ 0 +
        (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) * samGamma lam η ρ (lastIdx d)) /
      ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d))) ≤
    ((1 - η * lam 0) * samGamma lam η ρ 0 +
        (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ i) /
      ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i)) := by
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
  have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hile : i ≤ lastIdx d := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)
  have hwi_le_wl : 1 - η * lam i ≤ 1 - η * lam (lastIdx d) := by
    linarith [mul_le_mul_of_nonneg_left (hlam_anti hile) hη_pos.le]
  have hgl_le_gi : samGamma lam η ρ (lastIdx d) ≤ samGamma lam η ρ i :=
    samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0) hρ hη_pos hη_lt hile
  have hgl_le_g0 : samGamma lam η ρ (lastIdx d) ≤ samGamma lam η ρ 0 :=
    samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0) hρ hη_pos hη_lt
      (Fin.zero_le (lastIdx d))
  have hd1 : 0 < (1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) := by
    positivity
  have hd2 : 0 < (1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i) := by positivity
  have hstep1 :
      ((1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) * samGamma lam η ρ (lastIdx d)) /
        ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d))) ≤
      ((1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ (lastIdx d)) /
        ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i)) := by
    rw [div_le_div_iff₀ hd1 hd2]
    have hprod :
        0 ≤ (1 - η * lam 0) * (1 + samMu lam hd η) *
          ((1 - η * lam (lastIdx d)) - (1 - η * lam i)) *
          (samGamma lam η ρ 0 - samGamma lam η ρ (lastIdx d)) := by
      have h1 : 0 ≤ (1 - η * lam (lastIdx d)) - (1 - η * lam i) := sub_nonneg.mpr hwi_le_wl
      have h2 : 0 ≤ samGamma lam η ρ 0 - samGamma lam η ρ (lastIdx d) := sub_nonneg.mpr hgl_le_g0
      positivity
    linarith
  have hstep2 :
      ((1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ (lastIdx d)) /
        ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i)) ≤
      ((1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ i) /
        ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i)) := by
    gcongr
  exact hstep1.trans hstep2

private lemma mu_weighted_gamma_lt_gamma0 [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    samMuThreshold lam hd η * samBeta lam η ρ 0 < samGamma lam η ρ 0 := by
  rw [samMuThreshold_mul_samBeta_eq hd hlam_anti hlam_pos hρ hη_pos hη_lt hlam_lt]
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hden : 0 < (1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) := by
    positivity
  have hgl_lt : samGamma lam η ρ (lastIdx d) < samGamma lam η ρ 0 := by
    rw [samGamma_def, samGamma_def]
    have hll_lt : lam (lastIdx d) < lam 0 := by
      have h1l : (⟨1, by omega⟩ : Fin d) ≤ lastIdx d := Fin.mk_le_mk.mpr (by omega)
      exact (hlam_anti h1l).trans_lt hlam_lt
    have hy : η * lam 0 < 1 := by
      have := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) 0
      linarith
    exact gamma_formula_lt_of_lt (hlam_pos _).le hll_lt hρ hη_pos hy
  rw [div_lt_iff₀ hden]
  have hpos : 0 < (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) := by positivity
  nlinarith

private lemma mu_quad_iff_of_ne_zero [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v : EuclideanSpace ℝ (Fin d)} (hnv : 0 < ‖v‖)
    {i : Fin d} (hi : i ≠ 0) :
    (1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 >
        ((1 + samMu lam hd η) * (1 - η * lam i)) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 ↔
      ‖v‖ <
        ((1 - η * lam 0) * samGamma lam η ρ 0 +
            (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ i) /
          ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i)) := by
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
  have hi1 : (⟨1, by omega⟩ : Fin d) ≤ i :=
    Fin.mk_le_mk.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi))
  have hli_lt : lam i < lam 0 := (hlam_anti hi1).trans_lt hlam_lt
  have hwa_lt : 1 - η * lam 0 < (1 + samMu lam hd η) * (1 - η * lam i) := by
    have h1 : 1 - η * lam 0 < 1 - η * lam i := by
      linarith [mul_lt_mul_of_pos_left hli_lt hη_pos]
    nlinarith
  have hprod :
      (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ i ≤
        (1 - η * lam 0) * samGamma lam η ρ 0 := by
    rw [mul_assoc, samGamma_def, samGamma_def, mul_div_cancel₀ _ hwi.ne',
      mul_div_cancel₀ _ hw0.ne']
    have hμ_le : samMu lam hd η ≤ (lam ⟨0, by omega⟩ / lam ⟨1, by omega⟩) ^ 2 - 1 := by
      rw [samMu_def]
      exact min_le_right _ _
    have h1μ : (1 + samMu lam hd η) * (lam ⟨1, by omega⟩) ^ 2 ≤ (lam 0) ^ 2 := by
      have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
      rw [h0, div_pow] at hμ_le
      have h1pos : 0 < (lam ⟨1, by omega⟩) ^ 2 := sq_pos_of_pos (hlam_pos _)
      have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 + samMu lam hd η ≤
        (lam 0) ^ 2 / (lam ⟨1, by omega⟩) ^ 2) h1pos.le
      rwa [div_mul_cancel₀ _ h1pos.ne'] at hmul
    have hli_sq : (lam i) ^ 2 ≤ (lam ⟨1, by omega⟩) ^ 2 :=
      pow_le_pow_left₀ (hlam_pos i).le (hlam_anti hi1) 2
    have hsq : (1 + samMu lam hd η) * (lam i) ^ 2 ≤ (lam 0) ^ 2 :=
      (mul_le_mul_of_nonneg_left hli_sq (by linarith)).trans h1μ
    have hηρ : 0 < η * ρ := mul_pos hη_pos hρ
    nlinarith
  exact compare_quadratics hnv hw0.le hwa_lt hprod

/-- Part 1 of Lemma `\label{l:p_one_bigger}` (`paper.tex:974-982`): when all coordinates `v_i` are
nonzero and `‖v‖ ≠ γ_1`, every non-leading squared coordinate ratio strictly contracts by
`(1 + μ)^{-2}` if and only if `‖v‖ / β_1 < samMuThreshold lam hd η`. -/
theorem samGradStep_ratio_lt_iff_norm_div_samBeta_lt [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i : Fin d, v i ≠ 0)
    (hng : ‖v‖ ≠ samGamma lam η ρ 0) :
    (∀ i : Fin d, i ≠ 0 →
        (samGradStep lam η ρ v i) ^ 2 / (samGradStep lam η ρ v 0) ^ 2 <
          (1 / (1 + samMu lam hd η) ^ 2) * ((v i) ^ 2 / (v 0) ^ 2)) ↔
      ‖v‖ / samBeta lam η ρ 0 < samMuThreshold lam hd η := by
  have hv_ne : v ≠ 0 := fun h0 ↦ hv 0 (by simp [h0])
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hstep0_ne : samGradStep lam η ρ v 0 ≠ 0 := by
    rw [samGradStep_apply_eq_gamma ρ v hw0.ne']
    exact mul_ne_zero (mul_ne_zero hw0.ne' (sub_ne_zero.mpr hng)) (div_ne_zero (hv 0) hnv.ne')
  have hstep0_sq : 0 < (samGradStep lam η ρ v 0) ^ 2 := sq_pos_of_ne_zero hstep0_ne
  have hcoord_iff : ∀ i : Fin d, i ≠ 0 →
      ((samGradStep lam η ρ v i) ^ 2 / (samGradStep lam η ρ v 0) ^ 2 <
          (1 / (1 + samMu lam hd η) ^ 2) * ((v i) ^ 2 / (v 0) ^ 2) ↔
        ‖v‖ < ((1 - η * lam 0) * samGamma lam η ρ 0 +
            (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ i) /
          ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i))) := by
    intro i hi
    have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
    rw [← mu_quad_iff_of_ne_zero hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hnv hi]
    have hvi_sq : 0 < (v i) ^ 2 := sq_pos_of_ne_zero (hv i)
    have hv0_sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero (hv 0)
    have h1μ_sq : 0 < (1 + samMu lam hd η) ^ 2 := by positivity
    rw [samGradStep_sq_apply ρ v hwi.ne', samGradStep_sq_apply ρ v hw0.ne']
    have hstep0_sq' : 0 < (1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 *
        ((v 0) ^ 2 / ‖v‖ ^ 2) := by
      rwa [← samGradStep_sq_apply ρ v hw0.ne']
    rw [div_lt_iff₀ hstep0_sq']
    have hmul_pos : 0 < (v i) ^ 2 / ‖v‖ ^ 2 := by positivity
    have hL :
        (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) =
          (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) := rfl
    have hR :
        (1 / (1 + samMu lam hd η) ^ 2) * ((v i) ^ 2 / (v 0) ^ 2) *
            ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2)) =
          ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 / (1 + samMu lam hd η) ^ 2) *
            ((v i) ^ 2 / ‖v‖ ^ 2) := by
      field_simp [hv 0, hnv.ne', h1μ_sq.ne']
    rw [hR, mul_lt_mul_iff_left₀ hmul_pos, lt_div_iff₀ h1μ_sq, gt_iff_lt, mul_pow]
    constructor <;> intro h <;> linarith
  rw [div_lt_iff₀ hb0, samMuThreshold_mul_samBeta_eq hd hlam_anti hlam_pos hρ hη_pos hη_lt hlam_lt]
  constructor
  · intro hall
    have hlast_ne : lastIdx d ≠ 0 := by
      intro h0
      have := congr_arg Fin.val h0
      dsimp [lastIdx] at this
      omega
    exact (hcoord_iff (lastIdx d) hlast_ne).mp (hall (lastIdx d) hlast_ne)
  · intro hlt i hi
    exact (hcoord_iff i hi).mpr
      (hlt.trans_le (mu_weighted_gamma_antitone hd hlam_anti hlam_pos hρ hη_pos hη_lt hlam_lt i))

/-- Forward non-strict contraction of `transverseSqSum (v_{t+1}) / v_{t+1,1}²` whenever `v_1 ≠ 0`
and `‖v‖ / β_1 < samMuThreshold lam hd η` (requiring no non-vanishing on transverse coordinates). -/
theorem samGradStep_ratio_le_of_norm_div_samBeta_lt [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v : EuclideanSpace ℝ (Fin d)} (hv0 : v 0 ≠ 0)
    (hnorm : ‖v‖ / samBeta lam η ρ 0 < samMuThreshold lam hd η) :
    samGradStep lam η ρ v 0 ≠ 0 ∧
      transverseSqSum (samGradStep lam η ρ v) / (samGradStep lam η ρ v 0) ^ 2 ≤
        (1 / (1 + samMu lam hd η) ^ 2) * (transverseSqSum v / (v 0) ^ 2) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hnorm' : ‖v‖ < samMuThreshold lam hd η * samBeta lam η ρ 0 := (div_lt_iff₀ hb0).mp hnorm
  have hlt_g0 : ‖v‖ < samGamma lam η ρ 0 :=
    hnorm'.trans (mu_weighted_gamma_lt_gamma0 hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt)
  have hstep0_ne : samGradStep lam η ρ v 0 ≠ 0 := by
    rw [samGradStep_apply_eq_gamma ρ v hw0.ne']
    exact mul_ne_zero (mul_ne_zero hw0.ne' (sub_ne_zero.mpr hlt_g0.ne)) (div_ne_zero hv0 hnv.ne')
  refine ⟨hstep0_ne, ?_⟩
  have hstep0_sq : 0 < (samGradStep lam η ρ v 0) ^ 2 := sq_pos_of_ne_zero hstep0_ne
  have hv0_sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
  have h1μ_sq : 0 < (1 + samMu lam hd η) ^ 2 := by positivity
  rw [transverseSqSum_eq_sum_ne_zero, transverseSqSum_eq_sum_ne_zero, Finset.sum_div,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_ne : i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
  have hlt_i :
      ‖v‖ < ((1 - η * lam 0) * samGamma lam η ρ 0 +
          (1 + samMu lam hd η) * (1 - η * lam i) * samGamma lam η ρ i) /
        ((1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam i)) := by
    rw [samMuThreshold_mul_samBeta_eq hd hlam_anti hlam_pos hρ hη_pos hη_lt hlam_lt] at hnorm'
    exact hnorm'.trans_le
      (mu_weighted_gamma_antitone hd hlam_anti hlam_pos hρ hη_pos hη_lt hlam_lt i)
  have hq := (mu_quad_iff_of_ne_zero hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hnv hi_ne).mpr
    hlt_i
  rw [samGradStep_sq_apply ρ v hwi.ne', samGradStep_sq_apply ρ v hw0.ne']
  have hden_pos :
      0 < (1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2) := by
    rwa [← samGradStep_sq_apply ρ v hw0.ne']
  rw [div_le_iff₀ hden_pos]
  have hR :
      1 / (1 + samMu lam hd η) ^ 2 * ((v i) ^ 2 / (v 0) ^ 2) *
          ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2)) =
        ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 / (1 + samMu lam hd η) ^ 2) *
          ((v i) ^ 2 / ‖v‖ ^ 2) := by
    field_simp [hv0_sq.ne', hnv.ne', h1μ_sq.ne']
  rw [hR]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ h1μ_sq]
  rw [gt_iff_lt, mul_pow] at hq
  linarith

/-- Bad-step ratio growth bound inside the absorbing ball `{v | ‖v‖ ≤ b}` (`paper.tex:1096-1107`):
`(∑_{i ≥ 2} v_{t+1,i}²) / v_{t+1,1}² ≤ (2 / (η λ_1))² (∑_{i ≥ 2} v_{t,i}²) / v_{t,1}²`. -/
theorem samGradStep_ratio_le_bad_of_norm_le_ball [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {v : EuclideanSpace ℝ (Fin d)}
    (hv_ball : ‖v‖ ≤ samBallRadius lam η ρ) (hv0 : v 0 ≠ 0) :
    samGradStep lam η ρ v 0 ≠ 0 ∧
      transverseSqSum (samGradStep lam η ρ v) / (samGradStep lam η ρ v 0) ^ 2 ≤
        (2 / (η * lam 0)) ^ 2 * (transverseSqSum v / (v 0) ^ 2) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hw0 := half_lt_one_sub_eta_lam hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hw0_pos : 0 < 1 - η * lam 0 := by linarith
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hb_eq := samBallRadius_eq_mul_samGamma ρ hw0_pos.ne'
  have hgap : η * lam 0 * samGamma lam η ρ 0 ≤ samGamma lam η ρ 0 - ‖v‖ := by linarith
  have hgap_pos : 0 < η * lam 0 * samGamma lam η ρ 0 := by
    have := hlam_pos 0; positivity
  have hlt_g0 : ‖v‖ < samGamma lam η ρ 0 := by linarith
  have hstep0_ne : samGradStep lam η ρ v 0 ≠ 0 := by
    rw [samGradStep_apply_eq_gamma ρ v hw0_pos.ne']
    exact mul_ne_zero (mul_ne_zero hw0_pos.ne' (sub_ne_zero.mpr hlt_g0.ne))
      (div_ne_zero hv0 hnv.ne')
  refine ⟨hstep0_ne, ?_⟩
  have hv0_sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
  have hden_pos :
      0 < (1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2) := by
    rw [← samGradStep_sq_apply ρ v hw0_pos.ne']
    exact sq_pos_of_ne_zero hstep0_ne
  have hden_lb :
      (1 / 2 * (η * lam 0 * samGamma lam η ρ 0)) ^ 2 ≤
        (1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 := by
    have h1 : (η * lam 0 * samGamma lam η ρ 0) ^ 2 ≤ (‖v‖ - samGamma lam η ρ 0) ^ 2 := by
      have : (‖v‖ - samGamma lam η ρ 0) ^ 2 = (samGamma lam η ρ 0 - ‖v‖) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ hgap_pos.le hgap 2
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ (1 - η * lam 0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hw0.le 2
    rw [mul_pow]
    exact mul_le_mul h2 h1 (sq_nonneg _) (sq_nonneg _)
  rw [transverseSqSum_eq_sum_ne_zero, transverseSqSum_eq_sum_ne_zero, Finset.sum_div,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
  have hwi_le_one : 1 - η * lam i ≤ 1 := by linarith [mul_pos hη_pos (hlam_pos i)]
  have hgi_nn := samGamma_nonneg hlam_anti (hlam_pos 0) hρ hη_pos hη_lt i
  have hgi_le := samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0)
    hρ hη_pos hη_lt (Fin.zero_le i)
  have hdiff_sq : (‖v‖ - samGamma lam η ρ i) ^ 2 ≤ (samGamma lam η ρ 0) ^ 2 := by
    have habs : |‖v‖ - samGamma lam η ρ i| ≤ samGamma lam η ρ 0 := by
      rw [abs_le]
      constructor <;> linarith [norm_nonneg v]
    have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at h
  have hnum_le :
      (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 ≤ (samGamma lam η ρ 0) ^ 2 := by
    have h1 : (1 - η * lam i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (‖v‖ - samGamma lam η ρ i)]
  rw [samGradStep_sq_apply ρ v hwi.ne', samGradStep_sq_apply ρ v hw0_pos.ne',
    div_le_iff₀ hden_pos]
  have hR :
      (2 / (η * lam 0)) ^ 2 * ((v i) ^ 2 / (v 0) ^ 2) *
          ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2)) =
        ((2 / (η * lam 0)) ^ 2 * ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2)) *
          ((v i) ^ 2 / ‖v‖ ^ 2) := by
    field_simp [hv0_sq.ne', hnv.ne']
  rw [hR]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hlb2 :
      (samGamma lam η ρ 0) ^ 2 ≤
        (2 / (η * lam 0)) ^ 2 * ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hden_lb (sq_nonneg (2 / (η * lam 0)))
    have heq : (2 / (η * lam 0)) ^ 2 * (1 / 2 * (η * lam 0 * samGamma lam η ρ 0)) ^ 2 =
        (samGamma lam η ρ 0) ^ 2 := by
      field_simp [hη_pos.ne', (hlam_pos 0).ne']
    linarith
  exact hnum_le.trans hlb2

/-- Counterexample showing Part 1 of Lemma `\label{l:p_one_bigger}` (`paper.tex:974-982`) fails
if a non-leading coordinate vanishes (`v_2 = 0`): for `d = 2`, `λ = (2, 1)`, `η = 1/10`, `ρ = 1`,
and `v = (1/2) β_1 e_1`, we have `v_1² > 0` and `‖v‖ / β_1 = 1/2 < samMuThreshold`, yet
`v_{t+1,2}² / v_{t+1,1}² = 0 = (1 + μ)^{-2} v_{t,2}² / v_{t,1}²`. -/
theorem not_p_one_bigger_iff_of_coord_zero_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧ 0 < ρ ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < (v 0) ^ 2 ∧
        ‖v‖ / samBeta lam η ρ 0 < samMuThreshold lam (by decide : 2 ≤ 2) η ∧
        ¬ (∀ i : Fin 2, i ≠ 0 →
            (samGradStep lam η ρ v i) ^ 2 / (samGradStep lam η ρ v 0) ^ 2 <
              (1 / (1 + samMu lam (by decide : 2 ≤ 2) η) ^ 2) * ((v i) ^ 2 / (v 0) ^ 2)) := by
  let lam : Fin 2 → ℝ := ![2, 1]
  let η : ℝ := 1 / 10
  let ρ : ℝ := 1
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 / 2 : ℝ) * samBeta lam η ρ 0)
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hpos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hlt : lam 1 < lam 0 := by simp [lam]
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  have hb0 : samBeta lam η ρ 0 = 2 / 9 := by
    rw [samBeta_def]; simp [lam, η, ρ]; norm_num
  have hv0_val : v 0 = 1 / 9 := by
    simp [v, EuclideanSpace.single, hb0]; norm_num
  have hv1_val : v 1 = 0 := by simp [v, EuclideanSpace.single]
  have hv_norm : ‖v‖ = 1 / 9 := by
    refine (sq_eq_sq₀ (norm_nonneg v) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [hv0_val, hv1_val]
  have hμ : samMu lam (by decide : 2 ≤ 2) η = 1 / 10 := by
    rw [samMu_def]; simp [lam, η]; norm_num
  refine ⟨lam, η, ρ, v, hanti, hlt, hpos, one_pos, by norm_num, hη_lt,
    by rw [hv0_val]; norm_num, ?_, ?_⟩
  · rw [hv_norm, hb0, samMuThreshold_def, hμ]
    simp [lam, η]; norm_num
  · intro h
    have h1 := h 1 (by decide)
    simp [hv1_val] at h1

/-- Strict lower bound `1 + (1 + μ) (λ_d / λ_1)² < samMuThreshold lam hd η`
(`paper.tex:1072-1076`). -/
theorem one_add_mul_sq_lt_samMuThreshold [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    1 + (1 + samMu lam hd η) * (lam ⟨d - 1, by omega⟩ / lam ⟨0, by omega⟩) ^ 2 <
      samMuThreshold lam hd η := by
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hμ_le := samMu_le_eta_lam_last lam hd η
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
  have hl : (⟨d - 1, by omega⟩ : Fin d) = lastIdx d := rfl
  have hden_eq :
      2 - η * lam ⟨0, by omega⟩ - (η * lam ⟨d - 1, by omega⟩ - samMu lam hd η) -
          η * lam ⟨d - 1, by omega⟩ * samMu lam hd η =
        (1 - η * lam 0) + (1 + samMu lam hd η) * (1 - η * lam (lastIdx d)) := by
    rw [h0, hl]; ring
  have hden_pos :
      0 < 2 - η * lam ⟨0, by omega⟩ - (η * lam ⟨d - 1, by omega⟩ - samMu lam hd η) -
        η * lam ⟨d - 1, by omega⟩ * samMu lam hd η := by
    rw [hden_eq]; positivity
  have hfrac_gt :
      1 < (2 - η * lam ⟨0, by omega⟩) /
        (2 - η * lam ⟨0, by omega⟩ - (η * lam ⟨d - 1, by omega⟩ - samMu lam hd η) -
          η * lam ⟨d - 1, by omega⟩ * samMu lam hd η) := by
    rw [one_lt_div hden_pos]
    have hprod : 0 < η * lam ⟨d - 1, by omega⟩ * samMu lam hd η :=
      mul_pos (mul_pos hη_pos (hlam_pos _)) hμ_pos
    linarith
  have hfac_pos :
      0 < 1 + (1 + samMu lam hd η) * (lam ⟨d - 1, by omega⟩ / lam ⟨0, by omega⟩) ^ 2 := by
    positivity
  rw [samMuThreshold_def]
  nlinarith

/-- Finiteness of post-`T₀` steps where `‖v_t‖ / β_1 ≥ samMuThreshold lam hd η` once `‖v_{T₀}‖ ≤ b`.
-/
theorem finite_bad_threshold_steps [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ) :
    {t : ℕ | T₀ ≤ t ∧
      samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0}.Finite := by
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  let ε := (1 + samMu lam hd η) * (lam ⟨d - 1, by omega⟩ / lam ⟨0, by omega⟩) ^ 2
  have hε_pos : 0 < ε := by
    have := hlam_pos ⟨d - 1, by omega⟩
    have := hlam_pos ⟨0, by omega⟩
    positivity
  have hsub :
      {t : ℕ | T₀ ≤ t ∧
          samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0} ⊆
        {t : ℕ | T₀ ≤ t ∧ (1 + ε) * samBeta lam η ρ 0 ≤ ‖samGradIter lam η ρ v₀ t‖} := by
    rintro t ⟨ht, hge⟩
    refine ⟨ht, ?_⟩
    have hlt := one_add_mul_sq_lt_samMuThreshold hd hlam_anti hlam_lt hlam_pos hη_pos hη_lt
    have h1 : 1 + ε ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0 := hlt.le.trans hge
    exact (le_div_iff₀ hb0).mp h1
  exact (finite_norm_ge_one_add_mul_samBeta hlam_anti hlam_pos hρ hη_pos hη_lt hε_pos hvT₀).subset
    hsub

/-- Part 2 of Lemma `\label{l:p_one_bigger}` (threshold form, `paper.tex:983-993, 1064-1088`):
the number of post-`T₀` steps with `‖v_t‖ / β_1 ≥ samMuThreshold lam hd η` is at most
`samBadStepBound lam η ρ`. -/
theorem ncard_bad_threshold_steps_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ) :
    ({t : ℕ | T₀ ≤ t ∧
        samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0}.ncard : ℝ) ≤
      samBadStepBound lam η ρ := by
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hbl := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos (lastIdx d))
  let ε := (1 + samMu lam hd η) * (lam ⟨d - 1, by omega⟩ / lam ⟨0, by omega⟩) ^ 2
  have hε_pos : 0 < ε := by
    have := hlam_pos ⟨d - 1, by omega⟩
    have := hlam_pos ⟨0, by omega⟩
    positivity
  have hsub :
      {t : ℕ | T₀ ≤ t ∧
          samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0} ⊆
        {t : ℕ | T₀ ≤ t ∧ (1 + ε) * samBeta lam η ρ 0 ≤ ‖samGradIter lam η ρ v₀ t‖} := by
    rintro t ⟨ht, hge⟩
    refine ⟨ht, ?_⟩
    have hlt := one_add_mul_sq_lt_samMuThreshold hd hlam_anti hlam_lt hlam_pos hη_pos hη_lt
    exact (le_div_iff₀ hb0).mp (hlt.le.trans hge)
  have hfin := finite_norm_ge_one_add_mul_samBeta hlam_anti hlam_pos hρ hη_pos hη_lt hε_pos hvT₀
  have hcard :
      ({t : ℕ | T₀ ≤ t ∧
          samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0}.ncard : ℝ) ≤
        ({t : ℕ | T₀ ≤ t ∧ (1 + ε) * samBeta lam η ρ 0 ≤ ‖samGradIter lam η ρ v₀ t‖}.ncard :
          ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hbrk := ncard_norm_ge_one_add_mul_samBeta_le hlam_anti hlam_pos hρ hη_pos hη_lt hε_pos hvT₀
  have hle_T1 :
      4 * samBeta lam η ρ 0 /
          (η * ε ^ 2 * lam 0 * samBeta lam η ρ (lastIdx d)) ≤
        samBadStepBound lam η ρ := by
    rw [samBadStepBound_def]
    have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
    have hl : (⟨d - 1, by omega⟩ : Fin d) = lastIdx d := rfl
    have hε_ge : (lam (lastIdx d) / lam 0) ^ 2 ≤ ε := by
      dsimp only [ε]
      rw [h0, hl]
      have hsq_nn : 0 ≤ (lam (lastIdx d) / lam 0) ^ 2 := sq_nonneg _
      nlinarith
    have hsq_pos : 0 < (lam (lastIdx d) / lam 0) ^ 2 :=
      sq_pos_of_pos (div_pos (hlam_pos (lastIdx d)) (hlam_pos 0))
    have hε2_ge : ((lam (lastIdx d) / lam 0) ^ 2) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ hsq_pos.le hε_ge 2
    have hden_pos : 0 < η * ((lam (lastIdx d) / lam 0) ^ 2) ^ 2 * lam 0 *
        samBeta lam η ρ (lastIdx d) := by
      have := hlam_pos 0
      positivity
    have hden_le :
        η * ((lam (lastIdx d) / lam 0) ^ 2) ^ 2 * lam 0 * samBeta lam η ρ (lastIdx d) ≤
          η * ε ^ 2 * lam 0 * samBeta lam η ρ (lastIdx d) := by
      have := hlam_pos 0
      gcongr
    refine (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans_eq ?_
    change 4 * samBeta lam η ρ 0 /
        (η * ((lam (lastIdx d) / lam 0) ^ 2) ^ 2 * lam 0 * samBeta lam η ρ (lastIdx d)) =
      4 * samBeta lam η ρ 0 * (lam 0) ^ 3 /
        (η * samBeta lam η ρ (lastIdx d) * (lam (lastIdx d)) ^ 4)
    field_simp [hη_pos.ne', (hlam_pos 0).ne', (hlam_pos (lastIdx d)).ne', hbl.ne']
  exact (hcard.trans hbrk.1).trans (hbrk.2.trans hle_T1)

/-- Part 2 of Lemma `\label{l:p_one_bigger}` (ratio-violation form, `paper.tex:983-993`): when all
coordinates are nonzero along `t ≥ T₀` and `‖v_{T₀}‖ ≤ b`, at most `samBadStepBound lam η ρ` steps
`t ≥ T₀` fail to contract every non-leading squared ratio by `(1 + μ)^{-2}`. -/
theorem ncard_bad_ratio_steps_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hv_nz : ∀ t ≥ T₀, ∀ i : Fin d, samGradIter lam η ρ v₀ t i ≠ 0) :
    ({t : ℕ | T₀ ≤ t ∧ ∃ i : Fin d, i ≠ 0 ∧
        (1 / (1 + samMu lam hd η) ^ 2) *
            ((samGradIter lam η ρ v₀ t i) ^ 2 / (samGradIter lam η ρ v₀ t 0) ^ 2) ≤
          (samGradIter lam η ρ v₀ (t + 1) i) ^ 2 / (samGradIter lam η ρ v₀ (t + 1) 0) ^ 2}.ncard :
        ℝ) ≤
      samBadStepBound lam η ρ := by
  have hsub :
      {t : ℕ | T₀ ≤ t ∧ ∃ i : Fin d, i ≠ 0 ∧
          (1 / (1 + samMu lam hd η) ^ 2) *
              ((samGradIter lam η ρ v₀ t i) ^ 2 / (samGradIter lam η ρ v₀ t 0) ^ 2) ≤
            (samGradIter lam η ρ v₀ (t + 1) i) ^ 2 / (samGradIter lam η ρ v₀ (t + 1) 0) ^ 2} ⊆
        {t : ℕ | T₀ ≤ t ∧
          samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0} := by
    rintro t ⟨ht, i, hi, hge⟩
    refine ⟨ht, ?_⟩
    by_contra hlt
    push Not at hlt
    have hball_t := norm_samGradIter_le_ball_of_le hlam_anti (fun j ↦ (hlam_pos j).le)
      (hlam_pos 0) hρ hη_pos hη_lt ht hvT₀
    have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
    have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
    have hb_lt_g0 : samBallRadius lam η ρ < samGamma lam η ρ 0 := by
      rw [samBallRadius_eq_mul_samGamma ρ hw0.ne']
      nlinarith [mul_pos hη_pos (hlam_pos 0)]
    have hng : ‖samGradIter lam η ρ v₀ t‖ ≠ samGamma lam η ρ 0 := (hball_t.trans_lt hb_lt_g0).ne
    have hall := (samGradStep_ratio_lt_iff_norm_div_samBeta_lt hd hlam_anti hlam_lt hlam_pos hρ
      hη_pos hη_lt (hv_nz t ht) hng).mpr hlt
    have hlt_i := hall i hi
    rw [← samGradIter_succ] at hlt_i
    linarith
  have hfin := finite_bad_threshold_steps hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hvT₀
  have hcard :
      ({t : ℕ | T₀ ≤ t ∧ ∃ i : Fin d, i ≠ 0 ∧
          (1 / (1 + samMu lam hd η) ^ 2) *
              ((samGradIter lam η ρ v₀ t i) ^ 2 / (samGradIter lam η ρ v₀ t 0) ^ 2) ≤
            (samGradIter lam η ρ v₀ (t + 1) i) ^ 2 /
              (samGradIter lam η ρ v₀ (t + 1) 0) ^ 2}.ncard : ℝ) ≤
        ({t : ℕ | T₀ ≤ t ∧
          samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ t‖ / samBeta lam η ρ 0}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hcard.trans
    (ncard_bad_threshold_steps_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hvT₀)

private lemma ratio_le_pow_good_bad [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0) :
    ∀ k : ℕ,
      let B := (Finset.Ico T₀ (T₀ + k)).filter fun s ↦
        samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0
      samGradIter lam η ρ v₀ (T₀ + k) 0 ≠ 0 ∧
        transverseSqSum (samGradIter lam η ρ v₀ (T₀ + k)) /
            (samGradIter lam η ρ v₀ (T₀ + k) 0) ^ 2 ≤
          (1 / (1 + samMu lam hd η) ^ 2) ^ (k - B.card) *
            ((2 / (η * lam 0)) ^ 2) ^ B.card *
            (transverseSqSum (samGradIter lam η ρ v₀ T₀) / (samGradIter lam η ρ v₀ T₀ 0) ^ 2) := by
  classical
  intro k
  induction k with
  | zero =>
    simp [hvT₀_0]
  | succ k ih =>
    rcases ih with ⟨hvk_ne, hratio_k⟩
    set B_k := (Finset.Ico T₀ (T₀ + k)).filter fun s ↦
      samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0
    set B_s := (Finset.Ico T₀ (T₀ + (k + 1))).filter fun s ↦
      samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0
    have hBk_le : B_k.card ≤ k := by
      have h1 : B_k.card ≤ (Finset.Ico T₀ (T₀ + k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simpa [Nat.card_Ico] using h1
    have hIco_eq : Finset.Ico T₀ (T₀ + (k + 1)) = insert (T₀ + k) (Finset.Ico T₀ (T₀ + k)) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : T₀ + k ∉ Finset.Ico T₀ (T₀ + k) := by simp
    have hball_k := norm_samGradIter_le_ball_of_le hlam_anti (fun j ↦ (hlam_pos j).le)
      (hlam_pos 0) hρ hη_pos hη_lt (Nat.le_add_right T₀ k) hvT₀
    have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
    rw [Nat.add_succ, samGradIter_succ]
    by_cases hbad : samMuThreshold lam hd η ≤
        ‖samGradIter lam η ρ v₀ (T₀ + k)‖ / samBeta lam η ρ 0
    · have hBs_card : B_s.card = B_k.card + 1 := by
        have : B_s = insert (T₀ + k) B_k := by
          simp only [B_s, B_k, hIco_eq, Finset.filter_insert, hbad, ↓reduceIte]
        rw [this, Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1)]
      have hsub_eq : k + 1 - B_s.card = k - B_k.card := by omega
      have hstep := samGradStep_ratio_le_bad_of_norm_le_ball hlam_anti hlam_pos hρ hη_pos hη_lt
        hball_k hvk_ne
      refine ⟨hstep.1, ?_⟩
      refine hstep.2.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hratio_k (sq_nonneg (2 / (η * lam 0)))
      refine hmul.trans_eq ?_
      rw [hsub_eq, hBs_card, pow_succ]
      ring
    · push Not at hbad
      have hBs_card : B_s.card = B_k.card := by
        have : B_s = B_k := by
          simp only [B_s, B_k, hIco_eq, Finset.filter_insert, not_le.mpr hbad, ↓reduceIte]
        rw [this]
      have hsub_eq : k + 1 - B_s.card = (k - B_k.card) + 1 := by omega
      have hstep := samGradStep_ratio_le_of_norm_div_samBeta_lt hd hlam_anti hlam_lt hlam_pos
        hρ hη_pos hη_lt hvk_ne hbad
      refine ⟨hstep.1, ?_⟩
      refine hstep.2.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hratio_k (by positivity :
        (0 : ℝ) ≤ 1 / (1 + samMu lam hd η) ^ 2)
      refine hmul.trans_eq ?_
      rw [hsub_eq, hBs_card, pow_succ]
      ring

/-- Part 3 of Lemma `\label{l:p_one_bigger}` (repaired with shifted step count `t - T₀` and valid
for all `t ≥ T₀`, `paper.tex:994-1000, 1090-1122`). -/
theorem samEnergyGap_le_of_ball_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0) {t : ℕ} (ht : T₀ ≤ t) :
    samGradIter lam η ρ v₀ t 0 ≠ 0 ∧
      transverseSqSum (samGradIter lam η ρ v₀ t) / (samGradIter lam η ρ v₀ t 0) ^ 2 ≤
        (1 / (1 + samMu lam hd η)) ^
            (2 * ((t - T₀ : ℕ) : ℝ) - 2 * samBadStepBound lam η ρ) *
          (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) *
          (transverseSqSum (samGradIter lam η ρ v₀ T₀) / (samGradIter lam η ρ v₀ T₀ 0) ^ 2) ∧
      samEnergyGap (samGradIter lam η ρ v₀ t) ≤
        (1 / 2 : ℝ) *
          ((1 / (1 + samMu lam hd η)) ^
              (2 * ((t - T₀ : ℕ) : ℝ) - 2 * samBadStepBound lam η ρ) *
            (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) *
            (transverseSqSum (samGradIter lam η ρ v₀ T₀) /
              (samGradIter lam η ρ v₀ T₀ 0) ^ 2)) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hk_sub : T₀ + k - T₀ = k := Nat.add_sub_cancel_left T₀ k
  rw [hk_sub]
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have h1μ_pos : 0 < 1 + samMu lam hd η := by linarith
  have hηl0_pos : 0 < η * lam 0 := mul_pos hη_pos (hlam_pos 0)
  have hηl0_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hstep := ratio_le_pow_good_bad hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hvT₀ hvT₀_0 k
  set B := (Finset.Ico T₀ (T₀ + k)).filter fun s ↦
    samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0
  have hB_le_k : B.card ≤ k := by
    have := Finset.card_le_card (Finset.filter_subset
      (fun s ↦ samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0)
      (Finset.Ico T₀ (T₀ + k)))
    simpa [Nat.card_Ico] using this
  have hB_le_T1 : (B.card : ℝ) ≤ samBadStepBound lam η ρ := by
    have hfin := finite_bad_threshold_steps hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hvT₀
    have hsub : (B : Set ℕ) ⊆ {s : ℕ | T₀ ≤ s ∧
        samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0} := by
      intro s hs
      have hmem := Finset.mem_filter.mp hs
      exact ⟨(Finset.mem_Ico.mp hmem.1).1, hmem.2⟩
    have hle_ncard : (B.card : ℝ) ≤ ({s : ℕ | T₀ ≤ s ∧
        samMuThreshold lam hd η ≤ ‖samGradIter lam η ρ v₀ s‖ / samBeta lam η ρ 0}.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset B]
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    exact hle_ncard.trans (ncard_bad_threshold_steps_le hd hlam_anti hlam_lt hlam_pos hρ
      hη_pos hη_lt hvT₀)
  have hfac_le :
      (1 / (1 + samMu lam hd η) ^ 2) ^ (k - B.card) * ((2 / (η * lam 0)) ^ 2) ^ B.card ≤
        (1 / (1 + samMu lam hd η)) ^ (2 * (k : ℝ) - 2 * samBadStepBound lam η ρ) *
          (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) := by
    have ha_pos : 0 < 1 / (1 + samMu lam hd η) := by positivity
    have hb_pos : 0 < 2 / (η * lam 0) := by positivity
    have hprod_ge_one : 1 ≤ (1 + samMu lam hd η) * (2 / (η * lam 0)) := by
      have h2 : 4 < 2 / (η * lam 0) := by
        rw [lt_div_iff₀ hηl0_pos]; linarith
      nlinarith
    have hL_eq :
        (1 / (1 + samMu lam hd η) ^ 2) ^ (k - B.card) * ((2 / (η * lam 0)) ^ 2) ^ B.card =
          (1 / (1 + samMu lam hd η)) ^ (2 * (k : ℝ)) *
            ((1 + samMu lam hd η) * (2 / (η * lam 0))) ^ (2 * (B.card : ℝ)) := by
      rw [show (1 / (1 + samMu lam hd η) ^ 2) = (1 / (1 + samMu lam hd η)) ^ 2 by
            rw [one_div, one_div, inv_pow],
        ← pow_mul, ← pow_mul, ← Real.rpow_natCast (1 / (1 + samMu lam hd η)),
        ← Real.rpow_natCast (2 / (η * lam 0)), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub hB_le_k, mul_sub, Real.rpow_sub ha_pos, div_eq_mul_inv,
        ← Real.inv_rpow ha_pos.le, one_div, inv_inv, mul_assoc,
        ← Real.mul_rpow h1μ_pos.le hb_pos.le]
    have hR_eq :
        (1 / (1 + samMu lam hd η)) ^ (2 * (k : ℝ) - 2 * samBadStepBound lam η ρ) *
            (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) =
          (1 / (1 + samMu lam hd η)) ^ (2 * (k : ℝ)) *
            ((1 + samMu lam hd η) * (2 / (η * lam 0))) ^ (2 * samBadStepBound lam η ρ) := by
      rw [Real.rpow_sub ha_pos, div_eq_mul_inv, ← Real.inv_rpow ha_pos.le, one_div, inv_inv,
        mul_assoc, ← Real.mul_rpow h1μ_pos.le hb_pos.le]
    rw [hL_eq, hR_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha_pos.le _)
    exact Real.rpow_le_rpow_of_exponent_le hprod_ge_one (by linarith)
  have hratio_bnd :
      transverseSqSum (samGradIter lam η ρ v₀ (T₀ + k)) /
          (samGradIter lam η ρ v₀ (T₀ + k) 0) ^ 2 ≤
        (1 / (1 + samMu lam hd η)) ^ (2 * (k : ℝ) - 2 * samBadStepBound lam η ρ) *
          (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) *
          (transverseSqSum (samGradIter lam η ρ v₀ T₀) / (samGradIter lam η ρ v₀ T₀ 0) ^ 2) :=
    hstep.2.trans (mul_le_mul_of_nonneg_right hfac_le
      (div_nonneg (transverseSqSum_nonneg _) (sq_nonneg _)))
  refine ⟨hstep.1, hratio_bnd, ?_⟩
  exact (samEnergyGap_le_half_ratio hstep.1).trans
    (mul_le_mul_of_nonneg_left hratio_bnd (by norm_num))

private lemma half_mul_le_log_one_add {μ : ℝ} (hμ_nn : 0 ≤ μ) (hμ_le : μ ≤ 1) :
    μ / 2 ≤ Real.log (1 + μ) := by
  have h1μ : 0 < 1 + μ := by linarith
  rw [Real.le_log_iff_exp_le h1μ]
  have hneg : 1 - μ / 2 ≤ Real.exp (-(μ / 2)) := by
    linarith [Real.add_one_le_exp (-(μ / 2))]
  have hpos : 0 < 1 - μ / 2 := by linarith
  have hexp_le : Real.exp (μ / 2) ≤ (1 - μ / 2)⁻¹ := by
    rw [show Real.exp (μ / 2) = (Real.exp (-(μ / 2)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ hpos hneg
  refine hexp_le.trans ?_
  rw [inv_le_iff_one_le_mul₀' hpos]
  nlinarith

/-- Part 4 of Lemma `\label{l:p_one_bigger}` (repaired with shifted step count `t - T₀` and
constant `4` in `samBadStepBound`, `paper.tex:1002-1017, 1122-1138`): for all `0 < ε` and
all `t ≥ T₀` exceeding the logarithmic threshold, `samEnergyGap (v_t) ≤ ε`. -/
theorem samEnergyGap_le_eps_of_ge [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0) (hε_pos : 0 < ε) {t : ℕ}
    (ht : T₀ ≤ t)
    (ht_ge :
      (2 / samMu lam hd η) *
          (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
            (1 / 2 : ℝ) *
              Real.log (transverseSqSum (samGradIter lam η ρ v₀ T₀) /
                (2 * ε * (samGradIter lam η ρ v₀ T₀ 0) ^ 2))) ≤
        ((t - T₀ : ℕ) : ℝ)) :
    samEnergyGap (samGradIter lam η ρ v₀ t) ≤ ε := by
  have hbnd := samEnergyGap_le_of_ball_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hvT₀ hvT₀_0 ht
  set Q₀ := transverseSqSum (samGradIter lam η ρ v₀ T₀) / (samGradIter lam η ρ v₀ T₀ 0) ^ 2
  rcases eq_or_lt_of_le (div_nonneg (transverseSqSum_nonneg (samGradIter lam η ρ v₀ T₀))
      (sq_nonneg (samGradIter lam η ρ v₀ T₀ 0))) with hQ0 | hQ0_pos
  · have hQ0' : Q₀ = 0 := hQ0.symm
    have hgap0 : samEnergyGap (samGradIter lam η ρ v₀ t) ≤ 0 := by
      have := hbnd.2.2
      change samEnergyGap (samGradIter lam η ρ v₀ t) ≤
        (1 / 2 : ℝ) * (_ * _ * Q₀) at this
      rw [hQ0', mul_zero, mul_zero] at this
      exact this
    linarith
  · have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
    have hμ_half := samMu_le_half hd hlam_anti (hlam_pos 0) hη_pos hη_lt
    have h1μ_pos : 0 < 1 + samMu lam hd η := by linarith
    have hηl0_pos : 0 < η * lam 0 := mul_pos hη_pos (hlam_pos 0)
    have hT1_pos := samBadStepBound_pos hlam_anti hlam_pos hρ hη_pos hη_lt
    have hlog_lb : samMu lam hd η / 2 ≤ Real.log (1 + samMu lam hd η) :=
      half_mul_le_log_one_add hμ_pos.le (by linarith)
    have hlog_pos : 0 < Real.log (1 + samMu lam hd η) := by linarith
    have hmul_le : (1 + samMu lam hd η) * (2 / (η * lam 0)) ≤ 4 / (η * lam 0) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hηl0_pos]
      linarith
    have hlog_base :
        Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) ≤ Real.log (4 / (η * lam 0)) :=
      Real.log_le_log (by positivity) hmul_le
    have harg_eq :
        transverseSqSum (samGradIter lam η ρ v₀ T₀) /
            (2 * ε * (samGradIter lam η ρ v₀ T₀ 0) ^ 2) =
          Q₀ / (2 * ε) := by
      dsimp only [Q₀]; ring
    rw [harg_eq] at ht_ge
    have hstep_ineq :
        samBadStepBound lam η ρ * Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) +
            (1 / 2 : ℝ) * Real.log (Q₀ / (2 * ε)) ≤
          ((t - T₀ : ℕ) : ℝ) * Real.log (1 + samMu lam hd η) := by
      have h1 :
          samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
              (1 / 2 : ℝ) * Real.log (Q₀ / (2 * ε)) ≤
            ((t - T₀ : ℕ) : ℝ) * (samMu lam hd η / 2) := by
        have hmul := mul_le_mul_of_nonneg_left ht_ge (show 0 ≤ samMu lam hd η / 2 by positivity)
        have hsimp : samMu lam hd η / 2 * (2 / samMu lam hd η) = 1 := by
          field_simp [hμ_pos.ne']
        rw [← mul_assoc, hsimp, one_mul] at hmul
        linarith
      have h2 :
          ((t - T₀ : ℕ) : ℝ) * (samMu lam hd η / 2) ≤
            ((t - T₀ : ℕ) : ℝ) * Real.log (1 + samMu lam hd η) :=
        mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _)
      have h3 :
          samBadStepBound lam η ρ * Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) ≤
            samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) :=
        mul_le_mul_of_nonneg_left hlog_base hT1_pos.le
      linarith
    have ha_pos : 0 < 1 / (1 + samMu lam hd η) := by positivity
    have hb_pos : 0 < 2 / (η * lam 0) := by positivity
    have hrhs_eq :
        (1 / 2 : ℝ) *
            ((1 / (1 + samMu lam hd η)) ^
                (2 * ((t - T₀ : ℕ) : ℝ) - 2 * samBadStepBound lam η ρ) *
              (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) * Q₀) =
          ε * Real.exp (2 * (samBadStepBound lam η ρ *
                Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) +
              (1 / 2 : ℝ) * Real.log (Q₀ / (2 * ε)) -
              ((t - T₀ : ℕ) : ℝ) * Real.log (1 + samMu lam hd η))) := by
      have hpow1 :
          (1 / (1 + samMu lam hd η)) ^
                (2 * ((t - T₀ : ℕ) : ℝ) - 2 * samBadStepBound lam η ρ) *
              (2 / (η * lam 0)) ^ (2 * samBadStepBound lam η ρ) =
            (1 / (1 + samMu lam hd η)) ^ (2 * ((t - T₀ : ℕ) : ℝ)) *
              ((1 + samMu lam hd η) * (2 / (η * lam 0))) ^ (2 * samBadStepBound lam η ρ) := by
        rw [Real.rpow_sub ha_pos, div_eq_mul_inv, ← Real.inv_rpow ha_pos.le, one_div, inv_inv,
          mul_assoc, ← Real.mul_rpow h1μ_pos.le hb_pos.le]
      rw [hpow1, Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos (mul_pos h1μ_pos hb_pos),
        Real.log_div one_ne_zero h1μ_pos.ne', Real.log_one, zero_sub]
      have hQ0_pos' : 0 < Q₀ := hQ0_pos
      have hQ0_exp : (1 / 2 : ℝ) * Q₀ = ε * Real.exp (Real.log (Q₀ / (2 * ε))) := by
        rw [Real.exp_log (div_pos hQ0_pos' (by positivity))]
        field_simp [hε_pos.ne']
      calc
        (1 / 2 : ℝ) *
            (Real.exp (-Real.log (1 + samMu lam hd η) * (2 * ((t - T₀ : ℕ) : ℝ))) *
              Real.exp (Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) *
                (2 * samBadStepBound lam η ρ)) * Q₀)
            = ((1 / 2 : ℝ) * Q₀) *
                (Real.exp (-Real.log (1 + samMu lam hd η) * (2 * ((t - T₀ : ℕ) : ℝ))) *
                  Real.exp (Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) *
                    (2 * samBadStepBound lam η ρ))) := by ring
        _ = ε * (Real.exp (Real.log (Q₀ / (2 * ε))) *
              (Real.exp (-Real.log (1 + samMu lam hd η) * (2 * ((t - T₀ : ℕ) : ℝ))) *
                Real.exp (Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) *
                  (2 * samBadStepBound lam η ρ)))) := by rw [hQ0_exp]; ring
        _ = ε * Real.exp (2 * (samBadStepBound lam η ρ *
              Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) +
            (1 / 2 : ℝ) * Real.log (Q₀ / (2 * ε)) -
            ((t - T₀ : ℕ) : ℝ) * Real.log (1 + samMu lam hd η))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    have hexp_le_one :
        Real.exp (2 * (samBadStepBound lam η ρ *
              Real.log ((1 + samMu lam hd η) * (2 / (η * lam 0))) +
            (1 / 2 : ℝ) * Real.log (Q₀ / (2 * ε)) -
            ((t - T₀ : ℕ) : ℝ) * Real.log (1 + samMu lam hd η))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    refine hbnd.2.2.trans ?_
    change (1 / 2 : ℝ) * (_ * _ * Q₀) ≤ ε
    rw [hrhs_eq]
    nlinarith

end RatioContraction

end Papers.arxiv_2210_01513
