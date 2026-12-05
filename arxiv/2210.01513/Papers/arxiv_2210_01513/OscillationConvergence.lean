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

public import Papers.arxiv_2210_01513.AvoidingSaddles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence to the Period-2 Oscillation for Quadratic SAM

This module formalizes the second part of Subsection 3.4 (`paper.tex:1140-1434`) of Bartlett,
Long, and Bousquet (`arXiv:2210.01513v2`), covering `\label{l:v_one_closer}` through
`\label{l:v_close_implies_w_close}` together with three counterexamples documenting source
discrepancies discovered during formalization. All proofs rely only on standard Lean axioms.

## Main declarations

* Lemma `\label{l:v_one_closer}` (`paper.tex:1146-1259`):
  `Papers.«arxiv-2210.01513».samGradStep_zero_sub_neg_sign_samBeta`,
  `Papers.«arxiv-2210.01513».v_one_closer_neg_sign_counterexample`,
  `Papers.«arxiv-2210.01513».samLeadSign_samGradStep_of_norm_le_ball`,
  `Papers.«arxiv-2210.01513».samLeadSign_samGradIter_eq_pow`,
  `Papers.«arxiv-2210.01513».abs_samGradIter_zero_sub_alt_le`.
* Lemma `\label{l:v_one_close_and_p_one_close}` (`paper.tex:1262-1346`):
  `Papers.«arxiv-2210.01513».samLeadConvTime`,
  `Papers.«arxiv-2210.01513».samLeadConvStep`,
  `Papers.«arxiv-2210.01513».abs_samGradIter_zero_and_energyGap_le`,
  `Papers.«arxiv-2210.01513».lead_conv_missing_posPart_counterexample`.
* Lemma `\label{l:v_one_and_pone_close_implies_vector_close}` (`paper.tex:1348-1383`):
  `Papers.«arxiv-2210.01513».norm_sub_single_samBeta_le`,
  `Papers.«arxiv-2210.01513».v_one_and_pone_close_eps_one_counterexample`.
* Lemma `\label{l:vector_v_close}` (`paper.tex:1386-1413`):
  `Papers.«arxiv-2210.01513».samVecConvTime`,
  `Papers.«arxiv-2210.01513».samVecConvStep`,
  `Papers.«arxiv-2210.01513».samVecConvTime_eq`,
  `Papers.«arxiv-2210.01513».norm_samGradIter_sub_alt_le`,
  `Papers.«arxiv-2210.01513».norm_samGradIter_sub_alt_T₀_le`.
* Lemma `\label{l:v_close_implies_w_close}` (`paper.tex:1417-1433`):
  `Papers.«arxiv-2210.01513».norm_sub_single_samBeta_div_le`,
  `Papers.«arxiv-2210.01513».samBeta_div_lam_eq`,
  `Papers.«arxiv-2210.01513».norm_samIter_sub_single_samBeta_div_le`.

## Formalization notes

* Lemma `\label{l:v_one_closer}` (`paper.tex:1150-1152`): the displayed equality carries a
  spurious leading minus sign (`v_one_closer_neg_sign_counterexample`); the true identity has
  coefficient `+(1 - η λ_1)` (`samGradStep_zero_sub_neg_sign_samBeta`). In addition, sign
  alternation inside the absorbing ball requires no smallness assumption on `δ_t`.
* Lemma `\label{l:v_one_close_and_p_one_close}` (`paper.tex:1272-1285`): omitting the positive
  part `[·]_+` on the first term of `T_2` allows `T_2 < 0` when the initial transverse energy is
  very small (`lead_conv_missing_posPart_counterexample`), and the step threshold must be shifted
  by `T_0` and rounded up (`samLeadConvStep`).
* Lemma `\label{l:v_one_and_pone_close_implies_vector_close}` (`paper.tex:1350-1357`): the bound
  fails at `ε = 1` (`v_one_and_pone_close_eps_one_counterexample`) because `1 / (1 - ε²)² - 1`
  blows up as `ε → 1`; it holds for all `0 < ε` with `ε² ≤ 1 / 3` (`norm_sub_single_samBeta_le`).
-/

public section

namespace Papers.arxiv_2210_01513

/-! ### Leading-Coordinate Contraction and Sign Alternation -/

section LeadCoordinateContraction

variable {d : ℕ}

private lemma real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma real_sign_mul_of_neg {c : ℝ} (hc : c < 0) (x : ℝ) :
    Real.sign (c * x) = -Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_pos (mul_pos_of_neg_of_neg hc hx)]; ring
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_neg (mul_neg_of_neg_of_pos hc hx)]

private lemma abs_real_sign_eq_one {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

/-- Exact one-step identity for the leading coordinate around the alternating fixed point
`-s_t β_1`, with the repaired leading sign `+(1 - η λ_1)`. -/
theorem samGradStep_zero_sub_neg_sign_samBeta [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (h1 : 1 - η * lam 0 ≠ 0)
    (h2 : 2 - η * lam 0 ≠ 0) :
    samGradStep lam η ρ v 0 - (-samLeadSign v * samBeta lam η ρ 0) =
      (1 - η * lam 0) * (v 0 - samLeadSign v * samBeta lam η ρ 0 +
        samLeadSign v * samGamma lam η ρ 0 * samEnergyGap v) := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [samGradStep_apply_eq_gamma ρ v h1, samLeadSign_def, samEnergyGap_def]
  have hsign : Real.sign (v 0) * |v 0| = v 0 := real_sign_mul_abs (v 0)
  have hgb : (1 - η * lam 0) * samGamma lam η ρ 0 = (2 - η * lam 0) * samBeta lam η ρ 0 := by
    rw [← samBallRadius_eq_mul_samGamma ρ h1, ← samBallRadius_eq_mul_samBeta ρ h2]
  have hmul :
      (1 - η * lam 0) * (‖v‖ - samGamma lam η ρ 0) * (v 0 / ‖v‖) =
        (1 - η * lam 0) * v 0 -
          (1 - η * lam 0) * samGamma lam η ρ 0 * (Real.sign (v 0) * (|v 0| / ‖v‖)) := by
    calc
      (1 - η * lam 0) * (‖v‖ - samGamma lam η ρ 0) * (v 0 / ‖v‖)
          = (1 - η * lam 0) * (‖v‖ * (v 0 / ‖v‖)) -
              (1 - η * lam 0) * samGamma lam η ρ 0 * (v 0 / ‖v‖) := by ring
      _ = (1 - η * lam 0) * v 0 -
            (1 - η * lam 0) * samGamma lam η ρ 0 * (Real.sign (v 0) * |v 0| / ‖v‖) := by
          rw [mul_div_cancel₀ _ hnv, hsign]
      _ = (1 - η * lam 0) * v 0 -
            (1 - η * lam 0) * samGamma lam η ρ 0 * (Real.sign (v 0) * (|v 0| / ‖v‖)) := by ring
  rw [hmul]
  have hsub :
      (1 - η * lam 0) * samGamma lam η ρ 0 * (Real.sign (v 0) * (|v 0| / ‖v‖)) =
        (2 - η * lam 0) * samBeta lam η ρ 0 * Real.sign (v 0) -
          (1 - η * lam 0) * samGamma lam η ρ 0 * Real.sign (v 0) * (1 - |v 0| / ‖v‖) := by
    calc
      (1 - η * lam 0) * samGamma lam η ρ 0 * (Real.sign (v 0) * (|v 0| / ‖v‖))
          = (1 - η * lam 0) * samGamma lam η ρ 0 * Real.sign (v 0) -
              (1 - η * lam 0) * samGamma lam η ρ 0 * Real.sign (v 0) * (1 - |v 0| / ‖v‖) := by
            ring
      _ = (2 - η * lam 0) * samBeta lam η ρ 0 * Real.sign (v 0) -
            (1 - η * lam 0) * samGamma lam η ρ 0 * Real.sign (v 0) * (1 - |v 0| / ‖v‖) := by
            rw [hgb]
  rw [hsub]
  ring

/-- Counterexample showing that the literal leading minus sign
`-(1 - η λ_1) (v_1 - s β_1 + s γ_1 δ)` is false under all standing assumptions. -/
theorem v_one_closer_neg_sign_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧ 0 < ρ ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ samBallRadius lam η ρ ∧
        samGradStep lam η ρ v 0 - (-samLeadSign v * samBeta lam η ρ 0) ≠
          -(1 - η * lam 0) * (v 0 - samLeadSign v * samBeta lam η ρ 0 +
            samLeadSign v * samGamma lam η ρ 0 * samEnergyGap v) := by
  let lam : Fin 2 → ℝ := ![2, 1]
  let η : ℝ := 1 / 8
  let ρ : ℝ := 1
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (samBallRadius lam η ρ)
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hpos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hlt : lam 1 < lam 0 := by simp [lam]
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  have hb : samBallRadius lam η ρ = 1 / 2 := by
    rw [samBallRadius_def]; simp [lam, η, ρ]; norm_num
  have hβ : samBeta lam η ρ 0 = 2 / 7 := by
    rw [samBeta_def]; simp [lam, η, ρ]; norm_num
  have hγ : samGamma lam η ρ 0 = 2 / 3 := by
    rw [samGamma_def]; simp [lam, η, ρ]; norm_num
  have hv0 : v 0 = 1 / 2 := by simp [v, EuclideanSpace.single, hb]
  have hv1 : v 1 = 0 := by simp [v, EuclideanSpace.single]
  have hnv : ‖v‖ = 1 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg v) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [hv0, hv1]
  have hs : samLeadSign v = 1 := by
    rw [samLeadSign_def, hv0, Real.sign_of_pos (by norm_num)]
  have hδ : samEnergyGap v = 0 := by
    rw [samEnergyGap_def, hv0, hnv]; norm_num
  have hstep0 : samGradStep lam η ρ v 0 = -1 / 8 := by
    rw [samGradStep_apply, hv0, hnv]; simp [lam, η, ρ]; norm_num
  refine ⟨lam, η, ρ, v, hanti, hlt, hpos, one_pos, by norm_num, hη_lt,
    by rw [hnv]; norm_num, by rw [hnv, hb], ?_⟩
  rw [hstep0, hs, hβ, hγ, hδ, hv0]
  simp [lam, η]
  norm_num

/-- Inside the absorbing ball `{v | 0 < ‖v‖ ≤ b}`, every single SAM gradient step negates the
leading-coordinate sign `s_t = sign(v_{t,1})`. -/
theorem samLeadSign_samGradStep_of_norm_le_ball [NeZero d] {lam : Fin d → ℝ}
    (hlam0 : 0 < lam 0) {η ρ : ℝ} (hη_pos : 0 < η) {v : EuclideanSpace ℝ (Fin d)}
    (hv_ne : v ≠ 0) (hv_le : ‖v‖ ≤ samBallRadius lam η ρ) :
    samLeadSign (samGradStep lam η ρ v) = -samLeadSign v := by
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hdiv : 1 ≤ samBallRadius lam η ρ / ‖v‖ := (one_le_div hnv_pos).mpr hv_le
  have hfac_neg : 1 - η * lam 0 - samBallRadius lam η ρ / ‖v‖ < 0 := by
    have hηl : 0 < η * lam 0 := mul_pos hη_pos hlam0
    linarith
  rw [samLeadSign_def, samLeadSign_def, samGradStep_apply, ← samBallRadius_def]
  exact real_sign_mul_of_neg hfac_neg (v 0)

/-- Iterated sign alternation inside the absorbing ball: if `‖v_T‖ ≤ b` and `v_{T,1} ≠ 0`, then
for all `t ≥ T`, `v_{t,1} ≠ 0`, `‖v_t‖ ≤ b`, and `s_t = (-1)^{t - T} s_T`. -/
theorem samLeadSign_samGradIter_eq_pow [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hvT : ‖samGradIter lam η ρ v₀ T‖ ≤ samBallRadius lam η ρ)
    (hvT0 : samGradIter lam η ρ v₀ T 0 ≠ 0) {t : ℕ} (ht : T ≤ t) :
    samGradIter lam η ρ v₀ t 0 ≠ 0 ∧
      ‖samGradIter lam η ρ v₀ t‖ ≤ samBallRadius lam η ρ ∧
      samLeadSign (samGradIter lam η ρ v₀ t) =
        (-1 : ℝ) ^ (t - T) * samLeadSign (samGradIter lam η ρ v₀ T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero =>
    simpa using ⟨hvT0, hvT⟩
  | succ k ih =>
    rcases ih with ⟨hvk0, hvk_ball, hvk_sign⟩
    have hvk_ne : samGradIter lam η ρ v₀ (T + k) ≠ 0 := by
      intro h
      exact hvk0 (by simp [h])
    have hnv_pos : 0 < ‖samGradIter lam η ρ v₀ (T + k)‖ := norm_pos_iff.mpr hvk_ne
    have hdiv : 1 ≤ samBallRadius lam η ρ / ‖samGradIter lam η ρ v₀ (T + k)‖ :=
      (one_le_div hnv_pos).mpr hvk_ball
    have hfac_neg :
        1 - η * lam 0 - samBallRadius lam η ρ / ‖samGradIter lam η ρ v₀ (T + k)‖ < 0 := by
      have hηl : 0 < η * lam 0 := mul_pos hη_pos (hlam_pos 0)
      linarith
    rw [Nat.add_succ, samGradIter_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [samGradStep_apply, ← samBallRadius_def]
      exact mul_ne_zero hfac_neg.ne hvk0
    · exact norm_samGradStep_le_ball hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0)
        hρ hη_pos hη_lt hvk_ball
    · rw [samLeadSign_samGradStep_of_norm_le_ball (hlam_pos 0) hη_pos hvk_ne hvk_ball, hvk_sign]
      have hsub1 : T + k - T = k := Nat.add_sub_cancel_left T k
      have hsub2 : T + k + 1 - T = k + 1 := by omega
      rw [hsub1, hsub2, pow_succ]
      ring

private lemma samGradIter_zero_eq_zero_of_eq_zero [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hvT0 : samGradIter lam η ρ v₀ T 0 = 0)
    {t : ℕ} (ht : T ≤ t) :
    samGradIter lam η ρ v₀ t 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simpa using hvT0
  | succ k ih =>
    rw [Nat.add_succ, samGradIter_succ, samGradStep_apply, ih, mul_zero]

/-- One-step contraction inequality for the distance of `v_{t,1}` from the alternating period-2
trajectory `(-1)^{t - T} s_T β_1` inside the absorbing ball `{v | ‖v‖ ≤ b}`. Holds without
requiring any smallness assumption on `δ_t` or `v_T ≠ 0`. -/
theorem abs_samGradIter_zero_sub_alt_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hvT : ‖samGradIter lam η ρ v₀ T‖ ≤ samBallRadius lam η ρ) {t : ℕ} (ht : T ≤ t) :
    |samGradIter lam η ρ v₀ (t + 1) 0 -
        (-1 : ℝ) ^ (t + 1 - T) * samLeadSign (samGradIter lam η ρ v₀ T) *
          samBeta lam η ρ 0| ≤
      (1 - η * lam 0) *
        (|samGradIter lam η ρ v₀ t 0 -
            (-1 : ℝ) ^ (t - T) * samLeadSign (samGradIter lam η ρ v₀ T) *
              samBeta lam η ρ 0| +
          samGamma lam η ρ 0 * samEnergyGap (samGradIter lam η ρ v₀ t)) := by
  have h1_pos : 0 < 1 - η * lam 0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have h2_pos : 0 < 2 - η * lam 0 := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hγ_nn : 0 ≤ samGamma lam η ρ 0 :=
    samGamma_nonneg hlam_anti (hlam_pos 0) hρ hη_pos hη_lt 0
  have hδ_nn : 0 ≤ samEnergyGap (samGradIter lam η ρ v₀ t) := samEnergyGap_nonneg _
  by_cases hvT0 : samGradIter lam η ρ v₀ T 0 = 0
  · have hvt0 : samGradIter lam η ρ v₀ t 0 = 0 :=
      samGradIter_zero_eq_zero_of_eq_zero lam η ρ v₀ hvT0 ht
    have hvt1 : samGradIter lam η ρ v₀ (t + 1) 0 = 0 :=
      samGradIter_zero_eq_zero_of_eq_zero lam η ρ v₀ hvT0 (by omega)
    have hsT : samLeadSign (samGradIter lam η ρ v₀ T) = 0 := by
      rw [samLeadSign_def, hvT0, Real.sign_zero]
    rw [hvt1, hvt0, hsT]
    simp only [mul_zero, zero_mul, sub_zero, abs_zero, zero_add]
    exact mul_nonneg h1_pos.le (mul_nonneg hγ_nn hδ_nn)
  · have hsign := samLeadSign_samGradIter_eq_pow hlam_anti hlam_pos hρ hη_pos hη_lt hvT hvT0 ht
    have hvt_ne : samGradIter lam η ρ v₀ t ≠ 0 := by
      intro h
      exact hsign.1 (by simp [h])
    have hpow_succ : t + 1 - T = (t - T) + 1 := by omega
    have hneg_s :
        (-1 : ℝ) ^ (t + 1 - T) * samLeadSign (samGradIter lam η ρ v₀ T) =
          -samLeadSign (samGradIter lam η ρ v₀ t) := by
      rw [hpow_succ, pow_succ, hsign.2.2]
      ring
    rw [samGradIter_succ, hneg_s, ← hsign.2.2,
      samGradStep_zero_sub_neg_sign_samBeta lam η ρ hvt_ne h1_pos.ne' h2_pos.ne',
      abs_mul, abs_of_pos h1_pos]
    refine mul_le_mul_of_nonneg_left ?_ h1_pos.le
    refine (abs_add_le _ _).trans ?_
    have habs_s : |samLeadSign (samGradIter lam η ρ v₀ t)| = 1 := by
      rw [samLeadSign_def]
      exact abs_real_sign_eq_one hsign.1
    rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_nonneg hγ_nn, abs_of_nonneg hδ_nn]

end LeadCoordinateContraction

/-! ### Leading-Coordinate and Energy-Gap Convergence Rate -/

section LeadCoordinateConvergence

variable {d : ℕ}

/-- Real-valued convergence-time expression for the leading coordinate and transverse energy
defect, with `[·]_+` ensuring nonnegativity of the transverse-alignment phase. -/
noncomputable def samLeadConvTime [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (vT₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / samMu lam hd η) *
    posPart (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
      (1 / 2 : ℝ) * Real.log (transverseSqSum vT₀ / (2 * ε ^ 2 * (vT₀ 0) ^ 2))) +
    (6 / (η * lam 0)) * Real.log (1 / ε)

/-- Definitional expansion of `samLeadConvTime`. -/
theorem samLeadConvTime_def [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (vT₀ : EuclideanSpace ℝ (Fin d)) :
    samLeadConvTime lam hd η ρ ε vT₀ =
      (2 / samMu lam hd η) *
        posPart (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
          (1 / 2 : ℝ) * Real.log (transverseSqSum vT₀ / (2 * ε ^ 2 * (vT₀ 0) ^ 2))) +
        (6 / (η * lam 0)) * Real.log (1 / ε) := by
  rw [samLeadConvTime]

/-- Integer iteration threshold `T_0 + ⌈samLeadConvTime …⌉` after entering the absorbing ball
at step `T_0`. -/
noncomputable def samLeadConvStep [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (T₀ : ℕ) : ℕ :=
  T₀ + Nat.ceil (samLeadConvTime lam hd η ρ ε (samGradIter lam η ρ v₀ T₀))

/-- Definitional expansion of `samLeadConvStep`. -/
theorem samLeadConvStep_def [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (T₀ : ℕ) :
    samLeadConvStep lam hd η ρ ε v₀ T₀ =
      T₀ + Nat.ceil (samLeadConvTime lam hd η ρ ε (samGradIter lam η ρ v₀ T₀)) := by
  rw [samLeadConvStep]

private lemma contracted_seq_le_max {e : ℕ → ℝ} {c ε b : ℝ} (hc_nn : 0 ≤ c) (hc_le : c ≤ 1)
    (hε_nn : 0 ≤ ε) (h0 : e 0 ≤ b) (hstep : ∀ k, e (k + 1) ≤ (1 - c) * e k + (c / 2) * ε) :
    ∀ k, e k ≤ max ε ((1 - c / 2) ^ k * b) := by
  intro k
  induction k with
  | zero => simpa using le_max_of_le_right h0
  | succ k ih =>
    rcases le_or_gt (e k) ε with hle | hgt
    · have h1 : e (k + 1) ≤ (1 - c / 2) * ε := by
        linarith [hstep k, mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 - c)]
      exact h1.trans ((by nlinarith : (1 - c / 2) * ε ≤ ε).trans (le_max_left _ _))
    · have he_le : e k ≤ (1 - c / 2) ^ k * b := by
        rcases max_cases ε ((1 - c / 2) ^ k * b) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · linarith
        · rwa [hmax] at ih
      have h1 : e (k + 1) ≤ (1 - c / 2) * e k := by
        linarith [hstep k, mul_le_mul_of_nonneg_left hgt.le (by linarith : 0 ≤ c / 2)]
      have h2 : (1 - c / 2) * e k ≤ (1 - c / 2) ^ (k + 1) * b := by
        rw [pow_succ']
        linarith [mul_le_mul_of_nonneg_left he_le (by linarith : 0 ≤ 1 - c / 2)]
      exact (h1.trans h2).trans (le_max_right _ _)

/-- Joint convergence of the leading coordinate and transverse energy defect: for all
`t ≥ samLeadConvStep lam hd η ρ ε v₀ T₀`, we have `|v_{t,1} - (-1)^{t - T₂} s_{T₂} β_1| ≤ ε` and
`δ_t ≤ ε²`. Compared with the source statement, the redundant upper bound
`ε < √(η λ_1 β_1 / (2 γ_1))` is omitted because sign alternation holds unconditionally inside
the absorbing ball. -/
theorem abs_samGradIter_zero_and_energyGap_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0) (hε_pos : 0 < ε)
    (hε_gamma : ε < η * lam 0 / (2 * samGamma lam η ρ 0))
    (hε_ball : ε < 1 / samBallRadius lam η ρ)
    (hε_beta : ε < samBeta lam η ρ 0 / 2)
    {t : ℕ} (ht : samLeadConvStep lam hd η ρ ε v₀ T₀ ≤ t) :
    |samGradIter lam η ρ v₀ t 0 -
        (-1 : ℝ) ^ (t - samLeadConvStep lam hd η ρ ε v₀ T₀) *
          samLeadSign (samGradIter lam η ρ v₀ (samLeadConvStep lam hd η ρ ε v₀ T₀)) *
          samBeta lam η ρ 0| ≤ ε ∧
      samEnergyGap (samGradIter lam η ρ v₀ t) ≤ ε ^ 2 := by
  set vT₀ := samGradIter lam η ρ v₀ T₀
  set b := samBallRadius lam η ρ
  set β₁ := samBeta lam η ρ 0
  set γ₁ := samGamma lam η ρ 0
  set T₂ := samLeadConvStep lam hd η ρ ε v₀ T₀
  have hμ_pos := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hηl0_pos : 0 < η * lam 0 := mul_pos hη_pos (hlam_pos 0)
  have hηl0_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have h2_pos := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hb_pos : 0 < b := samBallRadius_pos (hlam_pos 0) hρ hη_pos
  have hβ_pos : 0 < β₁ := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hγ_pos : 0 < γ₁ := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hβ_lt_b : β₁ < b := samBeta_zero_lt_samBallRadius hlam_anti (hlam_pos 0) hρ hη_pos hη_lt
  have hε_sq_lt : ε ^ 2 < 1 / 3 := by
    have hmul : ε * ε < (1 / b) * (β₁ / 2) := mul_lt_mul'' hε_ball hε_beta hε_pos.le hε_pos.le
    have hfrac : (1 / b) * (β₁ / 2) < 1 / 3 := by
      dsimp only [b]
      rw [samBallRadius_eq_mul_samBeta ρ h2_pos.ne']
      have hsimp : 1 / ((2 - η * lam 0) * β₁) * (β₁ / 2) = 1 / (2 * (2 - η * lam 0)) := by
        field_simp [h2_pos.ne', hβ_pos.ne']
      rw [hsimp, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  have hlog_inv_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div hε_pos).mpr (by nlinarith))
  set innerArg : ℝ :=
    samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
      (1 / 2 : ℝ) * Real.log (transverseSqSum vT₀ / (2 * ε ^ 2 * (vT₀ 0) ^ 2))
  set A : ℝ := (2 / samMu lam hd η) * posPart innerArg
  set B : ℝ := (6 / (η * lam 0)) * Real.log (1 / ε)
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (posPart_nonneg _)
  have hB_pos : 0 < B := mul_pos (by positivity) hlog_inv_pos
  have hconv_eq : samLeadConvTime lam hd η ρ ε vT₀ = A + B := samLeadConvTime_def _ _ _ _ _ _
  set tStar : ℕ := T₀ + Nat.ceil A
  have htStar_ge_T₀ : T₀ ≤ tStar := Nat.le_add_right T₀ _
  have htStar_le_T₂ : tStar ≤ T₂ := by
    dsimp only [tStar, T₂]; rw [samLeadConvStep_def, hconv_eq]
    exact Nat.add_le_add_left (Nat.ceil_mono (by linarith)) T₀
  have htStar_le_t : tStar ≤ t := htStar_le_T₂.trans ht
  have hgap_all : ∀ s, tStar ≤ s → samEnergyGap (samGradIter lam η ρ v₀ s) ≤ ε ^ 2 := by
    intro s hs
    have hs_sub : (2 / samMu lam hd η) * innerArg ≤ ((s - T₀ : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_posPart innerArg) (by positivity)).trans
        ((Nat.le_ceil A).trans (Nat.cast_le.mpr (by omega)))
    exact samEnergyGap_le_eps_of_ge hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hvT₀ hvT₀_0
      (sq_pos_of_pos hε_pos) (htStar_ge_T₀.trans hs) hs_sub
  refine ⟨?_, hgap_all t htStar_le_t⟩
  have hsign_star := samLeadSign_samGradIter_eq_pow hlam_anti hlam_pos hρ hη_pos hη_lt hvT₀ hvT₀_0
    htStar_ge_T₀
  have hsign_T₂ := samLeadSign_samGradIter_eq_pow hlam_anti hlam_pos hρ hη_pos hη_lt hvT₀ hvT₀_0
    (htStar_ge_T₀.trans htStar_le_T₂)
  let e : ℕ → ℝ := fun k ↦
    |samGradIter lam η ρ v₀ (tStar + k) 0 -
      (-1 : ℝ) ^ k * samLeadSign (samGradIter lam η ρ v₀ tStar) * β₁|
  have he0 : e 0 ≤ b := by
    dsimp only [e]; rw [Nat.add_zero, pow_zero, one_mul]
    set vS := samGradIter lam η ρ v₀ tStar
    have hvS0_abs : |vS 0| ≤ b := by
      have hsq : (vS 0) ^ 2 ≤ ‖vS‖ ^ 2 := by
        linarith [sq_zero_add_transverseSqSum vS, transverseSqSum_nonneg vS]
      have h1 := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg vS)] at h1
      exact h1.trans hsign_star.2.1
    have hs_eq : vS 0 - samLeadSign vS * β₁ = samLeadSign vS * (|vS 0| - β₁) := by
      rw [samLeadSign_def]; linarith [real_sign_mul_abs (vS 0)]
    rw [hs_eq, abs_mul, samLeadSign_def, abs_real_sign_eq_one hsign_star.1, one_mul, abs_le]
    constructor <;> linarith [abs_nonneg (vS 0)]
  have he_step : ∀ k, e (k + 1) ≤ (1 - η * lam 0) * e k + (η * lam 0 / 2) * ε := by
    intro k
    have hrec := abs_samGradIter_zero_sub_alt_le hlam_anti hlam_pos hρ hη_pos hη_lt hsign_star.2.1
      (Nat.le_add_right tStar k)
    rw [Nat.add_sub_cancel_left, show tStar + k + 1 - tStar = k + 1 by omega] at hrec
    have hγe_le : γ₁ * ε ≤ η * lam 0 / 2 := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * γ₁)).mp hε_gamma]
    have hγe2 : (1 - η * lam 0) * (γ₁ * samEnergyGap (samGradIter lam η ρ v₀ (tStar + k))) ≤
        (η * lam 0 / 2) * ε := by
      calc
        (1 - η * lam 0) * (γ₁ * samEnergyGap (samGradIter lam η ρ v₀ (tStar + k)))
            ≤ 1 * (γ₁ * ε ^ 2) := mul_le_mul (by linarith)
              (mul_le_mul_of_nonneg_left (hgap_all _ (Nat.le_add_right tStar k)) hγ_pos.le)
              (mul_nonneg hγ_pos.le (samEnergyGap_nonneg _)) zero_le_one
        _ = (γ₁ * ε) * ε := by ring
        _ ≤ (η * lam 0 / 2) * ε := mul_le_mul_of_nonneg_right hγe_le hε_pos.le
    dsimp only [e]; rw [← Nat.add_assoc]; linarith [hrec]
  set r : ℝ := 1 - η * lam 0 / 2
  have he_bnd : ∀ m, e m ≤ max ε (r ^ m * b) :=
    contracted_seq_le_max hηl0_pos.le (by linarith) hε_pos.le he0 he_step
  set k : ℕ := t - tStar
  have hk_ge_B : B - 1 < (k : ℝ) := by
    have ht_real : (T₀ : ℝ) + (A + B) ≤ (t : ℝ) := by
      have hT₂_le : (T₂ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
      have hT₂_eq : (T₂ : ℝ) = (T₀ : ℝ) + (Nat.ceil (A + B) : ℝ) := by
        dsimp only [T₂]; rw [samLeadConvStep_def, hconv_eq, Nat.cast_add]
      linarith [Nat.le_ceil (A + B)]
    have htStar_lt : (tStar : ℝ) < (T₀ : ℝ) + A + 1 := by
      have : (tStar : ℝ) = (T₀ : ℝ) + (Nat.ceil A : ℝ) := by dsimp only [tStar]; rw [Nat.cast_add]
      linarith [Nat.ceil_lt_add_one hA_nn]
    linarith [Nat.cast_sub (R := ℝ) htStar_le_t]
  have hlog3_gt_one : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hlog_inv_gt : Real.log 3 / 2 < Real.log (1 / ε) := by
    have h3_lt : (3 : ℝ) < (1 / ε) ^ 2 := by
      rw [div_pow, one_pow, lt_div_iff₀ (sq_pos_of_pos hε_pos)]; linarith
    have hlog_lt := Real.log_lt_log (by norm_num) h3_lt
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_lt; linarith
  have h1_lt_term : 1 < (2 / (η * lam 0)) * Real.log (1 / ε) := by
    have htwo : 4 < 2 / (η * lam 0) := (lt_div_iff₀ hηl0_pos).mpr (by linarith)
    linarith [mul_lt_mul'' htwo hlog_inv_gt (by norm_num) (by linarith)]
  have hlog_b_le : Real.log (b / ε) ≤ 2 * Real.log (1 / ε) := by
    have hb_div_le : b / ε ≤ (1 / ε) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hε_pos (sq_pos_of_pos hε_pos)]
      nlinarith [(lt_div_iff₀ hb_pos).mp hε_ball]
    have h := Real.log_le_log (div_pos hb_pos hε_pos) hb_div_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hk_ge_log : (2 / (η * lam 0)) * Real.log (b / ε) ≤ (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_b_le (by positivity : 0 ≤ 2 / (η * lam 0))
    have h2 : (2 / (η * lam 0)) * (2 * Real.log (1 / ε)) = (4 / (η * lam 0)) * Real.log (1 / ε) :=
      by ring
    have hB_split : B = (4 / (η * lam 0)) * Real.log (1 / ε) +
        (2 / (η * lam 0)) * Real.log (1 / ε) := by dsimp only [B]; ring
    linarith
  have hrk_b_le : r ^ k * b ≤ ε := by
    have hpow_le : r ^ k ≤ Real.exp (-(η * lam 0 / 2) * (k : ℝ)) := by
      have hr_le : r ≤ Real.exp (-(η * lam 0 / 2)) := by
        dsimp only [r]; linarith [Real.add_one_le_exp (-(η * lam 0 / 2))]
      calc
        r ^ k ≤ (Real.exp (-(η * lam 0 / 2))) ^ k :=
          pow_le_pow_left₀ (by dsimp only [r]; linarith) hr_le k
        _ = Real.exp ((k : ℝ) * (-(η * lam 0 / 2))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(η * lam 0 / 2) * (k : ℝ)) := by ring_nf
    have hexp_le : -(η * lam 0 / 2) * (k : ℝ) ≤ Real.log (ε / b) := by
      have hmul := mul_le_mul_of_nonneg_left hk_ge_log (show 0 ≤ η * lam 0 / 2 by positivity)
      have hsimp : η * lam 0 / 2 * (2 / (η * lam 0)) = 1 := by
        field_simp [hη_pos.ne', (hlam_pos 0).ne']
      rw [← mul_assoc, hsimp, one_mul, Real.log_div hb_pos.ne' hε_pos.ne'] at hmul
      rw [Real.log_div hε_pos.ne' hb_pos.ne']; linarith
    refine (le_div_iff₀ hb_pos).mp (hpow_le.trans ?_)
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (div_pos hε_pos hb_pos))
  have hek_le : e k ≤ ε := by simpa [max_eq_left hrk_b_le] using he_bnd k
  have hsign_eq :
      (-1 : ℝ) ^ k * samLeadSign (samGradIter lam η ρ v₀ tStar) =
        (-1 : ℝ) ^ (t - T₂) * samLeadSign (samGradIter lam η ρ v₀ T₂) := by
    rw [hsign_star.2.2, hsign_T₂.2.2, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show k + (tStar - T₀) = t - T₀ by omega, show (t - T₂) + (T₂ - T₀) = t - T₀ by omega]
  simpa only [e, hsign_eq, show tStar + k = t from Nat.add_sub_of_le htStar_le_t] using hek_le

/-- Counterexample showing that omitting the positive part `[·]_+` on the first term of `T_2`
makes the literal bound false under all standing assumptions and all four `ε` smallness
conditions: taking `v_0` inside the absorbing ball with tiny positive second coordinate gives
`T_0 = 0` and literal `T_2 < 0`, so `t = 0 ≥ T_2` yet `|v_{0,1} - s_0 β_1| > ε`. -/
theorem lead_conv_missing_posPart_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ ε : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)),
      Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧ 0 < ρ ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < ε ∧
        ε < Real.sqrt (η * lam 0 * samBeta lam η ρ 0 / (2 * samGamma lam η ρ 0)) ∧
        ε < η * lam 0 / (2 * samGamma lam η ρ 0) ∧
        ε < 1 / samBallRadius lam η ρ ∧
        ε < samBeta lam η ρ 0 / 2 ∧
        ‖v₀‖ ≤ samBallRadius lam η ρ ∧ v₀ 0 ≠ 0 ∧ 0 < transverseSqSum v₀ ∧
        ((2 / samMu lam (by decide : 2 ≤ 2) η) *
            (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
              (1 / 2 : ℝ) * Real.log (transverseSqSum v₀ / (2 * ε ^ 2 * (v₀ 0) ^ 2))) +
          (6 / (η * lam 0)) * Real.log (1 / ε) < 0) ∧
        ε < |v₀ 0 - samLeadSign v₀ * samBeta lam η ρ 0| := by
  let lam : Fin 2 → ℝ := ![2, 1]
  let η : ℝ := 1 / 8
  let ρ : ℝ := 1
  let ε : ℝ := 1 / 10
  let δ : ℝ := Real.exp (-30000)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, δ]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hb : samBallRadius lam η ρ = 1 / 2 := by rw [samBallRadius_def]; simp [lam, η, ρ]; norm_num
  have hβ0 : samBeta lam η ρ 0 = 2 / 7 := by rw [samBeta_def]; simp [lam, η, ρ]; norm_num
  have hβ1 : samBeta lam η ρ 1 = 1 / 15 := by rw [samBeta_def]; simp [lam, η, ρ]; norm_num
  have hγ0 : samGamma lam η ρ 0 = 2 / 3 := by rw [samGamma_def]; simp [lam, η, ρ]; norm_num
  have hμ : samMu lam (by decide : 2 ≤ 2) η = 1 / 8 := by rw [samMu_def]; simp [lam, η]; norm_num
  have hbad : samBadStepBound lam η ρ = 7680 / 7 := by
    rw [samBadStepBound_def]
    change 4 * samBeta lam η ρ 0 * (lam 0) ^ 3 /
        (η * samBeta lam η ρ 1 * (lam 1) ^ 4) = 7680 / 7
    rw [hβ0, hβ1]; simp [lam, η]; norm_num
  have hv0 : v₀ 0 = 2 / 5 := rfl
  have hv1 : v₀ 1 = δ := rfl
  have hδ_pos : 0 < δ := Real.exp_pos _
  have htrans : transverseSqSum v₀ = δ ^ 2 := by
    rw [transverseSqSum_eq_sum_ne_zero,
      show (Finset.univ.filter (fun i : Fin 2 ↦ i ≠ 0)) = {1} by decide, Finset.sum_singleton, hv1]
  have hδ_sq_eq : δ ^ 2 = Real.exp (-60000) := by
    dsimp only [δ]; rw [← Real.exp_nat_mul]; norm_num
  have hδ_sq_lt : δ ^ 2 < 1 / 100 := by
    rw [hδ_sq_eq, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith [Real.add_one_le_exp (60000 : ℝ)])
  have hnorm_le : ‖v₀‖ ≤ samBallRadius lam η ρ := by
    rw [hb]
    have hsq : ‖v₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [hv0, hv1, Real.norm_eq_abs, sq_abs]; linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg v₀), abs_of_nonneg (by norm_num)] at habs
  have hT2_neg :
      (2 / samMu lam (by decide : 2 ≤ 2) η) *
          (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
            (1 / 2 : ℝ) * Real.log (transverseSqSum v₀ / (2 * ε ^ 2 * (v₀ 0) ^ 2))) +
        (6 / (η * lam 0)) * Real.log (1 / ε) < 0 := by
    have hηl0 : η * lam 0 = 1 / 4 := by simp [lam, η]; norm_num
    rw [hμ, hbad, htrans, hv0, hηl0]
    have hlog16 : Real.log (4 / (1 / 4 : ℝ)) ≤ 15 := by
      rw [show (4 / (1 / 4 : ℝ)) = 16 by norm_num]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hlog10 : Real.log (1 / ε) ≤ 9 := by
      rw [show 1 / ε = 10 by dsimp only [ε]; norm_num]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hlog_trans : Real.log (δ ^ 2 / (2 * ε ^ 2 * (2 / 5) ^ 2)) ≤ -59000 := by
      have harg_le : δ ^ 2 / (2 * ε ^ 2 * (2 / 5) ^ 2) ≤ Real.exp (-59000) := by
        rw [show δ ^ 2 / (2 * ε ^ 2 * (2 / 5) ^ 2) = (625 / 2 : ℝ) * Real.exp (-60000) by
          rw [hδ_sq_eq]; dsimp only [ε]; ring]
        calc
          (625 / 2 : ℝ) * Real.exp (-60000)
              ≤ Real.exp 1000 * Real.exp (-60000) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1000 : ℝ)])
                  (Real.exp_pos _).le
          _ = Real.exp (-59000) := by rw [← Real.exp_add]; norm_num
      exact (Real.log_le_log (by positivity) harg_le).trans_eq (Real.log_exp _)
    linarith
  have hs0 : samLeadSign v₀ = 1 := by rw [samLeadSign_def, hv0, Real.sign_of_pos (by norm_num)]
  refine ⟨lam, η, ρ, ε, v₀, hanti, by simp [lam], fun i ↦ by fin_cases i <;> simp [lam],
    one_pos, by norm_num, by simp [lam, η]; norm_num, by norm_num, ?_, ?_, ?_, ?_,
    hnorm_le, by rw [hv0]; norm_num, by rw [htrans]; positivity, hT2_neg, ?_⟩
  · rw [hβ0, hγ0, Real.lt_sqrt (by norm_num)]; simp [lam, η, ε]; norm_num
  · rw [hγ0]; simp [lam, η, ε]; norm_num
  · rw [hb]; dsimp only [ε]; norm_num
  · rw [hβ0]; dsimp only [ε]; norm_num
  · rw [hv0, hs0, hβ0]; dsimp only [ε]; norm_num

end LeadCoordinateConvergence

/-! ### Vector Convergence in Gradient Space -/

section VectorConvergence

variable {d : ℕ}

private lemma norm_sub_single_zero_sq [NeZero d] (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ‖v - EuclideanSpace.single 0 c‖ ^ 2 = (v 0 - c) ^ 2 + transverseSqSum v := by
  rw [← sq_zero_add_transverseSqSum (v - EuclideanSpace.single 0 c)]
  have h0 : (v - EuclideanSpace.single 0 c).ofLp 0 = v 0 - c := by
    simp [EuclideanSpace.single]
  have htrans : transverseSqSum (v - EuclideanSpace.single 0 c) = transverseSqSum v := by
    rw [transverseSqSum_eq_sum_ne_zero, transverseSqSum_eq_sum_ne_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := (Finset.mem_filter.mp hi).2
    simp [EuclideanSpace.single, hi0]
  rw [h0, htrans]

/-- If the leading coordinate is within `ε` of `s β_1` and the transverse energy defect satisfies
`δ(v) ≤ ε²` with `ε² ≤ 1 / 3`, then `‖v - s β_1 e_1‖ ≤ 2 (1 + β_1) ε`. -/
theorem norm_sub_single_samBeta_le [NeZero d] {v : EuclideanSpace ℝ (Fin d)}
    {β₁ s ε : ℝ} (hβ : 0 ≤ β₁) (hs : |s| = 1) (hε_pos : 0 < ε) (hε_sq : ε ^ 2 ≤ 1 / 3)
    (hv0 : |v 0 - s * β₁| ≤ ε) (hδ : samEnergyGap v ≤ ε ^ 2) :
    ‖v - EuclideanSpace.single 0 (s * β₁)‖ ≤ 2 * (1 + β₁) * ε := by
  have h1u_pos : 0 < 1 - ε ^ 2 := by linarith
  have hratio : 1 - ε ^ 2 ≤ |v 0| / ‖v‖ := by
    rw [samEnergyGap_def] at hδ
    linarith
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h] at hratio
    simp at hratio
    nlinarith [sq_abs ε]
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hmul_le : (1 - ε ^ 2) * ‖v‖ ≤ |v 0| := (le_div_iff₀ hnv_pos).mp hratio
  have hsq_le : (1 - ε ^ 2) ^ 2 * ‖v‖ ^ 2 ≤ (v 0) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg h1u_pos.le hnv_pos.le) hmul_le 2
    rwa [mul_pow, sq_abs] at h
  have htrans_le : transverseSqSum v ≤ (1 / (1 - ε ^ 2) ^ 2 - 1) * (v 0) ^ 2 := by
    rw [transverseSqSum_eq_norm_sq_sub]
    have hdiv : ‖v‖ ^ 2 ≤ (v 0) ^ 2 / (1 - ε ^ 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1u_pos)]
      linarith
    linarith [show (v 0) ^ 2 / (1 - ε ^ 2) ^ 2 - (v 0) ^ 2 =
      (1 / (1 - ε ^ 2) ^ 2 - 1) * (v 0) ^ 2 by ring]
  have hfrac_le : 1 / (1 - ε ^ 2) ^ 2 - 1 ≤ (15 / 4 : ℝ) * ε ^ 2 := by
    have hu_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hpoly : 0 ≤ ε ^ 2 * (1 - 3 * ε ^ 2) * (7 - 5 * ε ^ 2) := by
      have h1 : 0 ≤ 1 - 3 * ε ^ 2 := by linarith
      have h2 : 0 ≤ 7 - 5 * ε ^ 2 := by linarith
      positivity
    rw [div_sub_one (pow_ne_zero 2 h1u_pos.ne'), div_le_iff₀ (sq_pos_of_pos h1u_pos)]
    linarith
  have hv0_abs : |v 0| ≤ ε + β₁ := by
    have htri : |v 0| ≤ |v 0 - s * β₁| + |s * β₁| := by
      simpa using abs_add_le (v 0 - s * β₁) (s * β₁)
    rw [abs_mul, hs, one_mul, abs_of_nonneg hβ] at htri
    linarith
  have hv0_sq : (v 0) ^ 2 ≤ (ε + β₁) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (v 0)) hv0_abs 2
    rwa [sq_abs] at h
  have hε_lt : ε ≤ 3 / 5 := by nlinarith
  have hquad_le : 1 + (15 / 4 : ℝ) * (ε + β₁) ^ 2 ≤ 4 * (1 + β₁) ^ 2 := by
    have h1 : (ε + β₁) ^ 2 ≤ (3 / 5 + β₁) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hnorm_sq : ‖v - EuclideanSpace.single 0 (s * β₁)‖ ^ 2 ≤ (2 * (1 + β₁) * ε) ^ 2 := by
    rw [norm_sub_single_zero_sq]
    have h1 : (v 0 - s * β₁) ^ 2 ≤ ε ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hv0 2
      rwa [sq_abs] at h
    have h2 : transverseSqSum v ≤ (15 / 4 : ℝ) * ε ^ 2 * (ε + β₁) ^ 2 := by
      calc
        transverseSqSum v ≤ (1 / (1 - ε ^ 2) ^ 2 - 1) * (v 0) ^ 2 := htrans_le
        _ ≤ ((15 / 4 : ℝ) * ε ^ 2) * (v 0) ^ 2 :=
              mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)
        _ ≤ ((15 / 4 : ℝ) * ε ^ 2) * (ε + β₁) ^ 2 :=
              mul_le_mul_of_nonneg_left hv0_sq (by positivity)
    calc
      (v 0 - s * β₁) ^ 2 + transverseSqSum v
          ≤ ε ^ 2 + (15 / 4 : ℝ) * ε ^ 2 * (ε + β₁) ^ 2 := add_le_add h1 h2
      _ = ε ^ 2 * (1 + (15 / 4 : ℝ) * (ε + β₁) ^ 2) := by ring
      _ ≤ ε ^ 2 * (4 * (1 + β₁) ^ 2) := mul_le_mul_of_nonneg_left hquad_le (sq_nonneg ε)
      _ = (2 * (1 + β₁) * ε) ^ 2 := by ring
  have habs := sq_le_sq.mp hnorm_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs

/-- Counterexample showing that the literal upper range `0 < ε ≤ 1` fails at `ε = 1`: for
`d = 2`, `β_1 = 1`, `s = 1`, and `v = (1, 5)`, we have `|v_1 - s β_1| = 0 ≤ 1` and
`δ(v) < 1 = ε²`, yet `‖v - s β_1 e_1‖ = 5 > 4 = 2 (1 + β_1) ε`. -/
theorem v_one_and_pone_close_eps_one_counterexample :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (β₁ s ε : ℝ),
      0 < β₁ ∧ |s| = 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
        |v 0 - s * β₁| ≤ ε ∧ samEnergyGap v ≤ ε ^ 2 ∧
        2 * (1 + β₁) * ε < ‖v - EuclideanSpace.single 0 (s * β₁)‖ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 5]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = 5 := rfl
  have hnv_pos : 0 < ‖v‖ := by
    have hne : v ≠ 0 := by
      intro h
      have : v 0 = 0 := by simp [h]
      linarith
    exact norm_pos_iff.mpr hne
  have hdiff_norm : ‖v - EuclideanSpace.single 0 (1 * 1 : ℝ)‖ = 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [EuclideanSpace.single, hv0, hv1]
  refine ⟨v, 1, 1, 1, one_pos, by norm_num, one_pos, le_rfl, ?_, ?_, ?_⟩
  · rw [hv0]; norm_num
  · rw [samEnergyGap_def, hv0]
    have hdiv_pos : 0 < |(1 : ℝ)| / ‖v‖ := div_pos (by norm_num) hnv_pos
    linarith
  · rw [hdiff_norm]; norm_num

/-- Real-valued convergence-time expression for full gradient-vector convergence
`‖v_t - (-1)^{t - T₂} s_{T₂} β_1 e_1‖ ≤ ε`, defined by substituting `ε / (2 (1 + β_1))` into
`samLeadConvTime`. -/
noncomputable def samVecConvTime [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (vT₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  samLeadConvTime lam hd η ρ (ε / (2 * (1 + samBeta lam η ρ 0))) vT₀

/-- Definitional expansion of `samVecConvTime`. -/
theorem samVecConvTime_def [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (vT₀ : EuclideanSpace ℝ (Fin d)) :
    samVecConvTime lam hd η ρ ε vT₀ =
      samLeadConvTime lam hd η ρ (ε / (2 * (1 + samBeta lam η ρ 0))) vT₀ := by
  rw [samVecConvTime]

/-- Integer iteration threshold for full gradient-vector convergence after entering the
absorbing ball at step `T_0`. -/
noncomputable def samVecConvStep [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (T₀ : ℕ) : ℕ :=
  samLeadConvStep lam hd η ρ (ε / (2 * (1 + samBeta lam η ρ 0))) v₀ T₀

/-- Definitional expansion of `samVecConvStep`. -/
theorem samVecConvStep_def [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (T₀ : ℕ) :
    samVecConvStep lam hd η ρ ε v₀ T₀ =
      samLeadConvStep lam hd η ρ (ε / (2 * (1 + samBeta lam η ρ 0))) v₀ T₀ := by
  rw [samVecConvStep]

/-- Explicit simplified formula for `samVecConvTime`. -/
theorem samVecConvTime_eq [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ ε : ℝ) (vT₀ : EuclideanSpace ℝ (Fin d)) :
    samVecConvTime lam hd η ρ ε vT₀ =
      (2 / samMu lam hd η) *
        posPart (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
          (1 / 2 : ℝ) *
            Real.log (2 * (1 + samBeta lam η ρ 0) ^ 2 * transverseSqSum vT₀ /
              (ε ^ 2 * (vT₀ 0) ^ 2))) +
        (6 / (η * lam 0)) * Real.log (2 * (1 + samBeta lam η ρ 0) / ε) := by
  rw [samVecConvTime_def, samLeadConvTime_def]
  have h1 :
      transverseSqSum vT₀ /
          (2 * (ε / (2 * (1 + samBeta lam η ρ 0))) ^ 2 * (vT₀ 0) ^ 2) =
        2 * (1 + samBeta lam η ρ 0) ^ 2 * transverseSqSum vT₀ / (ε ^ 2 * (vT₀ 0) ^ 2) := by
    by_cases hc : 1 + samBeta lam η ρ 0 = 0
    · simp [hc]
    · by_cases hε : ε = 0
      · simp [hε]
      · by_cases hv : vT₀ 0 = 0
        · simp [hv]
        · field_simp [hc, hε, hv]
  have h2 :
      1 / (ε / (2 * (1 + samBeta lam η ρ 0))) = 2 * (1 + samBeta lam η ρ 0) / ε := by
    rw [one_div_div]
  rw [h1, h2]

/-- Convergence of the full gradient iterate `v_t` to the alternating period-2 orbit
`(-1)^{t - T₂} s_{T₂} β_1 e_1` for all `t ≥ samVecConvStep lam hd η ρ ε v₀ T₀`. -/
theorem norm_samGradIter_sub_alt_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0) (hε_pos : 0 < ε)
    (hε_gamma : ε < η * lam 0 / (2 * samGamma lam η ρ 0))
    (hε_ball : ε < 2 / samBallRadius lam η ρ)
    (hε_beta : ε < samBeta lam η ρ 0) (hε_one : ε < 1)
    {t : ℕ} (ht : samVecConvStep lam hd η ρ ε v₀ T₀ ≤ t) :
    ‖samGradIter lam η ρ v₀ t -
        EuclideanSpace.single 0
          ((-1 : ℝ) ^ (t - samVecConvStep lam hd η ρ ε v₀ T₀) *
            samLeadSign (samGradIter lam η ρ v₀ (samVecConvStep lam hd η ρ ε v₀ T₀)) *
            samBeta lam η ρ 0)‖ ≤ ε := by
  set β₁ := samBeta lam η ρ 0
  set ε' := ε / (2 * (1 + β₁))
  have hβ_pos : 0 < β₁ := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hden_gt_two : 2 < 2 * (1 + β₁) := by linarith
  have hden_pos : 0 < 2 * (1 + β₁) := by linarith
  have hε'_pos : 0 < ε' := div_pos hε_pos hden_pos
  have hε'_lt_half : ε' < ε / 2 := by
    dsimp only [ε']
    exact div_lt_div_of_pos_left hε_pos (by norm_num) hden_gt_two
  have hε'_gamma : ε' < η * lam 0 / (2 * samGamma lam η ρ 0) := by linarith
  have hε'_ball : ε' < 1 / samBallRadius lam η ρ := by
    have hhalf_b : (2 / samBallRadius lam η ρ) / 2 = 1 / samBallRadius lam η ρ := by ring
    linarith
  have hε'_beta : ε' < β₁ / 2 := by linarith
  have hε'_sq : ε' ^ 2 ≤ 1 / 3 := by
    have hhalf : ε' < 1 / 2 := by linarith
    nlinarith
  have hstep_eq : samVecConvStep lam hd η ρ ε v₀ T₀ = samLeadConvStep lam hd η ρ ε' v₀ T₀ :=
    samVecConvStep_def lam hd η ρ ε v₀ T₀
  have ht' : samLeadConvStep lam hd η ρ ε' v₀ T₀ ≤ t := hstep_eq ▸ ht
  have hlead := abs_samGradIter_zero_and_energyGap_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hvT₀ hvT₀_0 hε'_pos hε'_gamma hε'_ball hε'_beta ht'
  set T₂ := samLeadConvStep lam hd η ρ ε' v₀ T₀
  have hT₀_le_T₂ : T₀ ≤ T₂ := by
    dsimp only [T₂]; rw [samLeadConvStep_def]; exact Nat.le_add_right T₀ _
  have hsign_T₂ := samLeadSign_samGradIter_eq_pow hlam_anti hlam_pos hρ hη_pos hη_lt hvT₀ hvT₀_0
    hT₀_le_T₂
  have hs_abs : |(-1 : ℝ) ^ (t - T₂) * samLeadSign (samGradIter lam η ρ v₀ T₂)| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, samLeadSign_def]
    exact abs_real_sign_eq_one hsign_T₂.1
  have hvec := norm_sub_single_samBeta_le hβ_pos.le hs_abs hε'_pos hε'_sq hlead.1 hlead.2
  have hmul : 2 * (1 + β₁) * ε' = ε := mul_div_cancel₀ ε hden_pos.ne'
  rw [hmul] at hvec
  simpa only [hstep_eq] using hvec

/-- Companion form of gradient-vector convergence with the alternating sign referenced directly
to step `T_0`. -/
theorem norm_samGradIter_sub_alt_T₀_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ}
    (hvT₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ)
    (hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0) (hε_pos : 0 < ε)
    (hε_gamma : ε < η * lam 0 / (2 * samGamma lam η ρ 0))
    (hε_ball : ε < 2 / samBallRadius lam η ρ)
    (hε_beta : ε < samBeta lam η ρ 0) (hε_one : ε < 1)
    {t : ℕ} (ht : samVecConvStep lam hd η ρ ε v₀ T₀ ≤ t) :
    ‖samGradIter lam η ρ v₀ t -
        EuclideanSpace.single 0
          ((-1 : ℝ) ^ (t - T₀) * samLeadSign (samGradIter lam η ρ v₀ T₀) *
            samBeta lam η ρ 0)‖ ≤ ε := by
  have hmain := norm_samGradIter_sub_alt_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt hvT₀
    hvT₀_0 hε_pos hε_gamma hε_ball hε_beta hε_one ht
  set T₂ := samVecConvStep lam hd η ρ ε v₀ T₀
  have hT₀_le_T₂ : T₀ ≤ T₂ := by
    dsimp only [T₂]; rw [samVecConvStep_def, samLeadConvStep_def]; exact Nat.le_add_right T₀ _
  have hsign_T₂ := samLeadSign_samGradIter_eq_pow hlam_anti hlam_pos hρ hη_pos hη_lt hvT₀ hvT₀_0
    hT₀_le_T₂
  have hsign_eq :
      (-1 : ℝ) ^ (t - T₂) * samLeadSign (samGradIter lam η ρ v₀ T₂) =
        (-1 : ℝ) ^ (t - T₀) * samLeadSign (samGradIter lam η ρ v₀ T₀) := by
    rw [hsign_T₂.2.2, ← mul_assoc, ← pow_add]
    have hexp : (t - T₂) + (T₂ - T₀) = t - T₀ := by omega
    rw [hexp]
  simpa only [hsign_eq] using hmain

end VectorConvergence

/-! ### Transfer from Gradient Space to Parameter Space -/

section ParameterTransfer

variable {d : ℕ}

/-- Inverting `v = Λ w` transfers gradient-space closeness to parameter-space closeness with
amplification factor `1 / λ_d`. -/
theorem norm_sub_single_samBeta_div_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    (w : EuclideanSpace ℝ (Fin d)) (s β₁ : ℝ) :
    ‖w - EuclideanSpace.single 0 (s * β₁ / lam 0)‖ ≤
      ‖diagCLM lam w - EuclideanSpace.single 0 (s * β₁)‖ /
        lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hlast_pos : 0 < lam last := hlam_pos last
  set u := w - EuclideanSpace.single 0 (s * β₁ / lam 0)
  have hdiag : diagCLM lam u = diagCLM lam w - EuclideanSpace.single 0 (s * β₁) := by
    dsimp only [u]
    rw [map_sub, diagCLM_single, mul_div_cancel₀ _ (hlam_pos 0).ne']
  rw [← hdiag, le_div_iff₀ hlast_pos]
  have hsq : (‖u‖ * lam last) ^ 2 ≤ ‖diagCLM lam u‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, norm_diagCLM_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_comm ((u i) ^ 2)]
    have hi_le : i ≤ last := Fin.le_iff_val_le_val.mpr (by dsimp only [last]; omega)
    have hlam_le : lam last ≤ lam i := hlam_anti hi_le
    have hlam_sq : (lam last) ^ 2 ≤ (lam i) ^ 2 := pow_le_pow_left₀ hlast_pos.le hlam_le 2
    exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (mul_nonneg (norm_nonneg u) hlast_pos.le),
    abs_of_nonneg (norm_nonneg _)] at habs

/-- Simplified expression `β_1 / λ_1 = η ρ λ_1 / (2 - η λ_1)` for the parameter-space
oscillation amplitude. -/
theorem samBeta_div_lam_eq [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) (hlam0 : lam 0 ≠ 0) :
    samBeta lam η ρ 0 / lam 0 = η * ρ * lam 0 / (2 - η * lam 0) := by
  rw [samBeta_def, div_right_comm, sq, ← mul_assoc, mul_div_cancel_right₀ _ hlam0]

/-- Parameter-space transfer along the quadratic SAM trajectory `w_t`:
`‖w_t - (s β_1 / λ_1) e_1‖ ≤ ‖v_t - s β_1 e_1‖ / λ_d`. -/
theorem norm_samIter_sub_single_samBeta_div_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (s : ℝ) :
    ‖samIter (quadLoss lam) η ρ w₀ t -
        EuclideanSpace.single 0 (s * samBeta lam η ρ 0 / lam 0)‖ ≤
      ‖samGradIter lam η ρ (diagCLM lam w₀) t -
          EuclideanSpace.single 0 (s * samBeta lam η ρ 0)‖ /
        lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
  simpa only [diagCLM_samIter_quadLoss] using
    norm_sub_single_samBeta_div_le hlam_anti hlam_pos
      (samIter (quadLoss lam) η ρ w₀ t) s (samBeta lam η ρ 0)

end ParameterTransfer

end Papers.arxiv_2210_01513
