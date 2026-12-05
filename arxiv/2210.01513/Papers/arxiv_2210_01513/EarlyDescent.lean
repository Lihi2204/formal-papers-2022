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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Density
public import Papers.arxiv_2210_01513.OneStep
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Uniform
import PaperLib.Analysis.Matrix.LinearPerturbation
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Early Descent and Critical-Sphere Avoidance for Quadratic SAM

Formalizes Subsection 3.2 (`\label{s:early}`, `paper.tex:471-702`) of `arXiv:2210.01513v2`:
descent into `{v | ‖v‖ ≤ b}` (`\label{l:fast_to_b}`) and critical-sphere avoidance
`|‖v_t‖ - γ_1| ≥ Δ` (`\label{l:far_from_gammaone}`).

## Main declarations & source correspondence

* `Papers.«arxiv-2210.01513».transverseSqSum`: `∑_{i ≥ 2} v_i²` and norm identities.
* Lemma `\label{l:fast_to_b}` (`paper.tex:482-554`): `norm_samGradStep_le_mul_of_ball_le`,
  `norm_samGradIter_le_ball_of_ge_fastTime`, `exists_first_ball_le_ceil_and_ratio_le`, and
  `fast_to_b_unrounded_counterexample`.
* Lemma `\label{l:far_from_gammaone}` (`paper.tex:561-702`): `samAvoidDelta`,
  `prob_forall_abs_norm_sub_gamma_ge`, `prob_forall_abs_norm_sub_gamma_ge_max`, and
  `far_from_gammaone_small_radius_counterexample`.

## Formalization notes

* `\label{l:fast_to_b}` Part 2 (`paper.tex:487-500`): for `R > b` with `0 < T < 1`, no integer
  `T₀ ≤ T` gives `‖v_{T₀}‖ ≤ b` from `‖v_0‖ = R`, and at `T₀ = 1` the ratio can exceed
  `(2 R / Δ)^{2 T}` times its initial value. Rounding to `⌈T⌉₊` repairs both
  (`README.md#formalization-notes`).
* `\label{l:far_from_gammaone}` (`paper.tex:561-580`): when `0 < R < γ_1`, `[log(R/b)]_+ = 0`
  yields no `T₀ ≥ 1` with `T₀ ≤ [log(R/b)]_+ / (η λ_d)`, and small `R > 0` in `d = 2` yields
  `Δ > γ_1 + R` for every `T₀ ≥ 1`. Formalized for `γ_1 ≤ R`, extended via `max R γ_1`, and
  refuted in `far_from_gammaone_small_radius_counterexample` (`README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2210_01513

open MeasureTheory
open scoped InnerProductSpace ENNReal

/-! ### Transverse Squared-Coordinate Sum -/

section TransverseSqSum
variable {d : ℕ}

/-- Sum of squared non-leading coordinates `∑_{i ≥ 2} v_i²` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def transverseSqSum (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val ≠ 0), (v i) ^ 2

/-- Definitional expansion of `transverseSqSum`. -/
theorem transverseSqSum_def (v : EuclideanSpace ℝ (Fin d)) :
    transverseSqSum v = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val ≠ 0), (v i) ^ 2 := by
  rw [transverseSqSum]

/-- Representation of `transverseSqSum` filtering by `i ≠ 0` when `[NeZero d]`. -/
theorem transverseSqSum_eq_sum_ne_zero [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    transverseSqSum v = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ≠ 0), (v i) ^ 2 := by
  rw [transverseSqSum_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp

/-- Nonnegativity of `transverseSqSum`. -/
theorem transverseSqSum_nonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ transverseSqSum v :=
  transverseSqSum_def v ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Orthogonal norm decomposition `(v 0)² + transverseSqSum v = ‖v‖²`. -/
theorem sq_zero_add_transverseSqSum [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    (v 0) ^ 2 + transverseSqSum v = ‖v‖ ^ 2 := by
  rw [transverseSqSum_eq_sum_ne_zero, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show Finset.univ.filter (fun i : Fin d ↦ i ≠ 0) = Finset.univ.erase 0 by
    ext i; simp [and_comm]]
  exact Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (v i) ^ 2) (Finset.mem_univ 0)

/-- Identity `transverseSqSum v = ‖v‖² - (v 0)²`. -/
theorem transverseSqSum_eq_norm_sq_sub [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    transverseSqSum v = ‖v‖ ^ 2 - (v 0) ^ 2 := by linarith [sq_zero_add_transverseSqSum v]

/-- Upper bound `transverseSqSum v ≤ ‖v‖²`. -/
theorem transverseSqSum_le_norm_sq (v : EuclideanSpace ℝ (Fin d)) :
    transverseSqSum v ≤ ‖v‖ ^ 2 := by
  rw [transverseSqSum_def, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
end TransverseSqSum

/-! ### Rapid Descent into the Absorbing Ball (`l:fast_to_b`) -/

section FastToBall
variable {d : ℕ}
private abbrev lastIdx (d : ℕ) [NeZero d] : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

/-- Outside the absorbing ball (`b ≤ ‖v‖`), a single gradient-space SAM step contracts the
Euclidean norm by at least `1 - η λ_d` (`paper.tex:514-523`). -/
theorem norm_samGradStep_le_mul_of_ball_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {v : EuclideanSpace ℝ (Fin d)} (hv : samBallRadius lam η ρ ≤ ‖v‖) :
    ‖samGradStep lam η ρ v‖ ≤
      (1 - η * lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) * ‖v‖ := by
  have hnv : 0 < ‖v‖ := (samBallRadius_pos (hlam_pos 0) hρ hη_pos).trans_le hv
  have hw0 := half_lt_one_sub_eta_lam hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hb_eq := samBallRadius_eq_mul_samGamma ρ (by linarith : 1 - η * lam 0 ≠ 0)
  have h2v : samGamma lam η ρ 0 ≤ 2 * ‖v‖ := by nlinarith
  have hsq : ‖samGradStep lam η ρ v‖ ^ 2 ≤ ((1 - η * lam (lastIdx d)) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖samGradStep lam η ρ v i‖ ^ 2
          ≤ ∑ i : Fin d, (1 - η * lam (lastIdx d)) ^ 2 * (v i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
        have hwi_le : 1 - η * lam i ≤ 1 - η * lam (lastIdx d) := by
          linarith [mul_le_mul_of_nonneg_left
            (hlam_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt) : i ≤ lastIdx d))
            hη_pos.le]
        have hgi_nn := samGamma_nonneg hlam_anti (hlam_pos 0) hρ hη_pos hη_lt i
        have hgi_le := samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0)
          hρ hη_pos hη_lt (Fin.zero_le i)
        rw [Real.norm_eq_abs, sq_abs, samGradStep_sq_apply ρ v hwi.ne']
        exact (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hwi.le hwi_le 2)
          (by nlinarith : (‖v‖ - samGamma lam η ρ i) ^ 2 ≤ ‖v‖ ^ 2) (sq_nonneg _) (sq_nonneg _))
          (by positivity)).trans_eq (by field_simp [hnv.ne'])
      _ = ((1 - η * lam (lastIdx d)) * ‖v‖) ^ 2 := by
        rw [← Finset.mul_sum]; have hn := EuclideanSpace.norm_sq_eq v
        simp only [Real.norm_eq_abs, sq_abs] at hn; rw [← hn]; ring
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs

private lemma norm_samGradIter_le_pow_mul_of_forall_gt [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {v₀ : EuclideanSpace ℝ (Fin d)} :
    ∀ {k : ℕ}, (∀ s < k, samBallRadius lam η ρ < ‖samGradIter lam η ρ v₀ s‖) →
      ‖samGradIter lam η ρ v₀ k‖ ≤ (1 - η * lam (lastIdx d)) ^ k * ‖v₀‖
  | 0, _ => by simp
  | k + 1, hgt => by
    have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
    rw [samGradIter_succ]
    exact ((norm_samGradStep_le_mul_of_ball_le hlam_anti hlam_pos hρ hη_pos hη_lt
      (hgt k (Nat.lt_succ_self k)).le).trans (mul_le_mul_of_nonneg_left
      (norm_samGradIter_le_pow_mul_of_forall_gt hlam_anti hlam_pos hρ hη_pos hη_lt
        fun s hs ↦ hgt s (Nat.lt_succ_of_lt hs)) hwl.le)).trans_eq (by ring)

/-- If `‖v₀‖ ≤ R` with `R > 0`, then `‖v_t‖ ≤ b` for every integer `t` satisfying
`[log(R / b)]_+ / (η λ_d) ≤ t` (`paper.tex:483-486`). -/
theorem norm_samGradIter_le_ball_of_ge_fastTime [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ R : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hR : 0 < R)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ R) {t : ℕ}
    (ht : posPart (Real.log (R / samBallRadius lam η ρ)) /
        (η * lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) ≤ (t : ℝ)) :
    ‖samGradIter lam η ρ v₀ t‖ ≤ samBallRadius lam η ρ := by
  let b := samBallRadius lam η ρ; have hb_pos : 0 < b := samBallRadius_pos (hlam_pos 0) hρ hη_pos
  by_cases hex : ∃ s ≤ t, ‖samGradIter lam η ρ v₀ s‖ ≤ b
  · rcases hex with ⟨s, hst, hs⟩
    exact norm_samGradIter_le_ball_of_le hlam_anti (fun i ↦ (hlam_pos i).le) (hlam_pos 0)
      hρ hη_pos hη_lt hst hs
  · push Not at hex
    have hlog := Real.log_pos ((one_lt_div hb_pos).mpr
      ((hex 0 (Nat.zero_le t)).trans_le (by simpa using hv₀)))
    have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
    have hwl := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
    rw [posPart_of_nonneg hlog.le, div_le_iff₀ hxd] at ht
    have hpow : (1 - η * lam (lastIdx d)) ^ t ≤ b / R := calc
      (1 - η * lam (lastIdx d)) ^ t ≤ (Real.exp (-(η * lam (lastIdx d)))) ^ t :=
        pow_le_pow_left₀ hwl.le (by linarith [Real.add_one_le_exp (-(η * lam (lastIdx d)))]) t
      _ = Real.exp (-(η * lam (lastIdx d) * (t : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (R / b)) := Real.exp_le_exp.mpr (by linarith)
      _ = b / R := by rw [Real.exp_neg, Real.exp_log (div_pos hR hb_pos), inv_div]
    exact ((norm_samGradIter_le_pow_mul_of_forall_gt hlam_anti hlam_pos hρ hη_pos hη_lt
      fun s hs ↦ hex s hs.le).trans (mul_le_mul_of_nonneg_left hv₀ (by positivity))).trans
      ((mul_le_mul_of_nonneg_right hpow hR.le).trans_eq (div_mul_cancel₀ b hR.ne'))

/-- If `v₀ 0 ≠ 0` and `|‖v_t‖ - γ_1| ≥ Δ > 0` for all `t`, then the leading gradient coordinate
`v_{t,1}` never vanishes along the SAM trajectory. -/
theorem samGradIter_zero_ne_zero_of_abs_sub_gamma_ge [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ Δ : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hΔ_pos : 0 < Δ)
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (hΔ : ∀ t : ℕ, Δ ≤ |‖samGradIter lam η ρ v₀ t‖ - samGamma lam η ρ 0|)
    (hv₀_0 : v₀ 0 ≠ 0) (t : ℕ) : samGradIter lam η ρ v₀ t 0 ≠ 0 := by
  induction t with
  | zero => simpa using hv₀_0
  | succ t ih =>
    have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
    rw [samGradIter_succ, samGradStep_apply_eq_gamma ρ _ hw0.ne']
    have hnv : 0 < ‖samGradIter lam η ρ v₀ t‖ := norm_pos_iff.mpr fun h0 ↦ ih (by simp [h0])
    exact mul_ne_zero (mul_ne_zero hw0.ne' (abs_pos.mp (hΔ_pos.trans_le (hΔ t))))
      (div_ne_zero ih hnv.ne')

private lemma transverseSqSum_div_samGradStep_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ R Δ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hΔ_pos : 0 < Δ)
    {v : EuclideanSpace ℝ (Fin d)} (hv_ball : samBallRadius lam η ρ ≤ ‖v‖) (hv_R : ‖v‖ ≤ R)
    (hΔ : Δ ≤ |‖v‖ - samGamma lam η ρ 0|) (hv0 : v 0 ≠ 0) :
    transverseSqSum (samGradStep lam η ρ v) / (samGradStep lam η ρ v 0) ^ 2 ≤
      (2 * R / Δ) ^ 2 * (transverseSqSum v / (v 0) ^ 2) := by
  have hnv : 0 < ‖v‖ := (samBallRadius_pos (hlam_pos 0) hρ hη_pos).trans_le hv_ball
  have hw0 := half_lt_one_sub_eta_lam hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hb_eq := samBallRadius_eq_mul_samGamma ρ (by linarith : 1 - η * lam 0 ≠ 0)
  have h2v : samGamma lam η ρ 0 ≤ 2 * ‖v‖ := by nlinarith
  have hden : (Δ / 2) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2) ≤ (samGradStep lam η ρ v 0) ^ 2 := by
    rw [samGradStep_sq_apply ρ v (by linarith)]
    have hΔ_sq : Δ ^ 2 ≤ (‖v‖ - samGamma lam η ρ 0) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hΔ_pos.le hΔ 2
    have h14 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hw0.le 2) hΔ_sq
      (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnum : transverseSqSum (samGradStep lam η ρ v) ≤ R ^ 2 * (transverseSqSum v / ‖v‖ ^ 2) := by
    rw [transverseSqSum_def, transverseSqSum_def, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
    have hgi_nn := samGamma_nonneg hlam_anti (hlam_pos 0) hρ hη_pos hη_lt i
    have hgi_le := samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0)
      hρ hη_pos hη_lt (Fin.zero_le i)
    rw [samGradStep_sq_apply ρ v hwi.ne']
    have hsub := (by nlinarith : (‖v‖ - samGamma lam η ρ i) ^ 2 ≤ ‖v‖ ^ 2).trans
      (pow_le_pow_left₀ (norm_nonneg v) hv_R 2)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (by nlinarith [mul_pos hη_pos (hlam_pos i)])
      hsub (sq_nonneg _) zero_le_one).trans_eq (one_mul _)) (by positivity)
  have hden_pos : 0 < (Δ / 2) ^ 2 * ((v 0) ^ 2 / ‖v‖ ^ 2) := by
    have := sq_pos_of_ne_zero hv0; positivity
  refine (div_le_div₀ (mul_nonneg (sq_nonneg R) (div_nonneg (transverseSqSum_nonneg v)
    (sq_nonneg _))) hnum hden_pos hden).trans_eq ?_
  field_simp [pow_ne_zero 2 hnv.ne', pow_ne_zero 2 hv0, hΔ_pos.ne']

/-- If `‖v₀‖ ≤ R`, `v₀ 0 ≠ 0`, and `|‖v_t‖ - γ_1| ≥ Δ > 0` for all `t`, then at the first hitting
time `T₀ ≤ ⌈[log(R / b)]_+ / (η λ_d)⌉₊` of `{v | ‖v‖ ≤ b}`, the transverse-to-leading squared
gradient ratio satisfies both the multiplicative and logarithmic upper bounds with `⌈T⌉₊`
(`paper.tex:487-500`). -/
theorem exists_first_ball_le_ceil_and_ratio_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ R Δ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hR : 0 < R) (hΔ_pos : 0 < Δ) {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ R)
    (hΔ : ∀ t : ℕ, Δ ≤ |‖samGradIter lam η ρ v₀ t‖ - samGamma lam η ρ 0|) (hv₀_0 : v₀ 0 ≠ 0) :
    let T_ceil := Nat.ceil (posPart (Real.log (R / samBallRadius lam η ρ)) /
      (η * lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩))
    ∃ T₀ : ℕ,
      T₀ ≤ T_ceil ∧ ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ ∧
        (∀ s < T₀, samBallRadius lam η ρ < ‖samGradIter lam η ρ v₀ s‖) ∧
        samGradIter lam η ρ v₀ T₀ 0 ≠ 0 ∧
        transverseSqSum (samGradIter lam η ρ v₀ T₀) / (samGradIter lam η ρ v₀ T₀ 0) ^ 2 ≤
          (2 * R / Δ) ^ (2 * T_ceil) * (transverseSqSum v₀ / (v₀ 0) ^ 2) ∧
        Real.log (transverseSqSum (samGradIter lam η ρ v₀ T₀) /
            (samGradIter lam η ρ v₀ T₀ 0) ^ 2) ≤
          2 * (T_ceil : ℝ) * Real.log (2 * R / Δ) + Real.log (R ^ 2 / (v₀ 0) ^ 2) := by
  classical
  let b := samBallRadius lam η ρ; let T_r := posPart (Real.log (R / b)) / (η * lam (lastIdx d))
  let T_c := Nat.ceil T_r; have hb_pos : 0 < b := samBallRadius_pos (hlam_pos 0) hρ hη_pos
  have hceil := norm_samGradIter_le_ball_of_ge_fastTime hlam_anti hlam_pos hρ hη_pos hη_lt hR hv₀
    (Nat.le_ceil T_r)
  have hex : ∃ t : ℕ, ‖samGradIter lam η ρ v₀ t‖ ≤ b := ⟨T_c, hceil⟩
  let T₀ := Nat.find hex; have hT₀_le : T₀ ≤ T_c := Nat.find_min' hex hceil
  have hfirst : ∀ s < T₀, b < ‖samGradIter lam η ρ v₀ s‖ := fun s hs ↦
    lt_of_not_ge (Nat.find_min hex hs)
  have hcoord := samGradIter_zero_ne_zero_of_abs_sub_gamma_ge hlam_anti hlam_pos hη_pos hη_lt
    hΔ_pos hΔ hv₀_0
  have hnorm_R : ∀ k ≤ T₀, ‖samGradIter lam η ρ v₀ k‖ ≤ R := fun k hk ↦
    (norm_samGradIter_le_pow_mul_of_forall_gt hlam_anti hlam_pos hρ hη_pos hη_lt
      fun s hs ↦ hfirst s (lt_of_lt_of_le hs hk)).trans ((mul_le_mul (pow_le_one₀
        (one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)).le
        (by linarith [mul_pos hη_pos (hlam_pos (lastIdx d))])) hv₀ (norm_nonneg _)
        zero_le_one).trans_eq (one_mul R))
  have hratio_T₀ : ∀ k ≤ T₀,
      transverseSqSum (samGradIter lam η ρ v₀ k) / (samGradIter lam η ρ v₀ k 0) ^ 2 ≤
        (2 * R / Δ) ^ (2 * k) * (transverseSqSum v₀ / (v₀ 0) ^ 2) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < T₀ := Nat.lt_of_succ_le hk; rw [samGradIter_succ]
      refine ((transverseSqSum_div_samGradStep_le hlam_anti hlam_pos hρ hη_pos hη_lt hΔ_pos
        (hfirst k hlt).le (hnorm_R k hlt.le) (hΔ k) (hcoord k)).trans
        (mul_le_mul_of_nonneg_left (ih hlt.le) (by positivity))).trans_eq ?_
      rw [Nat.mul_succ, pow_add]; ring
  have hbase_gt : b < R → 1 < 2 * R / Δ := fun hbR ↦ by
    have hw0 := half_lt_one_sub_eta_lam hlam_anti hη_pos hη_lt (hlam_pos 0) 0
    have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
    have hb_eq := samBallRadius_eq_mul_samGamma ρ (by linarith : 1 - η * lam 0 ≠ 0)
    have h0 := hΔ 0; simp only [samGradIter_zero] at h0
    exact (one_lt_div hΔ_pos).mpr (h0.trans_lt (abs_lt.mpr
      ⟨by nlinarith [norm_nonneg v₀], by nlinarith [norm_nonneg v₀]⟩))
  have hTz : R ≤ b → T_c = 0 := fun hbR ↦ by
    dsimp [T_c, T_r]
    rw [posPart_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hb_pos).mpr hbR)),
      zero_div, Nat.ceil_zero]
  have hpow : (2 * R / Δ) ^ (2 * T₀) ≤ (2 * R / Δ) ^ (2 * T_c) := by
    by_cases hbR : b < R
    · exact pow_le_pow_right₀ (hbase_gt hbR).le (Nat.mul_le_mul_left 2 hT₀_le)
    · push Not at hbR; have h0 := hTz hbR; simp [h0, Nat.eq_zero_of_le_zero (hT₀_le.trans h0.le)]
  have hratio_c := (hratio_T₀ T₀ le_rfl).trans
    (mul_le_mul_of_nonneg_right hpow (div_nonneg (transverseSqSum_nonneg v₀) (sq_nonneg _)))
  have hlog_c : Real.log (transverseSqSum (samGradIter lam η ρ v₀ T₀) /
      (samGradIter lam η ρ v₀ T₀ 0) ^ 2) ≤
      2 * (T_c : ℝ) * Real.log (2 * R / Δ) + Real.log (R ^ 2 / (v₀ 0) ^ 2) := by
    have hv0_sq : 0 < (v₀ 0) ^ 2 := sq_pos_of_ne_zero hv₀_0
    have hlog_R := Real.log_nonneg ((one_le_div hv0_sq).mpr
      ((by linarith [sq_zero_add_transverseSqSum v₀, transverseSqSum_nonneg v₀] :
        (v₀ 0) ^ 2 ≤ ‖v₀‖ ^ 2).trans (pow_le_pow_left₀ (norm_nonneg v₀) hv₀ 2)))
    have ht1 : 0 ≤ 2 * (T_c : ℝ) * Real.log (2 * R / Δ) := by
      by_cases hbR : b < R
      · have := Real.log_pos (hbase_gt hbR); positivity
      · push Not at hbR; simp [hTz hbR]
    rcases eq_or_lt_of_le (div_nonneg (transverseSqSum_nonneg (samGradIter lam η ρ v₀ T₀))
        (sq_nonneg (samGradIter lam η ρ v₀ T₀ 0))) with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · have hQ0 := div_le_div_of_nonneg_right ((transverseSqSum_le_norm_sq v₀).trans
        (pow_le_pow_left₀ (norm_nonneg v₀) hv₀ 2)) hv0_sq.le
      refine (Real.log_le_log hpos (hratio_c.trans
        (mul_le_mul_of_nonneg_left hQ0 (by positivity)))).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  exact ⟨T₀, hT₀_le, Nat.find_spec hex, hfirst, hcoord T₀, hratio_c, hlog_c⟩

/-- Counterexample to the unrounded early-descent ratio and hitting-time claims
(`paper.tex:487-500`): for `d = 2`, `λ = (1, 1/10)`, `η = 1/20`, `ρ = 1`, `R = (10001/10000) b`,
`v₀ = (3/5 R, 4/5 R)`, and `Δ = γ_1 - R > 0`, all standing assumptions and `|‖v_t‖ - γ_1| ≥ Δ`
hold for every `t : ℕ`, yet no `T₀ : ℕ` satisfies `(T₀ : ℝ) ≤ T` with `‖v_{T₀}‖ ≤ b`, and at
`T₀ = 1` the squared ratio strictly exceeds `(2 R / Δ)^{2 T} (v_{0,2}² / v_{0,1}²)`. -/
theorem fast_to_b_unrounded_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ R Δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)),
      Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧ 0 < ρ ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < R ∧ ‖v₀‖ ≤ R ∧ v₀ 0 ≠ 0 ∧ 0 < Δ ∧
        (∀ t : ℕ, Δ ≤ |‖samGradIter lam η ρ v₀ t‖ - samGamma lam η ρ 0|) ∧
        (¬ ∃ T₀ : ℕ,
          (T₀ : ℝ) ≤ posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam 1) ∧
            ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ) ∧
        ‖samGradIter lam η ρ v₀ 1‖ ≤ samBallRadius lam η ρ ∧
        samBallRadius lam η ρ < ‖samGradIter lam η ρ v₀ 0‖ ∧
        transverseSqSum (samGradIter lam η ρ v₀ 1) / (samGradIter lam η ρ v₀ 1 0) ^ 2 >
          (2 * R / Δ) ^ (2 * (posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam 1))) *
            (transverseSqSum v₀ / (v₀ 0) ^ 2) := by
  let lam : Fin 2 → ℝ := ![1, 1 / 10]; let η : ℝ := 1 / 20; let ρ : ℝ := 1
  let R : ℝ := (10001 / 10000) * samBallRadius lam η ρ; let Δ : ℝ := samGamma lam η ρ 0 - R
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5) * R, (4 / 5) * R]
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢; norm_num
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  have hb : samBallRadius lam η ρ = 1 / 20 := by rw [samBallRadius_def]; simp [lam, η, ρ]
  have hg0 : samGamma lam η ρ 0 = 1 / 19 := by rw [samGamma_def]; simp [lam, η, ρ]; norm_num
  have hg1 : samGamma lam η ρ 1 = 1 / 1990 := by rw [samGamma_def]; simp [lam, η, ρ]; norm_num
  have hR : R = 10001 / 200000 := by dsimp [R]; rw [hb]; norm_num
  have hΔ : Δ = 9981 / 3800000 := by dsimp [Δ]; rw [hg0, hR]; norm_num
  have hv₀_n : ‖v₀‖ = R := (sq_eq_sq₀ (norm_nonneg v₀) (by rw [hR]; norm_num)).mp (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring)
  have hv1_0 : samGradIter lam η ρ v₀ 1 0 = (19 / 20) * (R - 1 / 19) * (3 / 5) := by
    rw [samGradIter_succ, samGradIter_zero,
      samGradStep_apply_eq_gamma ρ v₀ (by simp [lam, η]; norm_num), hv₀_n, hg0]
    change (1 - η * lam 0) * (R - 1 / 19) * ((3 / 5) * R / R) = _; rw [hR]; simp [lam, η]; norm_num
  have hv1_1 : samGradIter lam η ρ v₀ 1 1 = (199 / 200) * (R - 1 / 1990) * (4 / 5) := by
    rw [samGradIter_succ, samGradIter_zero,
      samGradStep_apply_eq_gamma ρ v₀ (by simp [lam, η]; norm_num), hv₀_n, hg1]
    change (1 - η * lam 1) * (R - 1 / 1990) * ((4 / 5) * R / R) = _
    rw [hR]; simp [lam, η]; norm_num
  have hv1_b : ‖samGradIter lam η ρ v₀ 1‖ ≤ samBallRadius lam η ρ := by
    have h := sq_le_sq.mp (show ‖samGradIter lam η ρ v₀ 1‖ ^ 2 ≤ (samBallRadius lam η ρ) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hv1_0, hv1_1, hR, hb]; norm_num)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by rw [hb]; norm_num)] at h
  have hT_le : posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam 1) ≤ 1 / 50 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10001 / 10000)
    rw [show R / samBallRadius lam η ρ = 10001 / 10000 by rw [hR, hb]; norm_num,
      posPart_of_nonneg (Real.log_nonneg (by norm_num)),
      show η * lam 1 = 1 / 200 by simp [lam, η]; norm_num]; linarith
  refine ⟨lam, η, ρ, R, Δ, v₀, hlam_anti, by simp [lam]; norm_num, hlam_pos, by norm_num,
    by norm_num, hη_lt, by rw [hR]; norm_num, hv₀_n.le,
    by change (3 / 5 : ℝ) * R ≠ 0; rw [hR]; norm_num, by rw [hΔ]; norm_num, ?_, ?_,
    hv1_b, by rw [samGradIter_zero, hv₀_n, hb, hR]; norm_num, ?_⟩
  · intro t; rcases t with _ | t
    · simp only [samGradIter_zero, hv₀_n]
      rw [abs_of_neg (sub_neg.mpr (by rw [hR, hg0]; norm_num)), neg_sub]
    · have hle := norm_samGradIter_le_ball_of_le hlam_anti (fun i ↦ (hlam_pos i).le) (hlam_pos 0)
        (by norm_num) (by norm_num) hη_lt (Nat.succ_le_succ (Nat.zero_le t)) hv1_b
      rw [abs_of_neg (sub_neg.mpr (hle.trans_lt (by rw [hb, hg0]; norm_num))), neg_sub]
      dsimp [Δ]; linarith [show samBallRadius lam η ρ < R by rw [hb, hR]; norm_num]
  · rintro ⟨T₀, hT₀, hT₀_b⟩
    have h0 : T₀ = 0 :=
      Nat.lt_one_iff.mp (by exact_mod_cast (hT₀.trans_lt (by linarith) : (T₀ : ℝ) < 1))
    subst h0; simp only [samGradIter_zero, hv₀_n] at hT₀_b; rw [hR, hb] at hT₀_b; norm_num at hT₀_b
  · have hf2 : (Finset.univ.filter fun i : Fin 2 ↦ i.val ≠ 0) = {1} := by decide
    have hQ0 : transverseSqSum v₀ / (v₀ 0) ^ 2 = 16 / 9 := by
      rw [transverseSqSum_def, hf2, Finset.sum_singleton]
      change ((4 / 5) * R) ^ 2 / ((3 / 5) * R) ^ 2 = 16 / 9; rw [hR]; norm_num
    have hQ1 : 4 < transverseSqSum (samGradIter lam η ρ v₀ 1) / (samGradIter lam η ρ v₀ 1 0) ^ 2 :=
      by rw [transverseSqSum_def, hf2, Finset.sum_singleton, hv1_1, hv1_0, hR]; norm_num
    have hbnd : 1 ≤ 2 * R / Δ ∧ 2 * R / Δ ≤ 40 := by rw [hR, hΔ]; constructor <;> norm_num
    have h1 := (Real.rpow_le_rpow_of_exponent_le hbnd.1 (by linarith :
      2 * (posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam 1)) ≤ 1 / 25)).trans
      (Real.rpow_le_rpow (by linarith) hbnd.2 (by norm_num : (0 : ℝ) ≤ 1 / 25))
    have h3 : (40 : ℝ) ^ (1 / 25 : ℝ) ≤ 2 := by
      have hp : ((40 : ℝ) ^ (1 / 25 : ℝ)) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (25 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt (by norm_num) (by decide : 25 ≠ 0)]
    nlinarith [hQ0, hQ1, h1.trans h3]
end FastToBall

/-! ### Critical-Sphere Avoidance (`l:far_from_gammaone`) -/

section AvoidGammaOne

/-- Separation margin
`Δ = (Γ(d/2) δ / (4 π^{d/2} (2 γ_1)^{d-1} T₀ A)) ((η λ_d)^{d+3} γ_1^3 / (9 · 6^{d+3} R^3))^{T₀}`
bounding the distance of all gradient iterates `‖v_t‖` from `γ_1` (`paper.tex:572`). -/
noncomputable def samAvoidDelta (d : ℕ) [NeZero d] (lam : Fin d → ℝ) (η ρ R A δ : ℝ) (T₀ : ℕ) : ℝ :=
  (Real.Gamma ((d : ℝ) / 2) * δ /
      (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) * (T₀ : ℝ) * A)) *
    ((η * lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) ^ (d + 3) *
        (samGamma lam η ρ 0) ^ 3 / (9 * 6 ^ (d + 3) * R ^ 3)) ^ T₀

/-- Definitional expansion of `samAvoidDelta`. -/
theorem samAvoidDelta_def (d : ℕ) [NeZero d] (lam : Fin d → ℝ) (η ρ R A δ : ℝ) (T₀ : ℕ) :
    samAvoidDelta d lam η ρ R A δ T₀ =
      (Real.Gamma ((d : ℝ) / 2) * δ /
          (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) * (T₀ : ℝ) * A)) *
        ((η * lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) ^ (d + 3) *
            (samGamma lam η ρ 0) ^ 3 / (9 * 6 ^ (d + 3) * R ^ 3)) ^ T₀ := by rw [samAvoidDelta]

section AvoidHelpers
variable {d : ℕ}

private lemma samGradIter_succ_right (lam : Fin d → ℝ) (η ρ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    samGradIter lam η ρ v₀ (k + 1) = samGradIter lam η ρ (samGradStep lam η ρ v₀) k := by
  induction k with | zero => simp | succ k ih => rw [samGradIter_succ, ih, samGradIter_succ]

private lemma samGradStep_eq_sub_inv_norm_smul (lam : Fin d → ℝ) (η ρ : ℝ) :
    samGradStep lam η ρ = fun u : EuclideanSpace ℝ (Fin d) ↦
      diagCLM (fun i ↦ 1 - η * lam i) u - ‖u‖⁻¹ • diagCLM (fun i ↦ η * ρ * (lam i) ^ 2) u := by
  ext u i; simp only [samGradStep_apply, PiLp.sub_apply, PiLp.smul_apply, diagCLM_apply,
    smul_eq_mul, div_eq_inv_mul]; ring

private lemma measurable_samGradIter (lam : Fin d → ℝ) (η ρ : ℝ) (k : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ samGradIter lam η ρ x k) := by
  have hstep : Measurable (samGradStep lam η ρ) := by
    rw [samGradStep_eq_sub_inv_norm_smul]
    exact (diagCLM (fun i ↦ 1 - η * lam i)).continuous.measurable.sub
      (measurable_norm.inv.smul (diagCLM (fun i ↦ η * ρ * (lam i) ^ 2)).continuous.measurable)
  induction k with
  | zero => exact (show (fun x ↦ samGradIter lam η ρ x 0) = id by ext x i; simp) ▸ measurable_id
  | succ k ih =>
    exact (show (fun x ↦ samGradIter lam η ρ x (k + 1)) =
      samGradStep lam η ρ ∘ (fun x ↦ samGradIter lam η ρ x k) by ext x i; simp) ▸ hstep.comp ih

private lemma ball_lt_gamma_sub_gap [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    let xd := η * lam (lastIdx d)
    samBallRadius lam η ρ < samGamma lam η ρ 0 - xd * samGamma lam η ρ 0 / (2 - xd) := by
  intro xd; have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwl : 1 - η * lam 0 ≤ 1 - xd := by
    linarith [mul_le_mul_of_nonneg_left (hlam_anti (Fin.zero_le (lastIdx d))) hη_pos.le]
  calc
    samBallRadius lam η ρ = (1 - η * lam 0) * samGamma lam η ρ 0 :=
      samBallRadius_eq_mul_samGamma ρ hw0.ne'
    _ ≤ (1 - xd) * samGamma lam η ρ 0 := mul_le_mul_of_nonneg_right hwl hg0.le
    _ < (1 - xd) * (samGamma lam η ρ 0 + xd * samGamma lam η ρ 0 / (2 - xd)) :=
      mul_lt_mul_of_pos_left (by linarith [div_pos (mul_pos hxd hg0) (by linarith : 0 < 2 - xd)])
        (by linarith)
    _ = samGamma lam η ρ 0 - xd * samGamma lam η ρ 0 / (2 - xd) := by
      field_simp [(by linarith : 0 < 2 - xd).ne']; ring

private lemma norm_samGradIter_lt_sub_gap_of_lt [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {x : EuclideanSpace ℝ (Fin d)} (k : ℕ) :
    let xd := η * lam (lastIdx d); let ε := xd * samGamma lam η ρ 0 / (2 - xd)
    ‖x‖ < samGamma lam η ρ 0 + ε → ‖samGradIter lam η ρ x (k + 1)‖ < samGamma lam η ρ 0 - ε := by
  intro xd ε hx
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hε : 0 < ε := div_pos (mul_pos (mul_pos hη_pos (hlam_pos (lastIdx d)))
    (samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0))) (by linarith)
  have hstep : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ < samGamma lam η ρ 0 + ε → ‖samGradStep lam η ρ v‖ < samGamma lam η ρ 0 - ε := by
    intro v hv; by_cases hvb : samBallRadius lam η ρ ≤ ‖v‖
    · refine (norm_samGradStep_le_mul_of_ball_le hlam_anti hlam_pos hρ hη_pos hη_lt hvb).trans_lt
        ((mul_lt_mul_of_pos_left hv (by linarith)).trans_eq ?_)
      dsimp [ε]; field_simp [(by linarith : 0 < 2 - xd).ne']; ring
    · push Not at hvb
      exact (norm_samGradStep_le_ball hlam_anti (fun i ↦ (hlam_pos i).le) (hlam_pos 0)
        hρ hη_pos hη_lt hvb.le).trans_lt (ball_lt_gamma_sub_gap hlam_anti hlam_pos hρ hη_pos hη_lt)
  induction k with
  | zero => simpa using hstep x hx
  | succ k ih => rw [samGradIter_succ]; exact hstep _ (ih.trans (by linarith))

private lemma injOn_samGradStep_gt_gamma [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    Set.InjOn (samGradStep lam η ρ) {v : EuclideanSpace ℝ (Fin d) | samGamma lam η ρ 0 < ‖v‖} := by
  intro v₁ hv₁ v₂ hv₂ hfeq; simp only [Set.mem_ofPred_eq] at hv₁ hv₂
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hr₁ : 0 < ‖v₁‖ := hg0.trans hv₁
  have hwi : ∀ i, 0 < 1 - η * lam i := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0)
  have hfac : ∀ {r : ℝ}, samGamma lam η ρ 0 < r → ∀ i : Fin d,
      0 < (1 - η * lam i) * (r - samGamma lam η ρ i) := fun hr i ↦ mul_pos (hwi i) (by
    linarith [samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le) (hlam_pos 0)
      hρ hη_pos hη_lt (Fin.zero_le i)])
  set y := samGradStep lam η ρ v₁
  have hy_eq : ∀ {v : EuclideanSpace ℝ (Fin d)}, samGamma lam η ρ 0 < ‖v‖ →
      samGradStep lam η ρ v = y →
        ∑ i : Fin d, (y i) ^ 2 / ((1 - η * lam i) * (‖v‖ - samGamma lam η ρ i)) ^ 2 = 1 := by
    intro v hv hy; have hr : 0 < ‖v‖ := hg0.trans hv
    have ht : ∀ i : Fin d, (y i) ^ 2 / ((1 - η * lam i) * (‖v‖ - samGamma lam η ρ i)) ^ 2 =
        (v i) ^ 2 / ‖v‖ ^ 2 := fun i ↦ by
      rw [← hy, samGradStep_apply_eq_gamma ρ v (hwi i).ne']
      field_simp [(hwi i).ne', right_ne_zero_of_mul (hfac hv i).ne', hr.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← Finset.sum_div]
    have hn := EuclideanSpace.norm_sq_eq v; simp only [Real.norm_eq_abs, sq_abs] at hn
    rw [← hn, div_self (pow_ne_zero 2 hr.ne')]
  have hsum1 := hy_eq hv₁ rfl; have hsum2 := hy_eq hv₂ hfeq.symm
  have ⟨i₀, hyi₀⟩ : ∃ i₀ : Fin d, 0 < (y i₀) ^ 2 := by
    have ⟨i₀, hvi₀⟩ : ∃ i₀ : Fin d, v₁ i₀ ≠ 0 :=
      not_forall.mp fun h ↦ (norm_pos_iff.mp hr₁) (by ext i; exact h i)
    refine ⟨i₀, sq_pos_of_ne_zero ?_⟩
    rw [show y = samGradStep lam η ρ v₁ from rfl, samGradStep_apply_eq_gamma ρ v₁ (hwi i₀).ne']
    exact mul_ne_zero (hfac hv₁ i₀).ne' (div_ne_zero hvi₀ hr₁.ne')
  have hstrict : ∀ {a b : ℝ}, samGamma lam η ρ 0 < a → a < b →
      ∑ i : Fin d, (y i) ^ 2 / ((1 - η * lam i) * (b - samGamma lam η ρ i)) ^ 2 <
        ∑ i : Fin d, (y i) ^ 2 / ((1 - η * lam i) * (a - samGamma lam η ρ i)) ^ 2 := fun ha hab ↦
    Finset.sum_lt_sum (fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hfac ha i))
        (pow_le_pow_left₀ (hfac ha i).le (mul_le_mul_of_nonneg_left (by linarith) (hwi i).le) 2))
      ⟨i₀, Finset.mem_univ i₀, div_lt_div_of_pos_left hyi₀ (sq_pos_of_pos (hfac ha i₀))
        (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (by linarith) (hwi i₀)) (hfac ha i₀).le
          (by decide : 2 ≠ 0))⟩
  have hr_eq : ‖v₁‖ = ‖v₂‖ := le_antisymm
    (not_lt.mp fun h ↦ by linarith [hstrict hv₂ h]) (not_lt.mp fun h ↦ by linarith [hstrict hv₁ h])
  ext i; have heq_i := congr_arg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hfeq
  rw [samGradStep_apply_eq_gamma ρ v₁ (hwi i).ne',
    samGradStep_apply_eq_gamma ρ v₂ (hwi i).ne', ← hr_eq] at heq_i
  exact (div_left_inj₀ hr₁.ne').mp (mul_left_cancel₀ (hfac hv₁ i).ne' heq_i)

private noncomputable def samGradFDeriv (lam : Fin d → ℝ) (η ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  diagCLM (fun i ↦ 1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖) +
    ContinuousLinearMap.smulRight (innerSL ℝ v)
      ((‖v‖ ^ 3)⁻¹ • diagCLM (fun i ↦ η * ρ * (lam i) ^ 2) v)

private lemma hasFDerivAt_samGradStep_of_ne_zero (lam : Fin d → ℝ) (η ρ : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    HasFDerivAt (samGradStep lam η ρ) (samGradFDeriv lam η ρ v) v := by
  rw [samGradStep_eq_sub_inv_norm_smul]; have hr_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hinv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖⁻¹)
      ((-(‖v‖ ^ 2)⁻¹) • (‖v‖⁻¹ • innerSL ℝ v)) v :=
    ((hasDerivAt_inv hr_ne).comp_hasFDerivAt v (TauCeti.hasFDerivAt_norm_of_ne hv)).congr_fderiv
      (by ext u; simp [smul_eq_mul])
  refine ((diagCLM (fun i ↦ 1 - η * lam i)).hasFDerivAt.sub
    (hinv.smul (diagCLM (fun i ↦ η * ρ * (lam i) ^ 2)).hasFDerivAt)).congr_fderiv ?_
  ext u i; simp only [samGradFDeriv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, diagCLM_apply, smul_eq_mul]; field_simp [hr_ne]; ring

private lemma det_samGradFDeriv_ge_of_ge_add_gap [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {v : EuclideanSpace ℝ (Fin d)} :
    let xd := η * lam (lastIdx d); let ε := xd * samGamma lam η ρ 0 / (2 - xd)
    samGamma lam η ρ 0 + ε ≤ ‖v‖ → (xd / 6) ^ d ≤ (samGradFDeriv lam η ρ v).det := by
  intro xd ε hv_ge; have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hε : 0 < ε := div_pos (mul_pos hxd hg0) (by linarith)
  have hr : 0 < ‖v‖ := (by positivity : 0 < samGamma lam η ρ 0 + ε).trans_le hv_ge
  let dr : Fin d → ℝ := fun i ↦ 1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖
  have hdr_ge : ∀ i : Fin d, xd / 6 ≤ dr i := fun i ↦ by
    have hwi := half_lt_one_sub_eta_lam hlam_anti hη_pos hη_lt (hlam_pos 0) i
    have hdr_eq : dr i = (1 - η * lam i) * (1 - samGamma lam η ρ i / ‖v‖) := by
      dsimp [dr]; rw [samGamma_def]; field_simp [(by linarith : 0 < 1 - η * lam i).ne', hr.ne']
    have hdiv := (div_le_div_of_nonneg_right (samGamma_antitone hlam_anti (fun j ↦ (hlam_pos j).le)
      (hlam_pos 0) hρ hη_pos hη_lt (Fin.zero_le i)) hr.le).trans
      (div_le_div_of_nonneg_left hg0.le (by positivity) hv_ge)
    have hgap : 1 - samGamma lam η ρ 0 / (samGamma lam η ρ 0 + ε) = xd / 2 := by
      dsimp [ε]; field_simp [(by linarith : 2 - xd ≠ 0), hg0.ne']; ring
    rw [hdr_eq]; linarith [mul_le_mul hwi.le
      (by linarith : xd / 2 ≤ 1 - samGamma lam η ρ i / ‖v‖) (by positivity) (by linarith)]
  have hdr_pos : ∀ i : Fin d, 0 < dr i := fun i ↦ (by positivity : 0 < xd / 6).trans_le (hdr_ge i)
  let w : EuclideanSpace ℝ (Fin d) :=
    diagCLM (fun i ↦ (dr i)⁻¹) ((‖v‖ ^ 3)⁻¹ • diagCLM (fun i ↦ η * ρ * (lam i) ^ 2) v)
  have hfactor : samGradFDeriv lam η ρ v = (diagCLM dr).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ContinuousLinearMap.smulRight (innerSL ℝ v) w) := by
    ext u i; simp only [samGradFDeriv, w, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, diagCLM_apply, smul_eq_mul]
    change dr i * u i + ⟪v, u⟫_ℝ * ((‖v‖ ^ 3)⁻¹ * (η * ρ * (lam i) ^ 2 * v i)) =
      dr i * (u i + ⟪v, u⟫_ℝ * ((dr i)⁻¹ * ((‖v‖ ^ 3)⁻¹ * (η * ρ * (lam i) ^ 2 * v i))))
    field_simp [(hdr_pos i).ne']
  have hdet_eq : (samGradFDeriv lam η ρ v).det = (∏ i : Fin d, dr i) * (1 + ⟪w, v⟫_ℝ) := by
    rw [hfactor]; change LinearMap.det (((diagCLM dr).comp (_ + _)).toLinearMap) = _
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show LinearMap.det ((diagCLM dr : EuclideanSpace ℝ (Fin d) →L[ℝ] _) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = ∏ i : Fin d, dr i by
        rw [diagCLM_def]; exact Matrix.det_toEuclideanCLM_diagonal dr,
      ContinuousLinearMap.det_id_add_smulRight_innerSL_real]
  have hinner_nn : 0 ≤ ⟪w, v⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, w, diagCLM_apply, PiLp.smul_apply, smul_eq_mul]
    have := hdr_pos i
    rw [show v i * ((dr i)⁻¹ * ((‖v‖ ^ 3)⁻¹ * (η * ρ * (lam i) ^ 2 * v i))) =
      (dr i)⁻¹ * (‖v‖ ^ 3)⁻¹ * (η * ρ * (lam i) ^ 2) * (v i) ^ 2 by ring]; positivity
  have hprod_ge : (xd / 6) ^ d ≤ ∏ i : Fin d, dr i :=
    (show (xd / 6) ^ d = ∏ _i : Fin d, (xd / 6) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hxd.le (by norm_num)) fun i _ ↦ hdr_ge i)
  rw [hdet_eq]; exact (mul_one _).symm.le.trans (mul_le_mul hprod_ge (by linarith) zero_le_one
    (Finset.prod_nonneg fun i _ ↦ (hdr_pos i).le))

private lemma volume_preimage_samGradIter_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_sub : ∀ y ∈ S, samGamma lam η ρ 0 -
      (η * lam (lastIdx d) * samGamma lam η ρ 0 / (2 - η * lam (lastIdx d))) ≤ ‖y‖) :
    ∀ k : ℕ, volume {x : EuclideanSpace ℝ (Fin d) | samGradIter lam η ρ x k ∈ S} ≤
      ENNReal.ofReal (((6 / (η * lam (lastIdx d))) ^ d) ^ k) * volume S := by
  let xd := η * lam (lastIdx d); let ε := xd * samGamma lam η ρ 0 / (2 - xd)
  have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hε : 0 < ε := div_pos (mul_pos hxd hg0)
    (by linarith [eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)])
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    let E := {x : EuclideanSpace ℝ (Fin d) | samGradIter lam η ρ x (k + 1) ∈ S}
    let E' := {x : EuclideanSpace ℝ (Fin d) | samGradIter lam η ρ x k ∈ S}
    have hE : MeasurableSet E := (measurable_samGradIter lam η ρ (k + 1)) hS
    have hE_gap : ∀ x ∈ E, samGamma lam η ρ 0 + ε ≤ ‖x‖ := fun x hx ↦ by
      by_contra hlt; push Not at hlt
      have hdrop : ‖samGradIter lam η ρ x (k + 1)‖ < samGamma lam η ρ 0 - ε :=
        norm_samGradIter_lt_sub_gap_of_lt hlam_anti hlam_pos hρ hη_pos hη_lt k hlt
      linarith [hS_sub _ hx]
    have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hE
      (fun x hx ↦ (hasFDerivAt_samGradStep_of_ne_zero lam η ρ
        (norm_pos_iff.mp (by linarith [hE_gap x hx]))).hasFDerivWithinAt)
      ((injOn_samGradStep_gt_gamma hlam_anti hlam_pos hρ hη_pos hη_lt).mono fun x hx ↦
        by simp only [Set.mem_ofPred_eq]; linarith [hE_gap x hx])
    have himg : samGradStep lam η ρ '' E ⊆ E' := by
      rintro _ ⟨x, hx, rfl⟩; simp only [E, E', Set.mem_ofPred_eq] at hx ⊢
      rwa [← samGradIter_succ_right]
    have hdet : ENNReal.ofReal ((xd / 6) ^ d) * volume E ≤ volume E' := by
      rw [← MeasureTheory.setLIntegral_const]
      exact ((MeasureTheory.setLIntegral_mono' hE fun x hx ↦ ENNReal.ofReal_le_ofReal
        ((det_samGradFDeriv_ge_of_ge_add_gap hlam_anti hlam_pos hρ hη_pos hη_lt
          (hE_gap x hx)).trans (le_abs_self _))).trans_eq hjac).trans (measure_mono himg)
    have hinv : ENNReal.ofReal ((6 / xd) ^ d) * ENNReal.ofReal ((xd / 6) ^ d) = 1 := by
      have hxd_ne : xd ≠ 0 := hxd.ne'
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        show (6 / xd) * (xd / 6) = 1 by field_simp [hxd_ne], one_pow, ENNReal.ofReal_one]
    refine ((show volume E = ENNReal.ofReal ((6 / xd) ^ d) *
          (ENNReal.ofReal ((xd / 6) ^ d) * volume E) by rw [← mul_assoc, hinv, one_mul]).le.trans
      (mul_le_mul_of_nonneg_left (hdet.trans ih) zero_le)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ']

private lemma pow_sub_pow_le_mul_pow_pred {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ n : ℕ, a ^ n - b ^ n ≤ (n : ℝ) * (a - b) * a ^ (n - 1)
  | 0 => by simp | 1 => by simp
  | n + 2 => by
    have h1 := mul_le_mul_of_nonneg_left (pow_sub_pow_le_mul_pow_pred hb hba (n + 1)) (hb.trans hba)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba (n + 1)) (sub_nonneg.mpr hba)
    have hl : a ^ (n + 2) - b ^ (n + 2) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    have hr : ((n + 2 : ℕ) : ℝ) * (a - b) * a ^ (n + 2 - 1) =
        a * (((n + 1 : ℕ) : ℝ) * (a - b) * a ^ (n + 1 - 1)) + (a - b) * a ^ (n + 1) := by
      simp only [Nat.add_sub_cancel]; push_cast; ring
    linarith

private lemma volume_closedBall_eq_ofReal [NeZero d] {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) = ENNReal.ofReal
      (r ^ d * (2 * Real.pi ^ ((d : ℝ) / 2) / ((d : ℝ) * Real.Gamma ((d : ℝ) / 2)))) := by
  rw [EuclideanSpace.volume_closedBall]; simp only [Fintype.card_fin]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hgp := Real.Gamma_pos_of_pos (div_pos hd two_pos)
  have hpi : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]; congr 1; ring
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d), hpi,
    Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0)]; congr 2; field_simp [hd.ne', hgp.ne']

private lemma volume_shell_le [NeZero d] {g0 Δ : ℝ} (hg0 : 0 < g0) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ g0) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (g0 + Δ) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (g0 - Δ)) ≤ ENNReal.ofReal
      (4 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * (2 * g0) ^ (d - 1) * Δ) := by
  set B_in := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (g0 - Δ)
  set B_out := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (g0 + Δ)
  have hadd : volume (B_out \ B_in) + volume B_in = volume B_out := by
    rw [← measure_union Set.disjoint_sdiff_left measurableSet_ball, Set.sdiff_union_of_subset
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))]
  let cd := 2 * Real.pi ^ ((d : ℝ) / 2) / ((d : ℝ) * Real.Gamma ((d : ℝ) / 2))
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hgp := Real.Gamma_pos_of_pos (div_pos hd two_pos)
  have hcd : 0 < cd := by dsimp [cd]; positivity
  have hvo := volume_closedBall_eq_ofReal (d := d) (by linarith : 0 ≤ g0 + Δ)
  have hvi : volume B_in = ENNReal.ofReal ((g0 - Δ) ^ d * cd) := by
    rw [show volume B_in = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (g0 - Δ)) by
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall],
      volume_closedBall_eq_ofReal (by linarith)]
  have hdiff : (g0 + Δ) ^ d - (g0 - Δ) ^ d ≤ (d : ℝ) * (2 * Δ) * (2 * g0) ^ (d - 1) := by
    have h1 := pow_sub_pow_le_mul_pow_pred (by linarith) (by linarith : g0 - Δ ≤ g0 + Δ) d
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith : g0 + Δ ≤ 2 * g0) (d - 1))
      (by positivity : 0 ≤ (d : ℝ) * (2 * Δ))
    linarith
  have hS_eq : volume (B_out \ B_in) =
      ENNReal.ofReal (((g0 + Δ) ^ d - (g0 - Δ) ^ d) * cd) := by
    have hsum :
        ENNReal.ofReal (((g0 + Δ) ^ d - (g0 - Δ) ^ d) * cd) + volume B_in = volume B_out := by
      rw [hvi, hvo, ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (by linarith) (by linarith) d)) hcd.le)
        (mul_nonneg (pow_nonneg (by linarith) d) hcd.le)]; congr 1; ring
    exact (ENNReal.add_left_inj (by rw [hvi]; exact ENNReal.ofReal_ne_top)).mp
      (hadd.trans hsum.symm)
  rw [hS_eq]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hdiff hcd.le).trans_eq ?_)
  dsimp [cd]; field_simp [hd.ne', hgp.ne']; ring

private lemma samAvoidDelta_le_gap [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hR_ge : samGamma lam η ρ 0 ≤ R) (hA_pos : 0 < A) (hδ : 0 < δ) (hδ_half : δ < 1 / 2)
    (hA_vol : 1 / 2 < A * (R ^ d * (2 * Real.pi ^ ((d : ℝ) / 2) /
      ((d : ℝ) * Real.Gamma ((d : ℝ) / 2)))))
    (hT₀_ge : 1 ≤ Nat.floor (posPart (Real.log (R / samBallRadius lam η ρ)) /
      (η * lam (lastIdx d)))) :
    samAvoidDelta d lam η ρ R A δ
        (Nat.floor (posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam (lastIdx d)))) ≤
      (η * lam (lastIdx d)) * samGamma lam η ρ 0 / (2 - η * lam (lastIdx d)) := by
  let xd := η * lam (lastIdx d); let g0 := samGamma lam η ρ 0; let b := samBallRadius lam η ρ
  let T₀ := Nat.floor (posPart (Real.log (R / b)) / xd)
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0); have hR_pos := hg0.trans_le hR_ge
  have hb_pos := samBallRadius_pos (hlam_pos 0) hρ hη_pos
  have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hT₀_pos : 0 < (T₀ : ℝ) := by exact_mod_cast hT₀_ge
  have hgp := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos d)) two_pos)
  have hgamma_div : Real.Gamma ((d : ℝ) / 2) / (4 * Real.pi ^ ((d : ℝ) / 2) * A) ≤ R ^ d := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    have hm := mul_le_mul_of_nonneg_right hA_vol.le
      (by positivity : 0 ≤ 2 * (d : ℝ) * Real.Gamma ((d : ℝ) / 2))
    rw [show A * (R ^ d * (2 * Real.pi ^ ((d : ℝ) / 2) / ((d : ℝ) * Real.Gamma ((d : ℝ) / 2)))) *
        (2 * (d : ℝ) * Real.Gamma ((d : ℝ) / 2)) = R ^ d * (4 * Real.pi ^ ((d : ℝ) / 2) * A) by
      field_simp [(by linarith : (d : ℝ) ≠ 0), hgp.ne']; ring] at hm
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hR_le : R ≤ g0 * 3 ^ T₀ := by
    have hlog_le : Real.log (R / b) ≤ (T₀ : ℝ) := by
      have hT₀_1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_ge
      have h1 := (div_le_iff₀ hxd).mp (((div_le_div_of_nonneg_right (le_posPart _)
        hxd.le).trans (Nat.lt_floor_add_one _).le).trans (by linarith : (T₀ : ℝ) + 1 ≤ 2 * T₀))
      nlinarith
    have hdiv : R / b ≤ 3 ^ T₀ := ((Real.exp_log (div_pos hR_pos hb_pos)).symm.le.trans
      ((Real.exp_le_exp.mpr hlog_le).trans_eq (by rw [← Real.exp_nat_mul, mul_one]))).trans
      (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) T₀)
    have hb_le : b ≤ g0 := by
      rw [show b = (1 - η * lam 0) * g0 from samBallRadius_eq_mul_samGamma ρ hw0.ne']
      nlinarith [mul_pos hη_pos (hlam_pos 0)]
    exact ((div_mul_cancel₀ R hb_pos.ne').symm.le.trans
      (mul_le_mul hdiv hb_le hb_pos.le (by positivity))).trans_eq (mul_comm _ _)
  have hpref : Real.Gamma ((d : ℝ) / 2) * δ /
      (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * g0) ^ (d - 1) * (T₀ : ℝ) * A) ≤ g0 * 3 ^ (d * T₀) := by
    rw [show Real.Gamma ((d : ℝ) / 2) * δ /
        (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * g0) ^ (d - 1) * (T₀ : ℝ) * A) =
      (Real.Gamma ((d : ℝ) / 2) / (4 * Real.pi ^ ((d : ℝ) / 2) * A)) *
        (δ / (T₀ : ℝ)) / (2 * g0) ^ (d - 1) by ring]
    have hnum : Real.Gamma ((d : ℝ) / 2) / (4 * Real.pi ^ ((d : ℝ) / 2) * A) * (δ / (T₀ : ℝ)) ≤
        (g0 * 3 ^ T₀) ^ d :=
      ((mul_le_mul hgamma_div ((div_le_one hT₀_pos).mpr
        (by linarith [show (1 : ℝ) ≤ T₀ from by exact_mod_cast hT₀_ge] : δ ≤ (T₀ : ℝ)))
        (by positivity) (by positivity)).trans_eq (mul_one _)).trans
        (pow_le_pow_left₀ hR_pos.le hR_le d)
    refine (div_le_div₀ (by positivity) hnum (by positivity)
      (pow_le_pow_left₀ hg0.le (by linarith : g0 ≤ 2 * g0) (d - 1))).trans_eq ?_
    rw [mul_pow, ← pow_mul, Nat.mul_comm T₀ d, show g0 ^ d = g0 * g0 ^ (d - 1) by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (NeZero.pos d)]]
    dsimp [g0]; field_simp [hg0.ne']
  have hpow : (xd ^ (d + 3) * g0 ^ 3 / (9 * 6 ^ (d + 3) * R ^ 3)) ^ T₀ ≤
      xd / (2 * 3 ^ (d * T₀)) := by
    have hbase : xd ^ (d + 3) * g0 ^ 3 / (9 * 6 ^ (d + 3) * R ^ 3) ≤ xd / 6 ^ d := by
      have hnum := mul_le_mul ((pow_le_pow_of_le_one hxd.le (by linarith)
        (by omega : 1 ≤ d + 3)).trans_eq (pow_one xd)) (pow_le_pow_left₀ hg0.le hR_ge 3)
        (by positivity) hxd.le
      have hden := mul_le_mul_of_nonneg_right (by
        linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (by omega : d ≤ d + 3),
          show (0 : ℝ) < 6 ^ d by positivity] : (6 : ℝ) ^ d ≤ 9 * 6 ^ (d + 3))
        (by positivity : 0 ≤ R ^ 3)
      exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
        (by field_simp [hR_pos.ne'])
    have hp : (xd ^ (d + 3) * g0 ^ 3 / (9 * 6 ^ (d + 3) * R ^ 3)) ^ T₀ ≤
        xd ^ T₀ / (6 : ℝ) ^ (d * T₀) := by
      simpa only [div_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) hbase T₀
    have h6s : 2 * 3 ^ (d * T₀) ≤ (6 : ℝ) ^ (d * T₀) := by
      rw [show (6 : ℝ) ^ (d * T₀) = 2 ^ (d * T₀) * 3 ^ (d * T₀) by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right ((pow_one 2).symm.le.trans
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_pos (NeZero.pos d) hT₀_ge))) (by positivity)
    exact hp.trans (div_le_div₀ hxd.le ((pow_le_pow_of_le_one hxd.le (by linarith)
      hT₀_ge).trans_eq (pow_one xd)) (by positivity) h6s)
  exact ((samAvoidDelta_def d lam η ρ R A δ T₀).le.trans
    (mul_le_mul hpref hpow (by positivity) (by positivity))).trans (by
      rw [show g0 * 3 ^ (d * T₀) * (xd / (2 * 3 ^ (d * T₀))) = xd * g0 / 2 by
        field_simp [show (3 : ℝ) ^ (d * T₀) ≠ 0 by positivity]]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

private lemma log_inv_samAvoidDelta_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hR_ge : samGamma lam η ρ 0 ≤ R) (hA_pos : 0 < A) (hδ : 0 < δ) {T₀ : ℕ} (hT₀_ge : 1 ≤ T₀)
    (hT₀_le : (T₀ : ℝ) ≤ posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam (lastIdx d))) :
    Real.log (1 / samAvoidDelta d lam η ρ R A δ T₀) ≤
      posPart (Real.log (R / samBallRadius lam η ρ)) *
          Real.log (9 * 6 ^ (d + 3) * R ^ 3 /
            ((η * lam (lastIdx d)) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam (lastIdx d)) +
        Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
          posPart (Real.log (R / samBallRadius lam η ρ)) * A /
            (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam (lastIdx d)))) := by
  let xd := η * lam (lastIdx d); let g0 := samGamma lam η ρ 0; let b := samBallRadius lam η ρ
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0); have hR_pos := hg0.trans_le hR_ge
  have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hT₀_pos : 0 < (T₀ : ℝ) := by exact_mod_cast hT₀_ge
  have hgp := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos d)) two_pos)
  let M := 9 * 6 ^ (d + 3) * R ^ 3 / (xd ^ (d + 3) * g0 ^ 3)
  have hM_gt : 1 < M := by
    dsimp [M]; rw [one_lt_div (by positivity)]
    have h6 : (1 : ℝ) < 9 * 6 ^ (d + 3) := by
      linarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6) : (1 : ℝ) ≤ 6 ^ (d + 3))]
    exact (mul_le_mul (pow_le_one₀ hxd.le (by linarith)) (pow_le_pow_left₀ hg0.le hR_ge 3)
      (by positivity) zero_le_one).trans_lt
      (by linarith [mul_lt_mul_of_pos_right h6 (by positivity : 0 < R ^ 3)])
  let C := 4 * Real.pi ^ ((d : ℝ) / 2) * (2 * g0) ^ (d - 1) * A / (Real.Gamma ((d : ℝ) / 2) * δ)
  have hC : 0 < C := by dsimp [C]; positivity
  rw [show 1 / samAvoidDelta d lam η ρ R A δ T₀ = (C * (T₀ : ℝ)) * M ^ T₀ by
        dsimp [C, M, xd, g0]; rw [samAvoidDelta_def, one_div, mul_inv, inv_div, ← inv_pow, inv_div]
        ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, add_comm]
  refine add_le_add ?_ (Real.log_le_log (by positivity) ?_)
  · simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hT₀_le (Real.log_pos hM_gt).le
  · rw [show 4 * Real.pi ^ ((d : ℝ) / 2) * (2 * g0) ^ (d - 1) * posPart (Real.log (R / b)) * A /
        (Real.Gamma ((d : ℝ) / 2) * δ * xd) = C * (posPart (Real.log (R / b)) / xd) by
      dsimp [C]; field_simp [hgp.ne', hδ.ne', hxd.ne']]
    exact mul_le_mul_of_nonneg_left hT₀_le hC.le

private lemma avoid_step_real_le [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hR_ge : samGamma lam η ρ 0 ≤ R) (hA_pos : 0 < A) (hδ : 0 < δ) {T₀ : ℕ} (hT₀_ge : 1 ≤ T₀) :
    let xd := η * lam (lastIdx d); let g0 := samGamma lam η ρ 0
    ((T₀ : ℝ) + 1) * (A * ((6 / xd) ^ d) ^ T₀) *
      (4 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * (2 * g0) ^ (d - 1) *
        samAvoidDelta d lam η ρ R A δ T₀) ≤ δ := by
  intro xd g0; have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hR_pos := hg0.trans_le hR_ge; have hxd := mul_pos hη_pos (hlam_pos (lastIdx d))
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) (lastIdx d)
  have hT₀_pos : 0 < (T₀ : ℝ) := by exact_mod_cast hT₀_ge
  have hgp := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos d)) two_pos)
  let C := 4 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * (2 * g0) ^ (d - 1)
  let M := 9 * 6 ^ (d + 3) * R ^ 3 / (xd ^ (d + 3) * g0 ^ 3)
  let M_inv := xd ^ (d + 3) * g0 ^ 3 / (9 * 6 ^ (d + 3) * R ^ 3)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbase : 2 ≤ 9 * 6 ^ 3 * R ^ 3 / (xd ^ 3 * g0 ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hp : xd ^ 3 * g0 ^ 3 ≤ 1 * R ^ 3 := mul_le_mul (pow_le_one₀ hxd.le (by linarith))
      (pow_le_pow_left₀ hg0.le hR_ge 3) (by positivity) zero_le_one
    linarith [pow_pos hR_pos 3]
  have hextra : 2 ≤ (9 * 6 ^ 3 * R ^ 3 / (xd ^ 3 * g0 ^ 3)) ^ T₀ :=
    ((pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hT₀_ge)).trans
      (pow_le_pow_left₀ (by norm_num) hbase T₀)
  have hJ : ((6 / xd) ^ d) ^ T₀ * (9 * 6 ^ 3 * R ^ 3 / (xd ^ 3 * g0 ^ 3)) ^ T₀ = M ^ T₀ := by
    dsimp [M]; rw [← mul_pow]; congr 1; rw [div_pow, pow_add, pow_add]
    field_simp [hxd.ne', hg0.ne']
  have hfac : ((T₀ : ℝ) + 1) * ((6 / xd) ^ d) ^ T₀ ≤ (T₀ : ℝ) * M ^ T₀ := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [show (1 : ℝ) ≤ T₀ from by exact_mod_cast hT₀_ge] : (T₀ : ℝ) + 1 ≤ 2 * T₀)
      (by positivity)).trans ?_
    rw [show (2 * (T₀ : ℝ)) * ((6 / xd) ^ d) ^ T₀ = (T₀ : ℝ) * (((6 / xd) ^ d) ^ T₀ * 2) by ring,
      ← hJ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hextra (by positivity)) hT₀_pos.le
  have hΔ_eq : samAvoidDelta d lam η ρ R A δ T₀ = (δ / (C * (T₀ : ℝ) * A)) * M_inv ^ T₀ := by
    dsimp [C, M_inv, xd, g0]; rw [samAvoidDelta_def]
    have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2g : (2 * samGamma lam η ρ 0) ^ (d - 1) ≠ 0 := by positivity
    congr 1; field_simp [hgp.ne', hT₀_pos.ne', hA_pos.ne', hpi, h2g]
  have hexact : (T₀ : ℝ) * M ^ T₀ * A * (C * samAvoidDelta d lam η ρ R A δ T₀) = δ := by
    have hMM : M * M_inv = 1 := by
      dsimp [M, M_inv]
      rw [div_mul_div_comm, mul_comm (9 * 6 ^ (d + 3) * R ^ 3), div_self (by positivity)]
    rw [hΔ_eq, show (T₀ : ℝ) * M ^ T₀ * A * (C * ((δ / (C * (T₀ : ℝ) * A)) * M_inv ^ T₀)) =
      ((T₀ : ℝ) * A * C * (δ / (C * (T₀ : ℝ) * A))) * (M * M_inv) ^ T₀ by rw [mul_pow]; ring,
      hMM, one_pow, mul_one]; field_simp [hT₀_pos.ne', hA_pos.ne', hC.ne']
  have hΔ_pos : 0 < samAvoidDelta d lam η ρ R A δ T₀ := by rw [samAvoidDelta_def]; positivity
  exact ((mul_le_mul_of_nonneg_right hfac
    (by positivity : 0 ≤ A * (C * samAvoidDelta d lam η ρ R A δ T₀))).trans_eq' (by ring)).trans_eq
    ((by ring : (T₀ : ℝ) * M ^ T₀ * (A * (C * samAvoidDelta d lam η ρ R A δ T₀)) =
      (T₀ : ℝ) * M ^ T₀ * A * (C * samAvoidDelta d lam η ρ R A δ T₀)).trans hexact)
end AvoidHelpers

/-- Joint critical-sphere avoidance with an event `E ⊆ {ω | ‖v₀ ω‖ ≤ R}` of complement
probability at most `δ`: yields the sharp union bound `ℙ(E ∩ {∀ t, |‖v_t‖ - γ_1| ≥ Δ}) ≥ 1 - 2 δ`
without double-counting `{ω | R < ‖v₀ ω‖}` (`paper.tex:561-580, 1455-1458`). -/
theorem prob_mem_and_forall_abs_norm_sub_gamma_ge {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF v₀ ℙ)
    {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hR_ge : samGamma lam η ρ 0 ≤ R) (hδ : 0 < δ)
    {E : Set Ω} (hE_nm : NullMeasurableSet E ℙ) (hE_ball : ∀ ω ∈ E, ‖v₀ ω‖ ≤ R)
    (hE_compl : (ℙ Eᶜ).toReal ≤ δ)
    (hpdf : ∀ᵐ x ∂volume, pdf v₀ ℙ volume x ≤ ENNReal.ofReal A) :
    let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
    ∃ T₀ : ℕ,
      1 ≤ T₀ ∧
        (T₀ : ℝ) ≤ posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam last) ∧
        0 < samAvoidDelta d lam η ρ R A δ T₀ ∧
        1 - 2 * δ ≤ (ℙ (E ∩ {ω | ∀ t : ℕ,
          samAvoidDelta d lam η ρ R A δ T₀ ≤
            |‖samGradIter lam η ρ (v₀ ω) t‖ - samGamma lam η ρ 0|})).toReal ∧
        Real.log (1 / samAvoidDelta d lam η ρ R A δ T₀) ≤
          posPart (Real.log (R / samBallRadius lam η ρ)) *
              Real.log (9 * 6 ^ (d + 3) * R ^ 3 /
                ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
            Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
              posPart (Real.log (R / samBallRadius lam η ρ)) * A /
                (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last))) := by
  have := hHasPDF
  intro last; let xd := η * lam last; let g0 := samGamma lam η ρ 0; let b := samBallRadius lam η ρ
  have hg0 := samGamma_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0); have hR_pos := hg0.trans_le hR_ge
  have hb_pos := samBallRadius_pos (hlam_pos 0) hρ hη_pos
  have hxd := mul_pos hη_pos (hlam_pos last)
  have hxd_half := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) last
  have hw0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hb_eq : b = (1 - η * lam 0) * g0 := samBallRadius_eq_mul_samGamma ρ hw0.ne'
  have hA_pos : 0 < A := by
    by_contra hA_le; push Not at hA_le
    have hz : ∀ᵐ x ∂volume, pdf v₀ ℙ volume x = 0 := hpdf.mono fun x hx ↦ by
      rw [ENNReal.ofReal_of_nonpos hA_le, nonpos_iff_eq_zero] at hx; exact hx
    have hu := MeasureTheory.pdf.lintegral_eq_measure_univ (X := v₀) (ℙ := ℙ) (μ := volume)
    rw [measure_univ, lintegral_congr_ae hz, lintegral_zero] at hu; exact zero_ne_one hu
  have hlog_ge : xd ≤ Real.log (R / b) := by
    have h1x : 1 - η * lam 0 ≤ Real.exp (-(η * lam 0)) := by
      linarith [Real.add_one_le_exp (-(η * lam 0))]
    have h2 : Real.exp (η * lam 0) ≤ 1 / (1 - η * lam 0) := (le_div_iff₀ hw0).mpr
      ((mul_le_mul_of_nonneg_left h1x (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
    have h3 : 1 / (1 - η * lam 0) ≤ R / b := by
      dsimp only [b] at hb_eq; rw [div_le_div_iff₀ hw0 hb_pos, hb_eq]; nlinarith
    exact (mul_le_mul_of_nonneg_left (hlam_anti (Fin.zero_le last)) hη_pos.le).trans
      ((Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (h2.trans h3)))
  let T_real := posPart (Real.log (R / b)) / xd
  have hT_ge : 1 ≤ T_real := by
    dsimp [T_real]; rw [posPart_of_nonneg (hxd.le.trans hlog_ge), one_le_div hxd]; exact hlog_ge
  let T₀ := Nat.floor T_real; have hT₀_ge : 1 ≤ T₀ := Nat.le_floor (by exact_mod_cast hT_ge)
  have hT₀_le : (T₀ : ℝ) ≤ T_real := Nat.floor_le (by linarith)
  let Δ := samAvoidDelta d lam η ρ R A δ T₀
  have hgp := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos d)) two_pos)
  refine ⟨T₀, hT₀_ge, hT₀_le, ?_, ?_,
    log_inv_samAvoidDelta_le hlam_anti hlam_pos hρ hη_pos hη_lt hR_ge hA_pos hδ hT₀_ge hT₀_le⟩
  · rw [samAvoidDelta_def]; positivity
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact (by linarith : 1 - 2 * δ ≤ 0).trans ENNReal.toReal_nonneg
  · push Not at hδ_half; let ε := xd * g0 / (2 - xd); let μ₀ := Measure.map v₀ ℙ
    have hε_lt : ε < g0 := by dsimp [ε]; rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hae := MeasureTheory.HasPDF.aemeasurable v₀ ℙ volume
    have htail : (ℙ {ω | R < ‖v₀ ω‖}).toReal ≤ δ :=
      (ENNReal.toReal_mono (measure_ne_top ℙ _)
        (measure_mono (show {ω | R < ‖v₀ ω‖} ⊆ Eᶜ from fun ω hω hmem ↦
          not_lt.mpr (hE_ball ω hmem) hω))).trans hE_compl
    have hB : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      measurableSet_closedBall
    have hmap_b : ℙ {ω : Ω | ‖v₀ ω‖ ≤ R} = μ₀ (Metric.closedBall 0 R) :=
      (show {ω : Ω | ‖v₀ ω‖ ≤ R} = v₀ ⁻¹' Metric.closedBall 0 R by
        ext ω; simp [Metric.mem_closedBall, dist_zero_right]) ▸
      (Measure.map_apply_of_aemeasurable hae hB).symm
    have hmap_t : ℙ {ω : Ω | R < ‖v₀ ω‖} = μ₀ (Metric.closedBall 0 R)ᶜ :=
      (show {ω : Ω | R < ‖v₀ ω‖} = v₀ ⁻¹' (Metric.closedBall 0 R)ᶜ by
        ext ω; simp [Metric.mem_closedBall, dist_zero_right]) ▸
      (Measure.map_apply_of_aemeasurable hae hB.compl).symm
    have hμ₀_1 : μ₀ Set.univ = 1 := by
      dsimp [μ₀]
      rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hμ₀_A : ∀ {F : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet F →
        μ₀ F ≤ ENNReal.ofReal A * volume F := fun hF ↦ by
      dsimp [μ₀]
      rw [MeasureTheory.map_eq_setLIntegral_pdf v₀ ℙ volume hF, ← MeasureTheory.setLIntegral_const]
      exact MeasureTheory.setLIntegral_mono_ae' hF (hpdf.mono fun _ hx _ ↦ hx)
    have hA_vol : 1 / 2 < A * (R ^ d * (2 * Real.pi ^ ((d : ℝ) / 2) /
        ((d : ℝ) * Real.Gamma ((d : ℝ) / 2)))) := by
      have h1 : (ℙ {ω : Ω | ‖v₀ ω‖ ≤ R}).toReal + (ℙ {ω : Ω | R < ‖v₀ ω‖}).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top ℙ _) (measure_ne_top ℙ _), hmap_b, hmap_t,
          measure_add_measure_compl hB, hμ₀_1, ENNReal.toReal_one]
      have hpb := hμ₀_A hB
      rw [← hmap_b, volume_closedBall_eq_ofReal hR_pos.le, ← ENNReal.ofReal_mul hA_pos.le] at hpb
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpb
      rw [ENNReal.toReal_ofReal (by positivity)] at hle; linarith
    have hΔ_le := samAvoidDelta_le_gap hlam_anti hlam_pos hρ hη_pos hη_lt hR_ge hA_pos hδ
      hδ_half hA_vol hT₀_ge
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (g0 + Δ) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (g0 - Δ)
    have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
    have hS_sub : ∀ y ∈ S, g0 - ε ≤ ‖y‖ := fun y ⟨_, hy⟩ ↦ by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hy; linarith
    let G := {x : EuclideanSpace ℝ (Fin d) | ∀ t : ℕ, Δ ≤ |‖samGradIter lam η ρ x t‖ - g0|}
    have hG : MeasurableSet G :=
      (show G = ⋂ t : ℕ, (fun x ↦ |‖samGradIter lam η ρ x t‖ - g0|) ⁻¹' Set.Ici Δ by
        ext x; simp [G]) ▸ MeasurableSet.iInter fun t ↦ measurableSet_Ici.preimage
        (continuous_abs.measurable.comp
          ((measurable_samGradIter lam η ρ t).norm.sub measurable_const))
    let Pre : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ {x : EuclideanSpace ℝ (Fin d) | samGradIter lam η ρ x k ∈ S}
    let U := ⋃ k ∈ Finset.range (T₀ + 1), Pre k
    have hU : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun k _ ↦ (measurable_samGradIter lam η ρ k) hS
    have hPre_le : ∀ k ∈ Finset.range (T₀ + 1),
        μ₀ (Pre k) ≤ ENNReal.ofReal (A * ((6 / xd) ^ d) ^ T₀) * volume S := fun k hk ↦ by
      have hp : ((6 / xd) ^ d) ^ k ≤ ((6 / xd) ^ d) ^ T₀ := pow_le_pow_right₀
        (one_le_pow₀ ((one_le_div hxd).mpr (by linarith)))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact ((hμ₀_A ((measurable_samGradIter lam η ρ k) hS)).trans
        (mul_le_mul_of_nonneg_left (volume_preimage_samGradIter_le hlam_anti hlam_pos hρ hη_pos
          hη_lt hS hS_sub k) zero_le)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hp) zero_le) zero_le).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul hA_pos.le]))
    have hunion : μ₀ U ≤ ENNReal.ofReal δ := by
      have hsum : μ₀ U ≤
          ENNReal.ofReal ((T₀ : ℝ) + 1) * (ENNReal.ofReal (A * ((6 / xd) ^ d) ^ T₀) * volume S) :=
        ((MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hPre_le)).trans_eq
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              congr 1; rw [← Nat.cast_add_one, ENNReal.ofReal_natCast])
      have hvol_S := volume_shell_le (d := d) hg0 (by rw [samAvoidDelta_def]; positivity)
        (hΔ_le.trans hε_lt.le)
      have hreal := avoid_step_real_le hlam_anti hlam_pos hρ hη_pos hη_lt hR_ge hA_pos hδ hT₀_ge
      refine (hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol_S zero_le)
        zero_le)).trans ((le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal hreal))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hEG_compl : (E ∩ v₀ ⁻¹' G)ᶜ ⊆ Eᶜ ∪ v₀ ⁻¹' U := by
      intro ω hω
      by_cases hEω : ω ∈ E
      · refine Or.inr ?_
        have hnotG : v₀ ω ∉ G := fun hg ↦ hω ⟨hEω, hg⟩
        simp only [G, Set.mem_ofPred_eq, not_forall, not_le] at hnotG
        rcases hnotG with ⟨t, ht⟩
        have hx_S : samGradIter lam η ρ (v₀ ω) t ∈ S := by
          rw [abs_lt] at ht
          exact ⟨by simp [Metric.mem_closedBall, dist_zero_right]; linarith,
            by simp [Metric.mem_ball, dist_zero_right]; linarith⟩
        have ht_lt : t < T₀ + 1 := by
          by_contra hge; push Not at hge
          have hle_b := norm_samGradIter_le_ball_of_ge_fastTime hlam_anti hlam_pos hρ hη_pos hη_lt
            hR_pos (hE_ball ω hEω) ((Nat.lt_floor_add_one T_real).le.trans (by exact_mod_cast hge))
          linarith [ball_lt_gamma_sub_gap hlam_anti hlam_pos hρ hη_pos hη_lt, hS_sub _ hx_S]
        exact Set.mem_biUnion (Finset.mem_range.mpr ht_lt) hx_S
      · exact Or.inl hEω
    have hcompl_le : ℙ (E ∩ v₀ ⁻¹' G)ᶜ ≤ ENNReal.ofReal (2 * δ) := by
      have hE_enn : ℙ Eᶜ ≤ ENNReal.ofReal δ :=
        (ENNReal.ofReal_toReal (measure_ne_top ℙ _)).symm.le.trans
          (ENNReal.ofReal_le_ofReal hE_compl)
      have hU_enn : ℙ (v₀ ⁻¹' U) ≤ ENNReal.ofReal δ := by
        rwa [← Measure.map_apply_of_aemeasurable hae hU]
      refine ((measure_mono hEG_compl).trans (measure_union_le _ _)).trans
        ((add_le_add hE_enn hU_enn).trans_eq ?_)
      rw [← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; ring
    have hEG_nm : NullMeasurableSet (E ∩ v₀ ⁻¹' G) ℙ :=
      hE_nm.inter (hae.nullMeasurable hG)
    have hsum_EG : (ℙ (E ∩ v₀ ⁻¹' G)).toReal + (ℙ (E ∩ v₀ ⁻¹' G)ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ℙ _) (measure_ne_top ℙ _),
        measure_add_measure_compl₀ hEG_nm, measure_univ, ENNReal.toReal_one]
    have hctr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le
    rw [ENNReal.toReal_ofReal (by positivity)] at hctr
    exact (by linarith : 1 - 2 * δ ≤ (ℙ (E ∩ v₀ ⁻¹' G)).toReal)

/-- Joint critical-sphere avoidance for any radius `R` and event `E ⊆ {ω | ‖v₀ ω‖ ≤ R}`, obtained
by applying `prob_mem_and_forall_abs_norm_sub_gamma_ge` at `R' = max R γ_1`. -/
theorem prob_mem_and_forall_abs_norm_sub_gamma_ge_max {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF v₀ ℙ)
    {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hδ : 0 < δ) {E : Set Ω} (hE_nm : NullMeasurableSet E ℙ) (hE_ball : ∀ ω ∈ E, ‖v₀ ω‖ ≤ R)
    (hE_compl : (ℙ Eᶜ).toReal ≤ δ)
    (hpdf : ∀ᵐ x ∂volume, pdf v₀ ℙ volume x ≤ ENNReal.ofReal A) :
    let R' := max R (samGamma lam η ρ 0)
    let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
    ∃ T₀ : ℕ,
      1 ≤ T₀ ∧
        (T₀ : ℝ) ≤ posPart (Real.log (R' / samBallRadius lam η ρ)) / (η * lam last) ∧
        0 < samAvoidDelta d lam η ρ R' A δ T₀ ∧
        1 - 2 * δ ≤ (ℙ (E ∩ {ω | ∀ t : ℕ,
          samAvoidDelta d lam η ρ R' A δ T₀ ≤
            |‖samGradIter lam η ρ (v₀ ω) t‖ - samGamma lam η ρ 0|})).toReal ∧
        Real.log (1 / samAvoidDelta d lam η ρ R' A δ T₀) ≤
          posPart (Real.log (R' / samBallRadius lam η ρ)) *
              Real.log (9 * 6 ^ (d + 3) * R' ^ 3 /
                ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
            Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
              posPart (Real.log (R' / samBallRadius lam η ρ)) * A /
                (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last))) :=
  prob_mem_and_forall_abs_norm_sub_gamma_ge hHasPDF hlam_anti hlam_pos hρ hη_pos hη_lt
    (le_max_right R _) hδ hE_nm (fun ω hω ↦ (hE_ball ω hω).trans (le_max_left R _)) hE_compl hpdf

/-- If `v₀` has Lebesgue density bounded a.e. by `A`, `ℙ(‖v₀‖ > R) ≤ δ` with `δ > 0` and
`R ≥ γ_1`, then there exists an integer `T₀` with `1 ≤ T₀ ≤ [log(R / b)]_+ / (η λ_d)` such that
`Δ = samAvoidDelta d lam η ρ R A δ T₀ > 0`, `ℙ(∀ t, |‖v_t‖ - γ_1| ≥ Δ) ≥ 1 - 2 δ`, and
`log(1 / Δ)` satisfies the upper bound of `paper.tex:561-580`. -/
theorem prob_forall_abs_norm_sub_gamma_ge {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF v₀ ℙ)
    {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hR_ge : samGamma lam η ρ 0 ≤ R) (hδ : 0 < δ)
    (htail : (ℙ {ω | R < ‖v₀ ω‖}).toReal ≤ δ)
    (hpdf : ∀ᵐ x ∂volume, pdf v₀ ℙ volume x ≤ ENNReal.ofReal A) :
    let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
    ∃ T₀ : ℕ,
      1 ≤ T₀ ∧
        (T₀ : ℝ) ≤ posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam last) ∧
        0 < samAvoidDelta d lam η ρ R A δ T₀ ∧
        1 - 2 * δ ≤ (ℙ {ω | ∀ t : ℕ,
          samAvoidDelta d lam η ρ R A δ T₀ ≤
            |‖samGradIter lam η ρ (v₀ ω) t‖ - samGamma lam η ρ 0|}).toReal ∧
        Real.log (1 / samAvoidDelta d lam η ρ R A δ T₀) ≤
          posPart (Real.log (R / samBallRadius lam η ρ)) *
              Real.log (9 * 6 ^ (d + 3) * R ^ 3 /
                ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
            Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
              posPart (Real.log (R / samBallRadius lam η ρ)) * A /
                (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last))) := by
  have := hHasPDF
  intro last
  have hae := MeasureTheory.HasPDF.aemeasurable v₀ ℙ volume
  have hE_nm : NullMeasurableSet {ω : Ω | ‖v₀ ω‖ ≤ R} ℙ :=
    (show {ω : Ω | ‖v₀ ω‖ ≤ R} = v₀ ⁻¹' Metric.closedBall 0 R by
      ext ω; simp [Metric.mem_closedBall, dist_zero_right]) ▸
    hae.nullMeasurable measurableSet_closedBall
  have hE_compl : (ℙ {ω : Ω | ‖v₀ ω‖ ≤ R}ᶜ).toReal ≤ δ := by
    simpa only [Set.compl_ofPred, not_le] using htail
  rcases prob_mem_and_forall_abs_norm_sub_gamma_ge hHasPDF hlam_anti hlam_pos hρ hη_pos hη_lt hR_ge
    hδ hE_nm (fun _ h ↦ h) hE_compl hpdf with ⟨T₀, h1, h2, h3, h4, h5⟩
  exact ⟨T₀, h1, h2, h3, h4.trans (ENNReal.toReal_mono (measure_ne_top ℙ _)
    (measure_mono Set.inter_subset_right)), h5⟩

/-- Critical-sphere avoidance for any radius `R`, obtained by applying
`prob_forall_abs_norm_sub_gamma_ge` at the enlarged radius `R' = max R γ_1`. -/
theorem prob_forall_abs_norm_sub_gamma_ge_max {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF v₀ ℙ)
    {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A δ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hδ : 0 < δ) (htail : (ℙ {ω | R < ‖v₀ ω‖}).toReal ≤ δ)
    (hpdf : ∀ᵐ x ∂volume, pdf v₀ ℙ volume x ≤ ENNReal.ofReal A) :
    let R' := max R (samGamma lam η ρ 0)
    let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
    ∃ T₀ : ℕ,
      1 ≤ T₀ ∧
        (T₀ : ℝ) ≤ posPart (Real.log (R' / samBallRadius lam η ρ)) / (η * lam last) ∧
        0 < samAvoidDelta d lam η ρ R' A δ T₀ ∧
        1 - 2 * δ ≤ (ℙ {ω | ∀ t : ℕ,
          samAvoidDelta d lam η ρ R' A δ T₀ ≤
            |‖samGradIter lam η ρ (v₀ ω) t‖ - samGamma lam η ρ 0|}).toReal ∧
        Real.log (1 / samAvoidDelta d lam η ρ R' A δ T₀) ≤
          posPart (Real.log (R' / samBallRadius lam η ρ)) *
              Real.log (9 * 6 ^ (d + 3) * R' ^ 3 /
                ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
            Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
              posPart (Real.log (R' / samBallRadius lam η ρ)) * A /
                (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last))) :=
  prob_forall_abs_norm_sub_gamma_ge hHasPDF hlam_anti hlam_pos hρ hη_pos hη_lt (le_max_right R _)
    hδ ((ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono fun _ hω ↦
      (le_max_left R _).trans_lt hω)).trans htail) hpdf

/-- Counterexample to critical-sphere avoidance (`paper.tex:561-580`) when `0 < R < γ_1`:
for `d = 2`, `λ = (2, 1)`, `η = 1/5`, `ρ = 1`, `R = 10⁻¹² < b = 4/5 < γ_1 = 4/3`, `δ = 1/4`,
and `v₀` uniform on `closedBall 0 R`, `[log(R / b)]_+ / (η λ_2) = 0`, and for every `T₀ ≥ 1`
we have `Δ > γ_1 + R`, so `ℙ(∀ t, |‖v_t‖ - γ_1| ≥ Δ) = 0 < 1 - 2 δ`. -/
theorem far_from_gammaone_small_radius_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ R A δ : ℝ) (ℙ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ℙ ∧
        HasPDF (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ℙ ∧
        Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧ 0 < ρ ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < R ∧ R < samGamma lam η ρ 0 ∧ 0 < A ∧ 0 < δ ∧
        (ℙ {v | R < ‖v‖}).toReal ≤ δ ∧
        (∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal A) ∧
        posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam 1) = 0 ∧
        (∀ T₀ : ℕ, 1 ≤ T₀ →
          (ℙ {v | ∀ t : ℕ, samAvoidDelta 2 lam η ρ R A δ T₀ ≤
            |‖samGradIter lam η ρ v t‖ - samGamma lam η ρ 0|}).toReal < 1 - 2 * δ) := by
  let lam : Fin 2 → ℝ := ![2, 1]; let η : ℝ := 1 / 5; let ρ : ℝ := 1
  let R : ℝ := (1 / 10 : ℝ) ^ 12; let A : ℝ := 1 / (Real.pi * R ^ 2); let δ : ℝ := 1 / 4
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
  let ℙ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.cond volume B
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hvol_B : volume B = ENNReal.ofReal (Real.pi * R ^ 2) := by
    dsimp [B]; rw [volume_closedBall_eq_ofReal (d := 2) hR_pos.le,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_one]; congr 1; ring
  have hvol_ne0 : volume B ≠ 0 := hvol_B ▸ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvol_top : volume B ≠ ⊤ := hvol_B ▸ ENNReal.ofReal_ne_top
  have hunif : MeasureTheory.pdf.IsUniform (id : EuclideanSpace ℝ (Fin 2) → _) B ℙ volume :=
    MeasureTheory.pdf.IsUniform.cond
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hb : samBallRadius lam η ρ = 4 / 5 := by rw [samBallRadius_def]; simp [lam, η, ρ]; norm_num
  have hg0 : samGamma lam η ρ 0 = 4 / 3 := by rw [samGamma_def]; simp [lam, η, ρ]; norm_num
  have hR_lt_b : R < samBallRadius lam η ρ := by rw [hb]; dsimp [R]; norm_num
  have hR_lt_g0 : R < samGamma lam η ρ 0 := by rw [hg0]; dsimp [R]; norm_num
  have htail_zero : ℙ {v | R < ‖v‖} = 0 := by
    have hpre := hunif.measure_preimage (show MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | R < ‖v‖}
      from measurableSet_Ioi.preimage continuous_norm.measurable)
    have hinter : B ∩ {v : EuclideanSpace ℝ (Fin 2) | R < ‖v‖} = ∅ := by
      ext v; simp [B, Metric.mem_closedBall, dist_zero_right]
    rw [Set.preimage_id, hinter, measure_empty, ENNReal.zero_div] at hpre; exact hpre
  have hpdf_bound :
      ∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal A := by
    filter_upwards [hunif.pdf_eq measurableSet_closedBall] with x hx
    rw [hx]; change B.indicator ((volume B)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) x ≤ _
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hvol_B,
        ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < Real.pi * R ^ 2)]
      dsimp [A]; rw [one_div]
    · rw [Set.indicator_of_notMem hxB]; exact zero_le
  refine ⟨lam, η, ρ, R, A, δ, ℙ, hunif.isProbabilityMeasure hvol_ne0 hvol_top,
    hunif.hasPDF hvol_top, hlam_anti, by simp [lam], hlam_pos, by norm_num, by norm_num,
    by simp [lam, η]; norm_num, hR_pos, hR_lt_g0, by dsimp [A]; positivity, by norm_num,
    by rw [htail_zero, ENNReal.toReal_zero]; norm_num, hpdf_bound, ?_, ?_⟩
  · rw [posPart_of_nonpos (Real.log_nonpos (by positivity)
      ((div_le_one (by rw [hb]; norm_num)).mpr hR_lt_b.le)), zero_div]
  · intro T₀ hT₀
    have hΔ_gt : samGamma lam η ρ 0 + R < samAvoidDelta 2 lam η ρ R A δ T₀ := by
      have hfac : (2 : ℝ) * 10 ^ 27 ≤
          ((η * lam 1) ^ 5 * (samGamma lam η ρ 0) ^ 3 / (9 * 6 ^ 5 * R ^ 3)) := by
        rw [show lam 1 = 1 from rfl, hg0]; dsimp [η, R]; norm_num
      have hΔ_eq : samAvoidDelta 2 lam η ρ R A δ T₀ = (R ^ 2 / (32 * (4 / 3) * (T₀ : ℝ))) *
          ((η * lam 1) ^ 5 * (samGamma lam η ρ 0) ^ 3 / (9 * 6 ^ 5 * R ^ 3)) ^ T₀ := by
        rw [samAvoidDelta_def, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
          Real.rpow_one, hg0]; dsimp [A, δ]; congr 1
        field_simp [Real.pi_pos.ne', (show (0 : ℝ) < T₀ by exact_mod_cast hT₀).ne', hR_pos.ne']
        ring
      have hT₀_le : (T₀ : ℝ) ≤ (2 : ℝ) ^ (T₀ - 1) := by exact_mod_cast (by
        simpa [Nat.sub_add_cancel hT₀] using Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := T₀ - 1)) :
        T₀ ≤ 2 ^ (T₀ - 1))
      have hpow_ge : (2 : ℝ) * 10 ^ 27 * (T₀ : ℝ) ≤
          ((η * lam 1) ^ 5 * (samGamma lam η ρ 0) ^ 3 / (9 * 6 ^ 5 * R ^ 3)) ^ T₀ := by
        refine (mul_le_mul_of_nonneg_left (hT₀_le.trans (pow_le_pow_left₀ (by norm_num)
          (by norm_num : (2 : ℝ) ≤ 2 * 10 ^ 27) (T₀ - 1))) (by positivity)).trans ?_
        rw [← pow_succ' ((2 : ℝ) * 10 ^ 27) (T₀ - 1), Nat.sub_add_cancel hT₀]
        exact pow_le_pow_left₀ (by norm_num) hfac T₀
      rw [hΔ_eq]; have hT₀_pos : 0 < (T₀ : ℝ) := by exact_mod_cast hT₀
      have hbig : samGamma lam η ρ 0 + R < R ^ 2 * (2 * 10 ^ 27) / (32 * (4 / 3)) := by
        rw [hg0]; dsimp [R]; norm_num
      exact hbig.trans_le ((show (R ^ 2 / (32 * (4 / 3) * (T₀ : ℝ))) *
        ((2 : ℝ) * 10 ^ 27 * (T₀ : ℝ)) = R ^ 2 * (2 * 10 ^ 27) / (32 * (4 / 3)) by
        field_simp [hT₀_pos.ne']).symm.le.trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity)))
    have hsub : {v : EuclideanSpace ℝ (Fin 2) | ∀ t : ℕ, samAvoidDelta 2 lam η ρ R A δ T₀ ≤
        |‖samGradIter lam η ρ v t‖ - samGamma lam η ρ 0|} ⊆ {v | R < ‖v‖} := by
      intro v hv; simp only [Set.mem_ofPred_eq] at hv ⊢; by_contra hle; push Not at hle
      have h0 := hv 0; simp only [samGradIter_zero] at h0
      have habs : |‖v‖ - samGamma lam η ρ 0| ≤ samGamma lam η ρ 0 + R :=
        abs_le.mpr ⟨by linarith [norm_nonneg v, hR_lt_g0], by linarith [norm_nonneg v, hR_lt_g0]⟩
      linarith
    have hzero : ℙ {v : EuclideanSpace ℝ (Fin 2) | ∀ t : ℕ, samAvoidDelta 2 lam η ρ R A δ T₀ ≤
        |‖samGradIter lam η ρ v t‖ - samGamma lam η ρ 0|} = 0 :=
      le_antisymm ((measure_mono hsub).trans htail_zero.le) zero_le
    rw [hzero, ENNReal.toReal_zero]; dsimp [δ]; norm_num
end AvoidGammaOne
end Papers.arxiv_2210_01513
