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

public import Mathlib.Analysis.Convex.Combination
public import Papers.arxiv_2210_01513.Defs

/-!
# Quadratic Comparison Lemma and One-Step Properties of Quadratic SAM

This module formalizes the technical quadratic comparison lemma (`\label{lemma:compare-quadratics}`)
and all five parts of the one-step structural lemma (`\label{l:one_step}`) for SAM applied to a
diagonal convex quadratic objective, together with monotonicity, positivity, and absorbing-ball
invariance helpers reused throughout the quadratic convergence proof.

## Main declarations

* `Papers.«arxiv-2210.01513».compare_quadratics`: exact equivalence
  `a² (x - α)² > b² (x - β)² ↔ x < (a α + b β) / (a + b)` (`\label{lemma:compare-quadratics}`).
* `Papers.«arxiv-2210.01513».fixed_sq_samGradStep_eq`,
  `Papers.«arxiv-2210.01513».fixed_sq_samStep_quadLoss_eq`: characterization of squared-coordinate
  fixed points as `{0} ∪ ⋃ i, convexHull ℝ {β_i² e_j | β_j = β_i}` (`\label{l:one_step}`, Part 1).
* `Papers.«arxiv-2210.01513».samGradStep_sq_lt_iff`: coordinate magnitude decrease iff `‖v‖ > β_i`
  for `v_i ≠ 0` (`\label{l:one_step}`, Part 2), paired with
  `Papers.«arxiv-2210.01513».not_samGradStep_sq_lt_of_coord_zero_counterexample`.
* `Papers.«arxiv-2210.01513».samGradStep_sq_ratio_gt_iff`: relative first-coordinate growth iff
  `‖v‖ < α_i` (`\label{l:one_step}`, Part 3).
* `Papers.«arxiv-2210.01513».samBeta_antitone`, `Papers.«arxiv-2210.01513».samAlpha_antitone`,
  `Papers.«arxiv-2210.01513».samBeta_zero_le_samAlpha_last`,
  `Papers.«arxiv-2210.01513».samBeta_zero_lt_samAlpha_last`,
  `Papers.«arxiv-2210.01513».samAlpha_zero_eq_samGamma`,
  `Papers.«arxiv-2210.01513».samBeta_zero_le_samBallRadius`: full threshold ordering
  (`\label{l:one_step}`, Part 4).
* `Papers.«arxiv-2210.01513».norm_samGradStep_le_ball`,
  `Papers.«arxiv-2210.01513».norm_samGradIter_le_ball_of_le`: absorbing-ball invariance
  `‖v_t‖ ≤ b → ‖v_{t+1}‖ ≤ b` (`\label{l:one_step}`, Part 5).

## Source correspondence

* Lemma `\label{lemma:compare-quadratics}` (`paper.tex:371-378`): `compare_quadratics`.
* Lemma `\label{l:one_step}`, Part `\label{part:one}` (`paper.tex:401-408`):
  `fixed_sq_samGradStep_eq`, `fixed_sq_samStep_quadLoss_eq`.
* Lemma `\label{l:one_step}`, Part `\label{part:two}` (`paper.tex:409`): `samGradStep_sq_lt_iff`.
* Lemma `\label{l:one_step}`, Part `\label{part:four}` (`paper.tex:410-413`):
  `samGradStep_sq_ratio_gt_iff`.
* Lemma `\label{l:one_step}`, Part `\label{part:five}` (`paper.tex:414`): `samBeta_antitone`,
  `samBeta_zero_le_samAlpha_last`, `samBeta_zero_lt_samAlpha_last`, `samAlpha_antitone`,
  `samAlpha_zero_eq_samGamma`, `samBeta_zero_le_samBallRadius`.
* Lemma `\label{l:one_step}`, Part `\label{part:three}` (`paper.tex:415-416`):
  `norm_samGradStep_le_ball`, `norm_samGradIter_le_ball_of_le`.

## Formalization notes

* In Lemma `\label{l:one_step}`, Part 2 (`paper.tex:409`), the strict inequality
  `v_{t+1,i}² < v_{t,i}² ↔ ‖v_t‖ > β_i` requires `v_{t,i} ≠ 0`: when `v_{t,i} = 0` and
  `‖v_t‖ > β_i` (for instance `v_t = 2 β_1 e_1` and `i = 2`), both sides of `v_{t+1,i}² < v_{t,i}²`
  equal `0`. Formalized with explicit `v i ≠ 0` in `samGradStep_sq_lt_iff` and refuted without it
  in `not_samGradStep_sq_lt_of_coord_zero_counterexample`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_01513

/-! ### Quadratic Comparison Lemma -/

/-- For `x > 0`, `0 ≤ a < b`, and `b β ≤ a α` (in particular whenever `0 ≤ β < α`), we have
`a² (x - α)² > b² (x - β)²` if and only if `x < (a α + b β) / (a + b)`
(`paper.tex:371-375`). -/
theorem compare_quadratics {x a b α β : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a < b)
    (hprod : b * β ≤ a * α) :
    a ^ 2 * (x - α) ^ 2 > b ^ 2 * (x - β) ^ 2 ↔ x < (a * α + b * β) / (a + b) := by
  have hab_pos : 0 < a + b := by linarith
  have hfac_pos : 0 < (b - a) * x + (a * α - b * β) := by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hbx : 0 < (b - a) * x := mul_pos hba hx
    linarith
  have hid :
      a ^ 2 * (x - α) ^ 2 - b ^ 2 * (x - β) ^ 2 =
        -((b - a) * x + (a * α - b * β)) * ((a + b) * x - (a * α + b * β)) := by
    ring
  rw [gt_iff_lt, ← sub_pos, hid, neg_mul, neg_pos, mul_neg_iff]
  constructor
  · rintro (⟨_, hlt⟩ | ⟨hneg, _⟩)
    · rw [lt_div_iff₀ hab_pos]
      linarith
    · linarith
  · intro hlt
    have hlt' : x * (a + b) < a * α + b * β := (lt_div_iff₀ hab_pos).mp hlt
    left
    exact ⟨hfac_pos, by linarith⟩

/-! ### Positivity and Ordering of Characteristic Constants -/

section ThresholdOrdering

variable {d : ℕ}

/-- `η * lam i < 1 / 2` for all `i` when `Antitone lam`, `0 < lam 0`, `0 < η < 1 / (2 * lam 0)`. -/
theorem eta_mul_lam_lt_half [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hlam0 : 0 < lam 0) (i : Fin d) :
    η * lam i < 1 / 2 := by
  have hi0 : lam i ≤ lam 0 := hlam_anti (Fin.zero_le i)
  have h2 : 0 < 2 * lam 0 := by positivity
  have h0 : η * (2 * lam 0) < 1 := (lt_div_iff₀ h2).mp hη_lt
  have hi : η * lam i ≤ η * lam 0 := mul_le_mul_of_nonneg_left hi0 hη_pos.le
  linarith

/-- Lower bound `1 / 2 < 1 - η * lam i` under `0 < η < 1 / (2 * lam 0)`. -/
theorem half_lt_one_sub_eta_lam [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hlam0 : 0 < lam 0) (i : Fin d) :
    1 / 2 < 1 - η * lam i := by
  have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i
  linarith

/-- Positivity of `1 - η * lam i` under `Antitone lam`, `0 < η`, and `η < 1 / (2 * lam 0)`. -/
theorem one_sub_eta_lam_pos [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hlam0 : 0 < lam 0) (i : Fin d) :
    0 < 1 - η * lam i := by
  have h := half_lt_one_sub_eta_lam hlam_anti hη_pos hη_lt hlam0 i
  linarith

/-- Positivity of `2 - η * lam i`. -/
theorem two_sub_eta_lam_pos [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (hlam0 : 0 < lam 0) (i : Fin d) :
    0 < 2 - η * lam i := by
  have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i
  linarith

/-- Nonnegativity of `samGamma` when `Antitone lam`, `0 < lam 0`, `0 < ρ`, `0 < η < 1/(2 λ_1)`. -/
theorem samGamma_nonneg [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) (i : Fin d) :
    0 ≤ samGamma lam η ρ i := by
  rw [samGamma_def]
  have hd_pos := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
  positivity

/-- Strict positivity of `samGamma` when `0 < lam i`. -/
theorem samGamma_pos [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {i : Fin d} (hlam_i : 0 < lam i) :
    0 < samGamma lam η ρ i := by
  have hlam0 : 0 < lam 0 := hlam_i.trans_le (hlam_anti (Fin.zero_le i))
  rw [samGamma_def]
  have hd_pos := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
  positivity

/-- Nonnegativity of `samBeta`. -/
theorem samBeta_nonneg [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) (i : Fin d) :
    0 ≤ samBeta lam η ρ i := by
  rw [samBeta_def]
  have hd_pos := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
  positivity

/-- Strict positivity of `samBeta` when `0 < lam i`. -/
theorem samBeta_pos [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {i : Fin d} (hlam_i : 0 < lam i) :
    0 < samBeta lam η ρ i := by
  have hlam0 : 0 < lam 0 := hlam_i.trans_le (hlam_anti (Fin.zero_le i))
  rw [samBeta_def]
  have hd_pos := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
  positivity

/-- Strict positivity of `samBallRadius`. -/
theorem samBallRadius_pos [NeZero d] {lam : Fin d → ℝ} (hlam0 : 0 < lam 0)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) :
    0 < samBallRadius lam η ρ := by
  rw [samBallRadius_def]
  positivity

/-- Strict monotonicity of `x ↦ η ρ x² / (1 - η x)` on `[0, 1/η)`. -/
theorem gamma_formula_lt_of_lt {x y η ρ : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hρ : 0 < ρ) (hη : 0 < η) (hy : η * y < 1) :
    η * ρ * x ^ 2 / (1 - η * x) < η * ρ * y ^ 2 / (1 - η * y) := by
  have hdx : 0 < 1 - η * x := by nlinarith
  have hdy : 0 < 1 - η * y := by linarith
  rw [div_lt_div_iff₀ hdx hdy]
  have hdiff :
      η * ρ * y ^ 2 * (1 - η * x) - η * ρ * x ^ 2 * (1 - η * y) =
        η * ρ * (y - x) * (x + y - η * x * y) := by
    ring
  have hxy_pos : 0 < y - x := sub_pos.mpr hxy
  have hsum_pos : 0 < x + y - η * x * y := by
    have h2 : x * (η * y) ≤ x * 1 := mul_le_mul_of_nonneg_left hy.le hx
    nlinarith
  have hprod : 0 < η * ρ * (y - x) * (x + y - η * x * y) := by positivity
  linarith

/-- Strict monotonicity of `x ↦ η ρ x² / (2 - η x)` on `[0, 2/η)`. -/
theorem beta_formula_lt_of_lt {x y η ρ : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hρ : 0 < ρ) (hη : 0 < η) (hy : η * y < 2) :
    η * ρ * x ^ 2 / (2 - η * x) < η * ρ * y ^ 2 / (2 - η * y) := by
  have hdx : 0 < 2 - η * x := by nlinarith
  have hdy : 0 < 2 - η * y := by linarith
  rw [div_lt_div_iff₀ hdx hdy]
  have hdiff :
      η * ρ * y ^ 2 * (2 - η * x) - η * ρ * x ^ 2 * (2 - η * y) =
        η * ρ * (y - x) * (2 * x + 2 * y - η * x * y) := by
    ring
  have hxy_pos : 0 < y - x := sub_pos.mpr hxy
  have hsum_pos : 0 < 2 * x + 2 * y - η * x * y := by
    have h2 : x * (η * y) ≤ x * 2 := mul_le_mul_of_nonneg_left hy.le hx
    nlinarith
  have hprod : 0 < η * ρ * (y - x) * (2 * x + 2 * y - η * x * y) := by positivity
  linarith

/-- `samGamma` is antitone in the coordinate index (`γ_1 ≥ γ_2 ≥ ⋯ ≥ γ_d`). -/
theorem samGamma_antitone [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    Antitone (samGamma lam η ρ) := by
  intro i j hij
  rcases eq_or_lt_of_le (hlam_anti hij) with heq | hlt
  · simp [samGamma_def, heq]
  · rw [samGamma_def, samGamma_def]
    have hy : η * lam i < 1 := by
      have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i
      linarith
    exact (gamma_formula_lt_of_lt (hlam_nonneg j) hlt hρ hη_pos hy).le

/-- `samBeta` is antitone in the coordinate index (`β_d ≤ ⋯ ≤ β_1`, `paper.tex:414`). -/
theorem samBeta_antitone [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    Antitone (samBeta lam η ρ) := by
  intro i j hij
  rcases eq_or_lt_of_le (hlam_anti hij) with heq | hlt
  · simp [samBeta_def, heq]
  · rw [samBeta_def, samBeta_def]
    have hy : η * lam i < 2 := by
      have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i
      linarith
    exact (beta_formula_lt_of_lt (hlam_nonneg j) hlt hρ hη_pos hy).le

/-- Equality of `samBeta` values is equivalent to equality of eigenvalues on `[0, ∞)`. -/
theorem samBeta_eq_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (i j : Fin d) :
    samBeta lam η ρ i = samBeta lam η ρ j ↔ lam i = lam j := by
  constructor
  · intro heq
    rcases lt_trichotomy (lam i) (lam j) with hlt | h | hgt
    · exfalso
      have hy : η * lam j < 2 := by
        have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 j
        linarith
      have hlt' := beta_formula_lt_of_lt (hlam_nonneg i) hlt hρ hη_pos hy
      rw [← samBeta_def, ← samBeta_def] at hlt'
      linarith
    · exact h
    · exfalso
      have hy : η * lam i < 2 := by
        have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i
        linarith
      have hgt' := beta_formula_lt_of_lt (hlam_nonneg j) hgt hρ hη_pos hy
      rw [← samBeta_def, ← samBeta_def] at hgt'
      linarith
  · intro h
    simp [samBeta_def, h]

/-- Strict inequality of `samBeta` values is equivalent to strict inequality of eigenvalues. -/
theorem samBeta_lt_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (i j : Fin d) :
    samBeta lam η ρ i < samBeta lam η ρ j ↔ lam i < lam j := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · simp [samBeta_def, heq] at hlt
    · have hy : η * lam i < 2 := by
        have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i
        linarith
      have hgt' := beta_formula_lt_of_lt (hlam_nonneg j) hgt hρ hη_pos hy
      rw [← samBeta_def, ← samBeta_def] at hgt'
      linarith
  · intro hlt
    have hy : η * lam j < 2 := by
      have h := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 j
      linarith
    simpa [samBeta_def] using beta_formula_lt_of_lt (hlam_nonneg i) hlt hρ hη_pos hy

/-- `α_1 = γ_1` (`paper.tex:414`). -/
theorem samAlpha_zero_eq_samGamma [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam0 : 0 < lam 0) {η : ℝ} (ρ : ℝ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    samAlpha lam η ρ 0 = samGamma lam η ρ 0 := by
  have hw0 : 0 < 1 - η * lam 0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0
  have hden : (1 - η * lam 0) + (1 - η * lam 0) ≠ 0 := by linarith
  rw [samAlpha_def]
  field_simp [hden]

/-- `samAlpha` is antitone in the coordinate index (`α_d ≤ ⋯ ≤ α_2 ≤ α_1`,
`paper.tex:414, 461-467`). -/
theorem samAlpha_antitone [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    Antitone (samAlpha lam η ρ) := by
  intro i j hij
  have hw0 : 0 < 1 - η * lam 0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0
  have hwi : 0 < 1 - η * lam i := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
  have hwj : 0 < 1 - η * lam j := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 j
  have hwij : 1 - η * lam i ≤ 1 - η * lam j := by
    have := mul_le_mul_of_nonneg_left (hlam_anti hij) hη_pos.le
    linarith
  have hgij : samGamma lam η ρ j ≤ samGamma lam η ρ i :=
    samGamma_antitone hlam_anti hlam_nonneg hlam0 hρ hη_pos hη_lt hij
  have hg0j : samGamma lam η ρ j ≤ samGamma lam η ρ 0 :=
    samGamma_antitone hlam_anti hlam_nonneg hlam0 hρ hη_pos hη_lt (Fin.zero_le j)
  rw [samAlpha_def, samAlpha_def]
  have hd1 : 0 < (1 - η * lam 0) + (1 - η * lam j) := by linarith
  have hd2 : 0 < (1 - η * lam 0) + (1 - η * lam i) := by linarith
  have hstep1 :
      ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam j) * samGamma lam η ρ j) /
          ((1 - η * lam 0) + (1 - η * lam j)) ≤
        ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam i) * samGamma lam η ρ j) /
          ((1 - η * lam 0) + (1 - η * lam i)) := by
    rw [div_le_div_iff₀ hd1 hd2]
    have hprod :
        0 ≤ (1 - η * lam 0) * ((1 - η * lam j) - (1 - η * lam i)) *
          (samGamma lam η ρ 0 - samGamma lam η ρ j) := by
      exact mul_nonneg (mul_nonneg hw0.le (sub_nonneg.mpr hwij)) (sub_nonneg.mpr hg0j)
    linarith
  have hstep2 :
      ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam i) * samGamma lam η ρ j) /
          ((1 - η * lam 0) + (1 - η * lam i)) ≤
        ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam i) * samGamma lam η ρ i) /
          ((1 - η * lam 0) + (1 - η * lam i)) := by
    gcongr
  exact hstep1.trans hstep2

/-- `β_1 ≤ α_i` for every coordinate `i` when `0 ≤ λ_i` (`paper.tex:414, 454-459`). -/
theorem samBeta_zero_le_samAlpha [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (i : Fin d) :
    samBeta lam η ρ 0 ≤ samAlpha lam η ρ i := by
  have hw0 : 0 < 1 - η * lam 0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0
  have hwi : 0 < 1 - η * lam i := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
  have hwi_le_one : 1 - η * lam i ≤ 1 := by
    have := mul_nonneg hη_pos.le (hlam_nonneg i)
    linarith
  have hg0 : 0 < samGamma lam η ρ 0 := samGamma_pos hlam_anti hρ hη_pos hη_lt hlam0
  have hgi : 0 ≤ samGamma lam η ρ i := by
    rw [samGamma_def]
    positivity
  rw [samBeta_eq_mul_samGamma ρ (ne_of_gt hw0), samAlpha_def]
  have hd1 : 0 < 2 - η * lam 0 := by linarith
  have hd2 : 0 < (1 - η * lam 0) + (1 - η * lam i) := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hd1 hd2]
  have hp1 : 0 ≤ (1 - η * lam 0) * samGamma lam η ρ 0 * (1 - (1 - η * lam i)) :=
    mul_nonneg (mul_nonneg hw0.le hg0.le) (sub_nonneg.mpr hwi_le_one)
  have hp2 : 0 ≤ (1 - η * lam i) * samGamma lam η ρ i * (2 - η * lam 0) :=
    mul_nonneg (mul_nonneg hwi.le hgi) hd1.le
  linarith

/-- Specialization `β_1 ≤ α_d` (`paper.tex:414`). -/
theorem samBeta_zero_le_samAlpha_last [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    samBeta lam η ρ 0 ≤ samAlpha lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ :=
  samBeta_zero_le_samAlpha hlam_anti hlam_nonneg hlam0 hρ hη_pos hη_lt _

/-- Strict separation `β_1 < α_d` when `λ_d > 0` (`paper.tex:414, 460`). -/
theorem samBeta_zero_lt_samAlpha_last [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    (hlam_last : 0 < lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) :
    samBeta lam η ρ 0 < samAlpha lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hlam0 : 0 < lam 0 := hlam_last.trans_le (hlam_anti (Fin.zero_le last))
  have hw0 : 0 < 1 - η * lam 0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0
  have hwl : 0 < 1 - η * lam last := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 last
  have hwl_lt_one : 1 - η * lam last < 1 := by
    have := mul_pos hη_pos hlam_last
    linarith
  have hg0 : 0 < samGamma lam η ρ 0 := samGamma_pos hlam_anti hρ hη_pos hη_lt hlam0
  have hgl : 0 < samGamma lam η ρ last := samGamma_pos hlam_anti hρ hη_pos hη_lt hlam_last
  rw [samBeta_eq_mul_samGamma ρ (ne_of_gt hw0), samAlpha_def]
  have hd1 : 0 < 2 - η * lam 0 := by linarith
  have hd2 : 0 < (1 - η * lam 0) + (1 - η * lam last) := by linarith
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hd1 hd2]
  have hp1 : 0 < (1 - η * lam 0) * samGamma lam η ρ 0 * (1 - (1 - η * lam last)) :=
    mul_pos (mul_pos hw0 hg0) (sub_pos.mpr hwl_lt_one)
  have hp2 : 0 < (1 - η * lam last) * samGamma lam η ρ last * (2 - η * lam 0) :=
    mul_pos (mul_pos hwl hgl) hd1
  change (1 - η * lam 0) * samGamma lam η ρ 0 * ((1 - η * lam 0) + (1 - η * lam last)) <
    ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam last) * samGamma lam η ρ last) *
      (2 - η * lam 0)
  linarith

/-- Strict bound `β_1 < b` (`paper.tex:468`), implying `β_1 ≤ b` (`paper.tex:414`). -/
theorem samBeta_zero_lt_samBallRadius [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    samBeta lam η ρ 0 < samBallRadius lam η ρ := by
  have hd : 0 < 2 - η * lam 0 := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0
  have h1 : 1 < 2 - η * lam 0 := by
    have := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 0
    linarith
  have hb0 : 0 < samBeta lam η ρ 0 := samBeta_pos hlam_anti hρ hη_pos hη_lt hlam0
  rw [samBallRadius_eq_mul_samBeta ρ (ne_of_gt hd)]
  nlinarith

/-- Non-strict bound `β_1 ≤ b` (`paper.tex:414`). -/
theorem samBeta_zero_le_samBallRadius [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    samBeta lam η ρ 0 ≤ samBallRadius lam η ρ :=
  (samBeta_zero_lt_samBallRadius hlam_anti hlam0 hρ hη_pos hη_lt).le

end ThresholdOrdering

/-! ### Coordinate Squared Recurrence and Parts 1, 2, 3, 5 of Lemma `l:one_step` -/

section OneStepProperties

variable {d : ℕ}

/-- Squared coordinate identity
`v_{t+1,i}² = (1 - η λ_i)² (‖v_t‖ - γ_i)² (v_{t,i}² / ‖v_t‖²)` (`paper.tex:422-424`). -/
theorem samGradStep_sq_apply {lam : Fin d → ℝ} {η : ℝ} (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) {i : Fin d} (h1 : 1 - η * lam i ≠ 0) :
    (samGradStep lam η ρ v i) ^ 2 =
      (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) := by
  rw [samGradStep_apply_eq_gamma ρ v h1]
  ring

private lemma sq_sub_one_sub_mul_sq_factor {lam : Fin d → ℝ} {η ρ x : ℝ} {i : Fin d}
    (hw_ne : 1 - η * lam i ≠ 0) (hd2_ne : 2 - η * lam i ≠ 0) :
    x ^ 2 - (1 - η * lam i) ^ 2 * (x - samGamma lam η ρ i) ^ 2 =
      (η * lam i * x + η * ρ * (lam i) ^ 2) * (2 - η * lam i) * (x - samBeta lam η ρ i) := by
  have hprod_id : (1 - η * lam i) * samGamma lam η ρ i = η * ρ * (lam i) ^ 2 := by
    rw [samGamma_def, mul_div_cancel₀ _ hw_ne]
  have hbeta_id : (2 - η * lam i) * samBeta lam η ρ i = η * ρ * (lam i) ^ 2 := by
    rw [samBeta_def, mul_div_cancel₀ _ hd2_ne]
  calc
    x ^ 2 - (1 - η * lam i) ^ 2 * (x - samGamma lam η ρ i) ^ 2
        = (x - ((1 - η * lam i) * x - (1 - η * lam i) * samGamma lam η ρ i)) *
            (x + ((1 - η * lam i) * x - (1 - η * lam i) * samGamma lam η ρ i)) := by ring
    _ = (η * lam i * x + η * ρ * (lam i) ^ 2) *
          ((2 - η * lam i) * x - η * ρ * (lam i) ^ 2) := by
          rw [hprod_id]; ring
    _ = (η * lam i * x + η * ρ * (lam i) ^ 2) *
          ((2 - η * lam i) * x - (2 - η * lam i) * samBeta lam η ρ i) := by
          rw [hbeta_id]
    _ = (η * lam i * x + η * ρ * (lam i) ^ 2) * (2 - η * lam i) * (x - samBeta lam η ρ i) := by
          ring

/-- For `x > 0`, `0 < η λ_i < 1`, and `ρ > 0`, `(1 - η λ_i)² (x - γ_i)² < x² ↔ β_i < x`. -/
theorem one_sub_mul_sq_lt_sq_iff {lam : Fin d → ℝ} {η ρ x : ℝ} {i : Fin d}
    (hx : 0 < x) (hρ : 0 < ρ) (hη : 0 < η) (hlam_i : 0 < lam i) (h1 : η * lam i < 1) :
    (1 - η * lam i) ^ 2 * (x - samGamma lam η ρ i) ^ 2 < x ^ 2 ↔ samBeta lam η ρ i < x := by
  have hw_pos : 0 < 1 - η * lam i := by linarith
  have hd2_pos : 0 < 2 - η * lam i := by linarith
  have hpos1 : 0 < η * lam i * x + η * ρ * (lam i) ^ 2 := by positivity
  have hpos : 0 < (η * lam i * x + η * ρ * (lam i) ^ 2) * (2 - η * lam i) :=
    mul_pos hpos1 hd2_pos
  rw [← sub_pos, sq_sub_one_sub_mul_sq_factor (ne_of_gt hw_pos) (ne_of_gt hd2_pos),
    mul_pos_iff_of_pos_left hpos, sub_pos]

/-- For `x > 0`, `0 < η λ_i < 1`, and `ρ > 0`, `(1 - η λ_i)² (x - γ_i)² = x² ↔ x = β_i`. -/
theorem one_sub_mul_sq_eq_sq_iff {lam : Fin d → ℝ} {η ρ x : ℝ} {i : Fin d}
    (hx : 0 < x) (hρ : 0 < ρ) (hη : 0 < η) (hlam_i : 0 < lam i) (h1 : η * lam i < 1) :
    (1 - η * lam i) ^ 2 * (x - samGamma lam η ρ i) ^ 2 = x ^ 2 ↔ x = samBeta lam η ρ i := by
  have hw_pos : 0 < 1 - η * lam i := by linarith
  have hd2_pos : 0 < 2 - η * lam i := by linarith
  have hpos1 : 0 < η * lam i * x + η * ρ * (lam i) ^ 2 := by positivity
  have hne : (η * lam i * x + η * ρ * (lam i) ^ 2) * (2 - η * lam i) ≠ 0 :=
    ne_of_gt (mul_pos hpos1 hd2_pos)
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub,
    sq_sub_one_sub_mul_sq_factor (ne_of_gt hw_pos) (ne_of_gt hd2_pos),
    mul_eq_zero, or_iff_right hne, sub_eq_zero]

/-- For any coordinate `i` with `v i ≠ 0`, `(v_{t+1,i})² < (v_{t,i})²` if and only if
`‖v_t‖ > β_i` (`paper.tex:409`). -/
theorem samGradStep_sq_lt_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ j, 0 < lam j) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {v : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hvi : v i ≠ 0) :
    (samGradStep lam η ρ v i) ^ 2 < (v i) ^ 2 ↔ samBeta lam η ρ i < ‖v‖ := by
  have hv_ne : v ≠ 0 := fun h0 ↦ hvi (by simp [h0])
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hw_pos : 0 < 1 - η * lam i := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
  have h1 : η * lam i < 1 := by
    have := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) i
    linarith
  rw [samGradStep_sq_apply ρ v (ne_of_gt hw_pos)]
  have hvi_sq : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hvi
  have hnv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
  have hrew :
      (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) < (v i) ^ 2 ↔
        (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 < ‖v‖ ^ 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hnv_sq, mul_comm ((v i) ^ 2),
      mul_lt_mul_iff_left₀ hvi_sq]
  rw [hrew]
  exact one_sub_mul_sq_lt_sq_iff hnv_pos hρ hη_pos (hlam_pos i) h1

/-- Counterexample to the literal coordinate-decrease equivalence (`paper.tex:409`) without
`v_{t,i} ≠ 0`: for `d = 2`, `λ = (2, 1)`, `η = 1/10 < 1/(2 λ_1) = 1/4`, `ρ = 1`, and
`v = 2 β_1 e_1`, all standing assumptions hold and `‖v‖ = 2 β_1 > β_2`, yet
`(v_{t+1,2})² = 0 = (v_{t,2})²`. -/
theorem not_samGradStep_sq_lt_of_coord_zero_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      Antitone lam ∧ lam 1 < lam 0 ∧ (∀ j, 0 < lam j) ∧ 0 < ρ ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ samBeta lam η ρ i < ‖v‖ ∧
        ¬ ((samGradStep lam η ρ v i) ^ 2 < (v i) ^ 2) := by
  let lam : Fin 2 → ℝ := ![2, 1]
  let η : ℝ := 1 / 10
  let ρ : ℝ := 1
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 * samBeta lam η ρ 0)
  refine ⟨lam, η, ρ, v, 1, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢
  · simp [lam]
  · intro j
    fin_cases j <;> simp [lam]
  · simp [lam, η]
    norm_num
  · have hb0 : samBeta lam η ρ 0 = 2 / 9 := by
      rw [samBeta_def]
      simp [lam, η, ρ]
      norm_num
    have hb1 : samBeta lam η ρ 1 = 1 / 19 := by
      rw [samBeta_def]
      simp [lam, η, ρ]
      norm_num
    have hv_norm : ‖v‖ = 4 / 9 := by
      have hsq : ‖v‖ ^ 2 = (4 / 9 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v, EuclideanSpace.single, hb0]
        norm_num
      have habs : |‖v‖| = |4 / 9| := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      rw [abs_of_nonneg (norm_nonneg v), abs_of_pos (by norm_num)] at habs
      exact habs
    rw [hv_norm, hb1]
    norm_num
  · have hv1 : v 1 = 0 := by
      simp [v, EuclideanSpace.single]
    simp [hv1]

/-- The set of vectors `s ∈ ℝ^d` of squared gradient coordinates preserved by one SAM step equals
`{0} ∪ ⋃ i, convexHull ℝ {β_i² e_j | β_j = β_i}` (`paper.tex:401-408`). -/
theorem fixed_sq_samGradStep_eq [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ j, 0 < lam j) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    {s : EuclideanSpace ℝ (Fin d) |
        ∃ v : EuclideanSpace ℝ (Fin d),
          ∀ j : Fin d, (samGradStep lam η ρ v j) ^ 2 = (v j) ^ 2 ∧ (v j) ^ 2 = s j} =
      ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪
        ⋃ i : Fin d,
          convexHull ℝ
            {u : EuclideanSpace ℝ (Fin d) |
              ∃ j : Fin d, samBeta lam η ρ j = samBeta lam η ρ i ∧
                u = EuclideanSpace.single j ((samBeta lam η ρ i) ^ 2)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨v, hv⟩
    by_cases hv0 : v = 0
    · left
      ext j
      have hj := (hv j).2
      simp [hv0] at hj
      exact hj.symm
    · right
      have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hex : ∃ i : Fin d, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv0
        ext j
        exact hall j
      rcases hex with ⟨i, hvi⟩
      refine ⟨i, ?_⟩
      have hnorm_eq : ∀ j : Fin d, v j ≠ 0 → ‖v‖ = samBeta lam η ρ j := by
        intro j hvj
        have hw_pos : 0 < 1 - η * lam j :=
          one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) j
        have h1 : η * lam j < 1 := by
          have := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) j
          linarith
        have heq := (hv j).1
        rw [samGradStep_sq_apply ρ v (ne_of_gt hw_pos)] at heq
        have hvj_sq : (v j) ^ 2 ≠ 0 := pow_ne_zero 2 hvj
        have hnv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hnv_pos)
        have hmul : (1 - η * lam j) ^ 2 * (‖v‖ - samGamma lam η ρ j) ^ 2 = ‖v‖ ^ 2 := by
          field_simp [hnv_sq, hvj_sq] at heq
          exact heq
        exact (one_sub_mul_sq_eq_sq_iff hnv_pos hρ hη_pos (hlam_pos j) h1).mp hmul
      have hnv_i : ‖v‖ = samBeta lam η ρ i := hnorm_eq i hvi
      have hbi_pos : 0 < samBeta lam η ρ i :=
        samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
      classical
      let t : Finset (Fin d) := Finset.univ.filter fun j ↦ samBeta lam η ρ j = samBeta lam η ρ i
      let w : Fin d → ℝ := fun j ↦ (v j) ^ 2 / (samBeta lam η ρ i) ^ 2
      let z : Fin d → EuclideanSpace ℝ (Fin d) :=
        fun j ↦ EuclideanSpace.single j ((samBeta lam η ρ i) ^ 2)
      have hzero_off : ∀ k : Fin d, k ∉ t → v k = 0 := by
        intro k hk
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hvk_ne
        exact hk ((hnorm_eq k hvk_ne).symm.trans hnv_i)
      have hsum_eq_s : ∑ j ∈ t, w j • z j = s := by
        ext k
        change (∑ j ∈ t, w j • z j).ofLp k = s k
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        by_cases hk : k ∈ t
        · rw [Finset.sum_eq_single k]
          · simp only [PiLp.smul_apply, smul_eq_mul, w, z, EuclideanSpace.single,
              PiLp.single_apply, ↓reduceIte]
            rw [div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hbi_pos)), (hv k).2]
          · intro j _ hjk
            change (w j • z j).ofLp k = 0
            simp [z, EuclideanSpace.single, hjk]
          · intro habs
            exact absurd hk habs
        · rw [Finset.sum_eq_zero]
          · rw [← (hv k).2, hzero_off k hk]
            ring
          · intro j hj
            have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
            change (w j • z j).ofLp k = 0
            simp [z, EuclideanSpace.single, hjk]
      rw [← hsum_eq_s]
      refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
      · intro j _
        dsimp [w]
        positivity
      · dsimp [w]
        rw [← Finset.sum_div]
        have hsum : ∑ j ∈ t, (v j) ^ 2 = ∑ k : Fin d, (v k) ^ 2 := by
          refine Finset.sum_subset (Finset.subset_univ t) ?_
          intro k _ hk
          simp [hzero_off k hk]
        have hnorm_sum : ∑ k : Fin d, (v k) ^ 2 = (samBeta lam η ρ i) ^ 2 := by
          have hn := EuclideanSpace.norm_sq_eq v
          simp only [Real.norm_eq_abs, sq_abs] at hn
          rw [← hn, hnv_i]
        rw [hsum, hnorm_sum, div_self (pow_ne_zero 2 (ne_of_gt hbi_pos))]
      · intro j hj
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  · rintro (rfl | ⟨i, hs⟩)
    · refine ⟨0, fun j ↦ ?_⟩
      simp
    · let βi := samBeta lam η ρ i
      have hβi_pos : 0 < βi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
      let C : Set (EuclideanSpace ℝ (Fin d)) :=
        {x | (∀ k, 0 ≤ x k) ∧ (∀ k, samBeta lam η ρ k ≠ βi → x k = 0) ∧ ∑ k, x k = βi ^ 2}
      have hC_conv : Convex ℝ C := by
        intro x hx y hy a b ha hb hab
        rcases hx with ⟨hx1, hx2, hx3⟩
        rcases hy with ⟨hy1, hy2, hy3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro k
          change 0 ≤ a * x k + b * y k
          exact add_nonneg (mul_nonneg ha (hx1 k)) (mul_nonneg hb (hy1 k))
        · intro k hk
          change a * x k + b * y k = 0
          rw [hx2 k hk, hy2 k hk]
          ring
        · have hlin : ∑ k : Fin d, (a • x + b • y) k = a * ∑ k, x k + b * ∑ k, y k := by
            calc
              ∑ k : Fin d, (a * x k + b * y k)
                  = ∑ k, a * x k + ∑ k, b * y k := Finset.sum_add_distrib
              _ = a * ∑ k, x k + b * ∑ k, y k := by rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hlin, hx3, hy3]
          calc a * βi ^ 2 + b * βi ^ 2 = (a + b) * βi ^ 2 := by ring
            _ = βi ^ 2 := by rw [hab, one_mul]
      have hgen_sub :
          {u : EuclideanSpace ℝ (Fin d) |
              ∃ j : Fin d, samBeta lam η ρ j = βi ∧ u = EuclideanSpace.single j (βi ^ 2)} ⊆ C := by
        rintro u ⟨j, hj, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro k
          simp only [EuclideanSpace.single, PiLp.single_apply]
          split_ifs
          · positivity
          · linarith
        · intro k hk
          have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
          simp [EuclideanSpace.single, hjk]
        · simp [EuclideanSpace.single]
      rcases convexHull_min hgen_sub hC_conv hs with ⟨hs_nonneg, hs_zero, hs_sum⟩
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ Real.sqrt (s k)
      have hv_sq : ∀ k, (v k) ^ 2 = s k := fun k ↦ Real.sq_sqrt (hs_nonneg k)
      have hnv_sq : ‖v‖ ^ 2 = βi ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_congr rfl fun k _ ↦ hv_sq k, hs_sum]
      have hnv : ‖v‖ = βi := (sq_eq_sq₀ (norm_nonneg v) hβi_pos.le).mp hnv_sq
      refine ⟨v, fun k ↦ ⟨?_, hv_sq k⟩⟩
      by_cases hk : samBeta lam η ρ k = βi
      · have hw_pos : 0 < 1 - η * lam k :=
          one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) k
        have h1 : η * lam k < 1 := by
          have := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt (hlam_pos 0) k
          linarith
        rw [samGradStep_sq_apply ρ v (ne_of_gt hw_pos)]
        have hfactor :
            (1 - η * lam k) ^ 2 * (‖v‖ - samGamma lam η ρ k) ^ 2 = ‖v‖ ^ 2 := by
          refine (one_sub_mul_sq_eq_sq_iff (hnv ▸ hβi_pos) hρ hη_pos (hlam_pos k) h1).mpr ?_
          rw [hnv, hk]
        rw [hfactor, mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (hnv ▸ hβi_pos)))]
      · have hvk : v k = 0 := by
          change Real.sqrt (s k) = 0
          rw [hs_zero k hk, Real.sqrt_zero]
        simp [hvk]

/-- Parameter-space formulation of the squared-coordinate fixed-point set (`paper.tex:401-408`) via
`v_t = ∇ℓ(w_t) = Λ w_t`. -/
theorem fixed_sq_samStep_quadLoss_eq [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ j, 0 < lam j) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    {s : EuclideanSpace ℝ (Fin d) |
        ∃ w : EuclideanSpace ℝ (Fin d),
          ∀ j : Fin d,
            (diagCLM lam (samStep (quadLoss lam) η ρ w) j) ^ 2 = (diagCLM lam w j) ^ 2 ∧
              (diagCLM lam w j) ^ 2 = s j} =
      ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪
        ⋃ i : Fin d,
          convexHull ℝ
            {u : EuclideanSpace ℝ (Fin d) |
              ∃ j : Fin d, samBeta lam η ρ j = samBeta lam η ρ i ∧
                u = EuclideanSpace.single j ((samBeta lam η ρ i) ^ 2)} := by
  rw [← fixed_sq_samGradStep_eq hlam_anti hlam_pos hρ hη_pos hη_lt]
  ext s
  simp only [Set.mem_ofPred_eq, diagCLM_samStep_quadLoss]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨diagCLM lam w, hw⟩
  · rintro ⟨v, hv⟩
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ v j / lam j
    have hwv : diagCLM lam w = v := by
      ext j
      rw [diagCLM_apply]
      change lam j * (v j / lam j) = v j
      exact mul_div_cancel₀ (v j) (ne_of_gt (hlam_pos j))
    exact ⟨w, by simpa [hwv] using hv⟩

/-- When `λ_1 > λ_2` and `i ≥ 2` (with nonzero denominators `v_1 ≠ 0`, `v_i ≠ 0`, `‖v‖ ≠ γ_i`),
`v_{t+1,1}² / v_{t+1,i}² > v_{t,1}² / v_{t,i}² ↔ ‖v_t‖ < α_i` (`paper.tex:410-413`). -/
theorem samGradStep_sq_ratio_gt_iff [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_gap : lam ⟨1, by omega⟩ < lam 0)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0))
    {v : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : 1 ≤ i.val)
    (hv0 : v 0 ≠ 0) (hvi : v i ≠ 0)
    (hγi : ‖v‖ ≠ samGamma lam η ρ i) :
    (samGradStep lam η ρ v 0) ^ 2 / (samGradStep lam η ρ v i) ^ 2 >
        (v 0) ^ 2 / (v i) ^ 2 ↔
      ‖v‖ < samAlpha lam η ρ i := by
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (by simp [h])
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hw0_pos : 0 < 1 - η * lam 0 := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hwi_pos : 0 < 1 - η * lam i := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i
  have h1_lt : lam i < lam 0 := by
    have hi1 : (⟨1, by omega⟩ : Fin d) ≤ i := hi
    exact (hlam_anti hi1).trans_lt hlam_gap
  have hw_lt : 1 - η * lam 0 < 1 - η * lam i := by
    have := mul_lt_mul_of_pos_left h1_lt hη_pos
    linarith
  have hprod_ge :
      (1 - η * lam i) * samGamma lam η ρ i ≤ (1 - η * lam 0) * samGamma lam η ρ 0 := by
    rw [samGamma_def, samGamma_def, mul_div_cancel₀ _ (ne_of_gt hwi_pos),
      mul_div_cancel₀ _ (ne_of_gt hw0_pos)]
    have hsq : (lam i) ^ 2 ≤ (lam 0) ^ 2 :=
      sq_le_sq' (by linarith [hlam_pos i, hlam_pos 0]) h1_lt.le
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hstep_i_ne : samGradStep lam η ρ v i ≠ 0 := by
    rw [samGradStep_apply_eq_gamma ρ v (ne_of_gt hwi_pos)]
    have hsub_ne : ‖v‖ - samGamma lam η ρ i ≠ 0 := sub_ne_zero.mpr hγi
    have hdiv_ne : v i / ‖v‖ ≠ 0 := div_ne_zero hvi (ne_of_gt hnv_pos)
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hwi_pos) hsub_ne) hdiv_ne
  have hstep_i_sq_pos : 0 < (samGradStep lam η ρ v i) ^ 2 := sq_pos_of_ne_zero hstep_i_ne
  have hvi_sq_pos : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hvi
  have hv0_sq_pos : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
  have hnv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
  have hratio_iff :
      (samGradStep lam η ρ v 0) ^ 2 / (samGradStep lam η ρ v i) ^ 2 > (v 0) ^ 2 / (v i) ^ 2 ↔
        (1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 >
          (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 := by
    rw [gt_iff_lt, div_lt_div_iff₀ hvi_sq_pos hstep_i_sq_pos,
      samGradStep_sq_apply ρ v (ne_of_gt hw0_pos),
      samGradStep_sq_apply ρ v (ne_of_gt hwi_pos)]
    have hmul_pos : 0 < (v 0) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) := by positivity
    have hL :
        (v 0) ^ 2 * ((1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 *
          ((v i) ^ 2 / ‖v‖ ^ 2)) =
          ((1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2) *
            ((v 0) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2)) := by ring
    have hR :
        ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2 *
          ((v 0) ^ 2 / ‖v‖ ^ 2)) * (v i) ^ 2 =
          ((1 - η * lam 0) ^ 2 * (‖v‖ - samGamma lam η ρ 0) ^ 2) *
            ((v 0) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2)) := by ring
    rw [hL, hR, mul_lt_mul_iff_left₀ hmul_pos, ← gt_iff_lt]
  rw [hratio_iff, samAlpha_def]
  exact compare_quadratics hnv_pos hw0_pos.le hw_lt hprod_ge

/-- The gradient ball `{v | ‖v‖ ≤ b}` is absorbing under `samGradStep` (`paper.tex:415-416`). -/
theorem norm_samGradStep_le_ball [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ samBallRadius lam η ρ) :
    ‖samGradStep lam η ρ v‖ ≤ samBallRadius lam η ρ := by
  have hb_nonneg : 0 ≤ samBallRadius lam η ρ := (samBallRadius_pos hlam0 hρ hη_pos).le
  by_cases hv0 : v = 0
  · subst hv0
    simpa using hb_nonneg
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hsq_le : ‖samGradStep lam η ρ v‖ ^ 2 ≤ (samBallRadius lam η ρ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm_le :
          ∀ i : Fin d, ‖samGradStep lam η ρ v i‖ ^ 2 ≤
            (samBallRadius lam η ρ) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        have hwi_pos : 0 < 1 - η * lam i :=
          one_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
        have hwi_le_one : 1 - η * lam i ≤ 1 := by
          have := mul_nonneg hη_pos.le (hlam_nonneg i)
          linarith
        rw [samGradStep_sq_apply ρ v (ne_of_gt hwi_pos)]
        have hgi_nonneg : 0 ≤ samGamma lam η ρ i := by
          rw [samGamma_def]; positivity
        have hdiff_abs : |‖v‖ - samGamma lam η ρ i| ≤ max ‖v‖ (samGamma lam η ρ i) := by
          rw [abs_le]
          constructor
          · have hle : samGamma lam η ρ i ≤ max ‖v‖ (samGamma lam η ρ i) := le_max_right _ _
            linarith
          · have hle : ‖v‖ ≤ max ‖v‖ (samGamma lam η ρ i) := le_max_left _ _
            linarith
        have hfactor_le :
            (1 - η * lam i) * |‖v‖ - samGamma lam η ρ i| ≤ samBallRadius lam η ρ := by
          calc
            (1 - η * lam i) * |‖v‖ - samGamma lam η ρ i|
                ≤ (1 - η * lam i) * max ‖v‖ (samGamma lam η ρ i) :=
                  mul_le_mul_of_nonneg_left hdiff_abs hwi_pos.le
            _ = max ((1 - η * lam i) * ‖v‖) ((1 - η * lam i) * samGamma lam η ρ i) :=
                  mul_max_of_nonneg _ _ hwi_pos.le
            _ ≤ samBallRadius lam η ρ := by
                  refine max_le ?_ ?_
                  · calc
                      (1 - η * lam i) * ‖v‖ ≤ 1 * samBallRadius lam η ρ :=
                        mul_le_mul hwi_le_one hv (norm_nonneg v) zero_le_one
                      _ = samBallRadius lam η ρ := one_mul _
                  · rw [samGamma_def, mul_div_cancel₀ _ (ne_of_gt hwi_pos), samBallRadius_def]
                    have hli : lam i ≤ lam 0 := hlam_anti (Fin.zero_le i)
                    have hsq : (lam i) ^ 2 ≤ (lam 0) ^ 2 :=
                      sq_le_sq' (by linarith [hlam_nonneg i]) hli
                    exact mul_le_mul_of_nonneg_left hsq (by positivity)
        have hfactor_sq :
            (1 - η * lam i) ^ 2 * (‖v‖ - samGamma lam η ρ i) ^ 2 ≤
              (samBallRadius lam η ρ) ^ 2 := by
          have h1 :
              ((1 - η * lam i) * |‖v‖ - samGamma lam η ρ i|) ^ 2 ≤
                (samBallRadius lam η ρ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hfactor_le 2
          rwa [mul_pow, sq_abs] at h1
        exact mul_le_mul_of_nonneg_right hfactor_sq (by positivity)
      calc
        ∑ i : Fin d, ‖samGradStep lam η ρ v i‖ ^ 2
            ≤ ∑ i : Fin d, (samBallRadius lam η ρ) ^ 2 * ((v i) ^ 2 / ‖v‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (samBallRadius lam η ρ) ^ 2 * ((∑ i : Fin d, (v i) ^ 2) / ‖v‖ ^ 2) := by
              rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = (samBallRadius lam η ρ) ^ 2 := by
              have hsum : ∑ i : Fin d, (v i) ^ 2 = ‖v‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                simp [Real.norm_eq_abs, sq_abs]
              rw [hsum, div_self (pow_ne_zero 2 (ne_of_gt hnv_pos)), mul_one]
    have habs : |‖samGradStep lam η ρ v‖| ≤ |samBallRadius lam η ρ| :=
      sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hb_nonneg] at habs

/-- Iterated absorbing-ball invariance: if `‖v_{t₀}‖ ≤ b`, then `‖v_t‖ ≤ b` for all `t ≥ t₀`. -/
theorem norm_samGradIter_le_ball_of_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam0 : 0 < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0))
    {v₀ : EuclideanSpace ℝ (Fin d)} {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hv₀ : ‖samGradIter lam η ρ v₀ t₀‖ ≤ samBallRadius lam η ρ) :
    ‖samGradIter lam η ρ v₀ t‖ ≤ samBallRadius lam η ρ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simpa using hv₀
  | succ k ih =>
    rw [Nat.add_succ, samGradIter_succ]
    exact norm_samGradStep_le_ball hlam_anti hlam_nonneg hlam0 hρ hη_pos hη_lt ih

end OneStepProperties

end Papers.arxiv_2210_01513
