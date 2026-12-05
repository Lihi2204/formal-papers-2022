module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05496.SamplingMoments
public import Papers.arxiv_2211_05496.StateIndependent

import Mathlib.Probability.Independence.Integration

/-!
# Error Bounds for State-Dependent Stochastic Parareal

Slicewise five-term recurrences, maximal three-term recurrences, closed-form linear mean-square
error bounds, scalar affine-defect specializations, and numerical five-term recurrence majorants
for the state-dependent stochastic parareal (SParareal) algorithm
`Papers.arxiv_2211_05496.spararealSamplingIter` of Pentland, Tamborrino, and Sullivan
(arXiv:2211.05496, Section 4.2).

## Main declarations

- `Papers.arxiv_2211_05496.sr24RawLambda1`, `Papers.arxiv_2211_05496.sr24RawLambda2`,
  `Papers.arxiv_2211_05496.sr13RawLambda1`, `Papers.arxiv_2211_05496.sr13RawLambda2`,
  `Papers.arxiv_2211_05496.sr13RawLambda3`, `Papers.arxiv_2211_05496.sr24ConstLambda1`,
  `Papers.arxiv_2211_05496.sr24ConstLambda2`, `Papers.arxiv_2211_05496.sr13ConstLambda1`,
  `Papers.arxiv_2211_05496.sr13ConstLambda2`, `Papers.arxiv_2211_05496.sr13ConstLambda3`,
  `Papers.arxiv_2211_05496.charRoot_div_one_sub`.
- `Papers.arxiv_2211_05496.mse_spararealSamplingIter_one_succ_le`,
  `Papers.arxiv_2211_05496.mse_spararealSamplingIter_one_le`,
  `Papers.arxiv_2211_05496.maxMse_spararealSamplingIter_one_le`,
  `Papers.arxiv_2211_05496.integral_norm_iter_sub_sq_spararealSamplingIter_le`,
  `Papers.arxiv_2211_05496.integrable_norm_sampledPerturbation_sq`,
  `Papers.arxiv_2211_05496.integral_norm_sampledPerturbation_sq_le_of_rule24`,
  `Papers.arxiv_2211_05496.integral_norm_sampledPerturbation_sq_le_of_rule13`.
- `Papers.arxiv_2211_05496.mse_spararealSamplingIter_succ_succ_le_of_rule24`,
  `Papers.arxiv_2211_05496.maxMse_spararealSamplingIter_succ_le_of_rule24`,
  `Papers.arxiv_2211_05496.linear_bound_rule24`, `Papers.arxiv_2211_05496.linear_bound_rule13`,
  `Papers.arxiv_2211_05496.linear_bound_rule24_dim_one`,
  `Papers.arxiv_2211_05496.linear_bound_rule13_dim_one`,
  `Papers.arxiv_2211_05496.mse_spararealSamplingIter_succ_succ_paper_le_of_affine_defect_dim_one`,
  `Papers.arxiv_2211_05496.linear_bound_rule24_paper_of_affine_defect_dim_one`.
- `Papers.arxiv_2211_05496.fiveTermNumBound`,
  `Papers.arxiv_2211_05496.five_term_rec_le_fiveTermNumBound`,
  `Papers.arxiv_2211_05496.mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24`,
  `Papers.arxiv_2211_05496.mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13`,
  `Papers.arxiv_2211_05496.fiveTermNumBound_le_pow_charRoot`.

## Source correspondence

- , `\eqref{eq:E_alp}`, `\eqref{eq:sig_z}`, `\eqref{eq:5-term1}`,
  `\eqref{eq:three_term}` (`4_Convergence.tex:207–250`): `sr24RawLambda*`, `sr24ConstLambda*`,
  `integral_norm_sampledPerturbation_sq_le_of_rule24`,
  `mse_spararealSamplingIter_succ_succ_le_of_rule24`, `linear_bound_rule24`,
  `linear_bound_rule24_dim_one`, `linear_bound_rule24_paper_of_affine_defect_dim_one`.
- , `\eqref{eq:SR1_full}`, `\eqref{eq:5-term2}`, `\eqref{eq:three_term2}`
  (`4_Convergence.tex:252–302`): `sr13RawLambda*`, `sr13ConstLambda*`,
  `integral_norm_sampledPerturbation_sq_le_of_rule13`,
  `mse_spararealSamplingIter_succ_succ_le_of_rule13`, `linear_bound_rule13`,
  `linear_bound_rule13_dim_one`.
-  (`4_Convergence.tex:304–307`, `5_Numerics.tex:110–113, 177`):
  `fiveTermNumBound`, `five_term_rec_le_fiveTermNumBound`,
  `mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24`,
  `mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13`, `fiveTermNumBound_le_pow_charRoot`.

## Formalization notes

- **Multi-dimensional $L^\infty$ moment factor (, ,
  `4_Convergence.tex:223–227, 249, 275, 301`)**: on `Fin d → ℝ`, $\kappa_{\mathrm{rule}, d} =
  \mathbb{E}[\|\zeta_{\mathrm{rule}}\|_\infty^2]$ (`samplingMomentFactor rule d`) equals $1$ at
  $d = 1$ (`samplingMomentFactor_one`) and exceeds $1$ for all $d \ge 2$.
- **Peter–Paul $(2 + \Delta T^{-1})$ factor (`4_Convergence.tex:111, 126` vs `232–236, 284–288`)**:
  substituting the raw $W_3$ bounds into `\eqref{eq:ET1ET2ET3}` multiplies $\mathbb{E}[\|W_3\|^2]$
  by $2 + \Delta T^{-1}$ (`sr24ConstLambda*`, `sr13ConstLambda*`). When $d = 1$ and $F - G$ is
  affine (`linear_bound_rule24_paper_of_affine_defect_dim_one`), conditional centering eliminates
  the cross term and recovers the published formula.
- **Two-step recurrence (, `7_Appendix.tex:103–139`)**: $\hat{e}^1 \le
  \hat{e}^0 \lambda_1$ holds automatically via `maxMse_spararealSamplingIter_one_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2211_05496

/-! ### 1. State-Dependent Convergence Constants and Characteristic-Root Algebra -/

section Constants

/-- Raw $W_3$ coefficient $\Lambda_{1, \mathrm{raw}}$ for sampling rules `2` and `4`. -/
def sr24RawLambda1 (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) : ℝ :=
  C₁ ^ 2 * ΔT ^ (2 * p + 2) * samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT⁻¹)
lemma sr24RawLambda1_def (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24RawLambda1 rule d C₁ L_G ΔT p =
      C₁ ^ 2 * ΔT ^ (2 * p + 2) * samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT⁻¹) := rfl

/-- Raw $W_3$ coefficient $\Lambda_{2, \mathrm{raw}}$ for sampling rules `2` and `4`. -/
def sr24RawLambda2 (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) : ℝ :=
  C₁ ^ 2 * ΔT ^ (2 * p + 2) * samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT)
lemma sr24RawLambda2_def (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24RawLambda2 rule d C₁ L_G ΔT p =
      C₁ ^ 2 * ΔT ^ (2 * p + 2) * samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT) := rfl

/-- Raw $W_3$ coefficient $\Lambda_{1, \mathrm{raw}}$ for sampling rules `1` and `3`. -/
def sr13RawLambda1 (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) : ℝ :=
  2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT⁻¹)
lemma sr13RawLambda1_def (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr13RawLambda1 rule d C₁ L_G ΔT p =
      2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT⁻¹) := rfl

/-- Raw $W_3$ coefficient $\Lambda_{2, \mathrm{raw}}$ for sampling rules `1` and `3`. -/
def sr13RawLambda2 (rule : SamplingRule) (d : ℕ) (C₁ L_G L_F ΔT : ℝ) (p : ℕ) : ℝ :=
  2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * (samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2)
lemma sr13RawLambda2_def (rule : SamplingRule) (d : ℕ) (C₁ L_G L_F ΔT : ℝ) (p : ℕ) :
    sr13RawLambda2 rule d C₁ L_G L_F ΔT p = 2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) *
      (samplingMomentFactor rule d * L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2) := rfl

/-- Raw $W_3$ coefficient $\Lambda_{3, \mathrm{raw}} = 4 C_1^2 \Delta T^{2p + 2}$ for rules `1`,
`3`. -/
def sr13RawLambda3 (C₁ ΔT : ℝ) (p : ℕ) : ℝ := 4 * C₁ ^ 2 * ΔT ^ (2 * p + 2)
lemma sr13RawLambda3_def (C₁ ΔT : ℝ) (p : ℕ) :
    sr13RawLambda3 C₁ ΔT p = 4 * C₁ ^ 2 * ΔT ^ (2 * p + 2) := rfl

/-- Repaired Peter–Paul constant $\Lambda_1 = (2 + \Delta T^{-1}) \Lambda_{1, \mathrm{raw}}$ for
rules `2`, `4`. -/
def sr24ConstLambda1 (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) : ℝ :=
  (2 + ΔT⁻¹) * sr24RawLambda1 rule d C₁ L_G ΔT p
lemma sr24ConstLambda1_def (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24ConstLambda1 rule d C₁ L_G ΔT p = (2 + ΔT⁻¹) * sr24RawLambda1 rule d C₁ L_G ΔT p := rfl

/-- Repaired Peter–Paul constant $\Lambda_2 = (2 + \Delta T^{-1}) \Lambda_{2, \mathrm{raw}}$ for
rules `2`, `4`. -/
def sr24ConstLambda2 (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) : ℝ :=
  (2 + ΔT⁻¹) * sr24RawLambda2 rule d C₁ L_G ΔT p
lemma sr24ConstLambda2_def (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24ConstLambda2 rule d C₁ L_G ΔT p = (2 + ΔT⁻¹) * sr24RawLambda2 rule d C₁ L_G ΔT p := rfl

/-- Repaired Peter–Paul constant $\Lambda_1 = (2 + \Delta T^{-1}) \Lambda_{1, \mathrm{raw}}$ for
rules `1`, `3`. -/
def sr13ConstLambda1 (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) : ℝ :=
  (2 + ΔT⁻¹) * sr13RawLambda1 rule d C₁ L_G ΔT p
lemma sr13ConstLambda1_def (rule : SamplingRule) (d : ℕ) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr13ConstLambda1 rule d C₁ L_G ΔT p = (2 + ΔT⁻¹) * sr13RawLambda1 rule d C₁ L_G ΔT p := rfl

/-- Repaired Peter–Paul constant $\Lambda_2 = (2 + \Delta T^{-1}) \Lambda_{2, \mathrm{raw}}$ for
rules `1`, `3`. -/
def sr13ConstLambda2 (rule : SamplingRule) (d : ℕ) (C₁ L_G L_F ΔT : ℝ) (p : ℕ) : ℝ :=
  (2 + ΔT⁻¹) * sr13RawLambda2 rule d C₁ L_G L_F ΔT p
lemma sr13ConstLambda2_def (rule : SamplingRule) (d : ℕ) (C₁ L_G L_F ΔT : ℝ) (p : ℕ) :
    sr13ConstLambda2 rule d C₁ L_G L_F ΔT p =
      (2 + ΔT⁻¹) * sr13RawLambda2 rule d C₁ L_G L_F ΔT p := rfl

/-- Repaired Peter–Paul constant $\Lambda_3 = (2 + \Delta T^{-1}) \Lambda_{3, \mathrm{raw}}$ for
rules `1`, `3`. -/
def sr13ConstLambda3 (C₁ ΔT : ℝ) (p : ℕ) : ℝ := (2 + ΔT⁻¹) * sr13RawLambda3 C₁ ΔT p
lemma sr13ConstLambda3_def (C₁ ΔT : ℝ) (p : ℕ) :
    sr13ConstLambda3 C₁ ΔT p = (2 + ΔT⁻¹) * sr13RawLambda3 C₁ ΔT p := rfl

lemma sr24RawLambda1_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr24RawLambda1 rule d C₁ L_G ΔT p := by
  rw [sr24RawLambda1_def]; have := samplingMomentFactor_nonneg rule d; positivity
lemma sr24RawLambda2_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr24RawLambda2 rule d C₁ L_G ΔT p := by
  rw [sr24RawLambda2_def]; have := samplingMomentFactor_nonneg rule d; positivity
lemma sr13RawLambda1_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr13RawLambda1 rule d C₁ L_G ΔT p := by
  rw [sr13RawLambda1_def]; have := samplingMomentFactor_nonneg rule d; positivity
lemma sr13RawLambda2_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G L_F : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr13RawLambda2 rule d C₁ L_G L_F ΔT p := by
  rw [sr13RawLambda2_def]; have := samplingMomentFactor_nonneg rule d; positivity
lemma sr13RawLambda3_nonneg (C₁ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) (p : ℕ) :
    0 ≤ sr13RawLambda3 C₁ ΔT p := by rw [sr13RawLambda3_def]; positivity
lemma sr24ConstLambda1_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr24ConstLambda1 rule d C₁ L_G ΔT p :=
  mul_nonneg (by positivity) (sr24RawLambda1_nonneg rule d C₁ L_G hΔT p)
lemma sr24ConstLambda2_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr24ConstLambda2 rule d C₁ L_G ΔT p :=
  mul_nonneg (by positivity) (sr24RawLambda2_nonneg rule d C₁ L_G hΔT p)
lemma sr13ConstLambda1_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr13ConstLambda1 rule d C₁ L_G ΔT p :=
  mul_nonneg (by positivity) (sr13RawLambda1_nonneg rule d C₁ L_G hΔT p)
lemma sr13ConstLambda2_nonneg (rule : SamplingRule) (d : ℕ) (C₁ L_G L_F : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT)
    (p : ℕ) : 0 ≤ sr13ConstLambda2 rule d C₁ L_G L_F ΔT p :=
  mul_nonneg (by positivity) (sr13RawLambda2_nonneg rule d C₁ L_G L_F hΔT p)
lemma sr13ConstLambda3_nonneg (C₁ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) (p : ℕ) :
    0 ≤ sr13ConstLambda3 C₁ ΔT p :=
  mul_nonneg (by positivity) (sr13RawLambda3_nonneg C₁ hΔT p)

@[simp, grind =] lemma sr24RawLambda1_one (rule : SamplingRule) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24RawLambda1 rule 1 C₁ L_G ΔT p = C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹) := by
  rw [sr24RawLambda1_def, samplingMomentFactor_one, mul_one]
@[simp, grind =] lemma sr24RawLambda2_one (rule : SamplingRule) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24RawLambda2 rule 1 C₁ L_G ΔT p = C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT) := by
  rw [sr24RawLambda2_def, samplingMomentFactor_one, mul_one]
@[simp, grind =] lemma sr13RawLambda1_one (rule : SamplingRule) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr13RawLambda1 rule 1 C₁ L_G ΔT p = 2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹) := by
  rw [sr13RawLambda1_def, samplingMomentFactor_one, mul_one]
@[simp, grind =] lemma sr13RawLambda2_one (rule : SamplingRule) (C₁ L_G L_F ΔT : ℝ) (p : ℕ) :
    sr13RawLambda2 rule 1 C₁ L_G L_F ΔT p =
      2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * (L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2) := by
  rw [sr13RawLambda2_def, samplingMomentFactor_one, one_mul]
@[simp, grind =] lemma sr24ConstLambda1_one (rule : SamplingRule) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24ConstLambda1 rule 1 C₁ L_G ΔT p =
      (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) := by
  rw [sr24ConstLambda1_def, sr24RawLambda1_one]
@[simp, grind =] lemma sr24ConstLambda2_one (rule : SamplingRule) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr24ConstLambda2 rule 1 C₁ L_G ΔT p =
      (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT)) := by
  rw [sr24ConstLambda2_def, sr24RawLambda2_one]
@[simp, grind =] lemma sr13ConstLambda1_one (rule : SamplingRule) (C₁ L_G ΔT : ℝ) (p : ℕ) :
    sr13ConstLambda1 rule 1 C₁ L_G ΔT p =
      (2 + ΔT⁻¹) * (2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) := by
  rw [sr13ConstLambda1_def, sr13RawLambda1_one]
@[simp, grind =] lemma sr13ConstLambda2_one (rule : SamplingRule) (C₁ L_G L_F ΔT : ℝ) (p : ℕ) :
    sr13ConstLambda2 rule 1 C₁ L_G L_F ΔT p =
      (2 + ΔT⁻¹) * (2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * (L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2)) := by
  rw [sr13ConstLambda2_def, sr13RawLambda2_one]

/-- Denominator-clearing identity for `Papers.arxiv_2211_05496.charRoot`: whenever $Y \ge 0$ and
$B < 1$, $\mathrm{charRoot}(X / (1 - B), Y / (1 - B)) =
(X + \sqrt{X^2 + 4 Y (1 - B)}) / (2 (1 - B))$. -/
theorem charRoot_div_one_sub (X : ℝ) {Y B : ℝ} (hY : 0 ≤ Y) (hB : B < 1) :
    charRoot (X / (1 - B)) (Y / (1 - B)) =
      (X + Real.sqrt (X ^ 2 + 4 * Y * (1 - B))) / (2 * (1 - B)) := by
  have hc : 0 < 1 - B := sub_pos.mpr hB
  have hc_ne : 1 - B ≠ 0 := hc.ne'
  have hdisc_eq : (X / (1 - B)) ^ 2 + 4 * (Y / (1 - B)) =
      (X ^ 2 + 4 * Y * (1 - B)) / (1 - B) ^ 2 := by field_simp
  rw [charRoot_def, hdisc_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]; field_simp

end Constants

/-! ### 2. First-Sweep Bridges and $W_3$ Second-Moment Bounds -/

section FirstSweepEq
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- At sweep `0`, `spararealSamplingIter` has the same `mse` as zero-noise `spararealIter`. -/
theorem mse_spararealSamplingIter_zero_eq (P : Measure Ω) (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) (n : ℕ) :
    mse P u (spararealSamplingIter rule G F u₀ raw) 0 n =
      mse P u (spararealIter G F u₀ (0 : ℕ → ℕ → Ω → Fin d → ℝ)) 0 n := by
  rw [mse_def, mse_def]; simp only [spararealSamplingIter_zero_iter, spararealIter_zero_iter]

/-- At sweep `1`, `spararealSamplingIter` has the same `mse` as zero-noise `spararealIter`. -/
theorem mse_spararealSamplingIter_one_eq (P : Measure Ω) (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) (n : ℕ) :
    mse P u (spararealSamplingIter rule G F u₀ raw) 1 n =
      mse P u (spararealIter G F u₀ (0 : ℕ → ℕ → Ω → Fin d → ℝ)) 1 n := by
  rw [mse_def, mse_def]; simp only [spararealSamplingIter_one_iter, spararealIter_one_iter]

/-- At sweep `0`, `spararealSamplingIter` has the same `maxMse` as zero-noise `spararealIter`. -/
theorem maxMse_spararealSamplingIter_zero_eq (P : Measure Ω) (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) (N : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 =
      maxMse P u (spararealIter G F u₀ (0 : ℕ → ℕ → Ω → Fin d → ℝ)) N 0 := by
  rw [maxMse_def, maxMse_def, funext (mse_spararealSamplingIter_zero_eq P rule G F u₀ u raw)]

/-- At sweep `1`, `spararealSamplingIter` has the same `maxMse` as zero-noise `spararealIter`. -/
theorem maxMse_spararealSamplingIter_one_eq (P : Measure Ω) (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) (N : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N 1 =
      maxMse P u (spararealIter G F u₀ (0 : ℕ → ℕ → Ω → Fin d → ℝ)) N 1 := by
  rw [maxMse_def, maxMse_def, funext (mse_spararealSamplingIter_one_eq P rule G F u₀ u raw)]
end FirstSweepEq

section FirstSweepBounds
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Deterministic first-sweep slice recurrence $e^1_{n + 1} \le A \hat{e}^0 + B e^1_n$ for
`Papers.arxiv_2211_05496.spararealSamplingIter` under a probability measure $P$. -/
theorem mse_spararealSamplingIter_one_succ_le (rule : SamplingRule)
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ} {u : ℕ → Fin d → ℝ}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) {n : ℕ} (hn : n < N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) 1 (n + 1) ≤
      spararealConstA C₁ ΔT p * maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 +
        spararealConstB L_G ΔT * mse P u (spararealSamplingIter rule G F u₀ raw) 1 n := by
  rw [mse_spararealSamplingIter_one_eq, mse_spararealSamplingIter_one_eq,
    maxMse_spararealSamplingIter_zero_eq]
  exact mse_spararealIter_one_succ_le hu₀ hu hDefect hLipG 0 hn

/-- Deterministic first-sweep closed-form bound $e^1_n \le \hat{e}^0 A \sum_{i = 0}^{n - 2} B^i$
for `Papers.arxiv_2211_05496.spararealSamplingIter` across all slices $1 \le n \le N$. -/
theorem mse_spararealSamplingIter_one_le (rule : SamplingRule)
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ} {u : ℕ → Fin d → ℝ}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) 1 n ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 * spararealConstA C₁ ΔT p *
        ∑ i ∈ Finset.range (n - 1), spararealConstB L_G ΔT ^ i := by
  rw [mse_spararealSamplingIter_one_eq, maxMse_spararealSamplingIter_zero_eq]
  exact mse_spararealIter_one_le hu₀ hu hDefect hLipG 0 hn1 hnN

/-- Deterministic first-sweep maximal mean-square error bound
$\hat{e}^1 \le \frac{A}{1 - B} \hat{e}^0$ for `Papers.arxiv_2211_05496.spararealSamplingIter`
when $B < 1$. -/
theorem maxMse_spararealSamplingIter_one_le (rule : SamplingRule)
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ} {u : ℕ → Fin d → ℝ}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hB : spararealConstB L_G ΔT < 1) (raw : ℕ → ℕ → Ω → Fin d → ℝ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N 1 ≤
      (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) *
        maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 := by
  rw [maxMse_spararealSamplingIter_one_eq, maxMse_spararealSamplingIter_zero_eq]
  exact maxMse_spararealIter_one_le hu₀ hu hDefect hLipG hB 0
end FirstSweepBounds

section TechnicalHelpers
private lemma integral_add₃ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    (∫ ω, f₁ ω + f₂ ω + f₃ ω ∂P) = (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add₄ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    (∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂P) =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
  have h₁₂₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := (h₁.add h₂).add h₃
  rw [integral_add h₁₂₃ h₄, integral_add₃ h₁ h₂ h₃]

private lemma continuous_of_prop_lip {E : Type*} [SeminormedAddCommGroup E] {Φ : E → E} {L : ℝ}
    (hLip : HasPropagatorLipschitz Φ L) : Continuous Φ :=
  ((hasPropagatorLipschitz_iff_lipschitzWith Φ hLip.pos).mp hLip).continuous

private lemma norm_defect_sq_le {E : Type*} [SeminormedAddCommGroup E] {G F : E → E}
    {C₁ ΔT : ℝ} {p : ℕ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (x y : E) :
    ‖(F x - G x) - (F y - G y)‖ ^ 2 ≤ C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖x - y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (hDefect.norm_defect_sub_le x y) 2).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul]; ring_nf

private lemma norm_lip_sq_le {E : Type*} [SeminormedAddCommGroup E] {Φ : E → E} {L : ℝ}
    (hLip : HasPropagatorLipschitz Φ L) (x y : E) : ‖Φ x - Φ y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (hLip.norm_sub_le x y) 2).trans_eq (mul_pow _ _ 2)

private lemma continuous_samplingStd_pair {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG : Continuous G) :
    Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ samplingStd G q.1 q.2) :=
  continuous_pi fun i ↦ by
    simp only [samplingStd_apply]
    exact (((continuous_apply i).comp (hG.comp continuous_fst)).sub
      ((continuous_apply i).comp (hG.comp continuous_snd))).abs

private lemma measurable_sampledPerturbation_comp {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (rule : SamplingRule) {G F : (Fin d → ℝ) → (Fin d → ℝ)} {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    {uPrevSlice uCurrSlice uCurr rawVec : Ω₀ → Fin d → ℝ}
    (hPrev : Measurable uPrevSlice) (hCurrPrev : Measurable uCurrSlice)
    (hCurr : Measurable uCurr) (hRaw : Measurable rawVec) :
    Measurable (fun ω ↦ sampledPerturbation G F (uCurr ω)
      (sampledAlpha rule G F (uPrevSlice ω) (uCurrSlice ω) (uCurr ω) (rawVec ω))) := by
  have hG_c := continuous_of_prop_lip hLipG
  have hF_c := continuous_of_prop_lip (hDefect.hasPropagatorLipschitz_fine hLipG)
  have hStd_m := (continuous_samplingStd_pair hG_c).measurable.comp (hCurrPrev.prodMk hPrev)
  have hNoise_m := (measurable_samplingNoiseVec rule).comp hRaw
  have hhad_m : Measurable (fun ω ↦ samplingStd G (uCurrSlice ω) (uPrevSlice ω) *
      samplingNoiseVec rule (rawVec ω)) := measurable_pi_iff.mpr fun i ↦ by
    simp only [Pi.mul_apply]
    exact ((measurable_pi_apply i).comp hStd_m).mul ((measurable_pi_apply i).comp hNoise_m)
  have hsplit : (rule = .rule2 ∨ rule = .rule4) ∨ (rule = .rule1 ∨ rule = .rule3) := by
    cases rule <;> simp
  have hα_m : Measurable (fun ω ↦
      sampledAlpha rule G F (uPrevSlice ω) (uCurrSlice ω) (uCurr ω) (rawVec ω)) := by
    rcases hsplit with hr24 | hr13
    · simp_rw [sampledAlpha_eq_add_samplingNoiseVec_of_rule24 hr24]; exact hCurr.add hhad_m
    · simp_rw [sampledAlpha_eq_add_samplingNoiseVec_of_rule13 hr13]
      exact (hF_c.measurable.comp hPrev).add hhad_m
  simp_rw [sampledPerturbation_def]
  exact ((hF_c.measurable.comp hα_m).sub (hG_c.measurable.comp hα_m)).sub
    ((hF_c.measurable.comp hCurr).sub (hG_c.measurable.comp hCurr))
end TechnicalHelpers

section PerturbationSecondMoments
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)}
  {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

/-- Consecutive-iterate mean-square difference bound via Peter–Paul with $\delta = \Delta T$:
$\mathbb{E}[\|U^k_m - U^{k - 1}_m\|^2] \le (1 + \Delta T^{-1}) e^k_m + (1 + \Delta T) e^{k - 1}_m$
for every sweep $k$ and slice $m$. -/
theorem integral_norm_iter_sub_sq_spararealSamplingIter_le (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k m : ℕ) :
    (∫ ω, ‖spararealSamplingIter rule G F u₀ raw k m ω -
          spararealSamplingIter rule G F u₀ raw (k - 1) m ω‖ ^ 2 ∂P) ≤
      (1 + ΔT⁻¹) * mse P u (spararealSamplingIter rule G F u₀ raw) k m +
        (1 + ΔT) * mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) m := by
  let U := spararealSamplingIter rule G F u₀ raw
  have hInt_diff :=
    integrable_norm_iter_sub_sq_spararealSamplingIter (u₀ := u₀) hDefect hLipG hDraws k m (k - 1) m
  have hInt_k :=
    integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG hDraws k m
  have hInt_k1 :=
    integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG hDraws (k - 1) m
  have hpw : ∀ ω, ‖U k m ω - U (k - 1) m ω‖ ^ 2 ≤
      (1 + ΔT⁻¹) * ‖u m - U k m ω‖ ^ 2 + (1 + ΔT) * ‖u m - U (k - 1) m ω‖ ^ 2 := fun ω ↦ by
    rw [show U k m ω - U (k - 1) m ω = (U k m ω - u m) + (u m - U (k - 1) m ω) by abel]
    refine (norm_add_sq_le (U k m ω - u m) (u m - U (k - 1) m ω) hDefect.step_pos).trans_eq ?_
    rw [norm_sub_rev (U k m ω) (u m)]
  have hmono := integral_mono hInt_diff
    ((hInt_k.const_mul (1 + ΔT⁻¹)).add (hInt_k1.const_mul (1 + ΔT))) hpw
  dsimp only [Pi.add_apply] at hmono
  rwa [integral_add (hInt_k.const_mul _) (hInt_k1.const_mul _),
    integral_const_mul, integral_const_mul, ← mse_def, ← mse_def] at hmono

private lemma integrable_norm_lip_sq (u₀ : Fin d → ℝ)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw)
    {Φ : (Fin d → ℝ) → (Fin d → ℝ)} {L : ℝ} (hLip : HasPropagatorLipschitz Φ L) (k n : ℕ) :
    Integrable (fun ω ↦ ‖Φ (spararealSamplingIter rule G F u₀ raw k n ω)‖ ^ 2) P := by
  let U := spararealSamplingIter rule G F u₀ raw
  have hU_m := measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k n
  have hU_int := integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k n
  have hdom : Integrable (fun ω ↦ 2 * ‖Φ 0‖ ^ 2 + 2 * L ^ 2 * ‖U k n ω‖ ^ 2) P :=
    (integrable_const (2 * ‖Φ 0‖ ^ 2)).add (hU_int.const_mul (2 * L ^ 2))
  have hmeas : Measurable (fun ω ↦ ‖Φ (U k n ω)‖ ^ 2) :=
    (((continuous_of_prop_lip hLip).measurable.comp hU_m).norm).pow_const 2
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h0 := hLip.norm_sub_le (U k n ω) 0; rw [sub_zero] at h0
  have hle : ‖Φ (U k n ω)‖ ≤ ‖Φ 0‖ + L * ‖U k n ω‖ :=
    by linarith [norm_le_norm_sub_add (Φ (U k n ω)) (Φ 0)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (by nlinarith [sq_nonneg (‖Φ 0‖ - L * ‖U k n ω‖)])

/-- Square-integrability of the state-dependent defect perturbation
`ω ↦ ‖sampledPerturbation G F (U k n ω) (α k n ω)‖ ^ 2` for every sampling rule and all $k, n$. -/
theorem integrable_norm_sampledPerturbation_sq (u₀ : Fin d → ℝ)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    Integrable (fun ω ↦ ‖sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
      (sampledAlpha rule G F (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
        (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
        (spararealSamplingIter rule G F u₀ raw k n ω) (raw k n ω))‖ ^ 2) P := by
  let U := spararealSamplingIter rule G F u₀ raw
  let had (ω : Ω) :=
    samplingStd G (U k (n - 1) ω) (U (k - 1) (n - 1) ω) * samplingNoiseVec rule (raw k n ω)
  let α (ω : Ω) :=
    sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω) (U k n ω) (raw k n ω)
  have hpert_m : Measurable (fun ω ↦ ‖sampledPerturbation G F (U k n ω) (α ω)‖ ^ 2) :=
    ((measurable_sampledPerturbation_comp rule hDefect hLipG
      (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws (k - 1) (n - 1))
      (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k (n - 1))
      (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k n)
      (hDraws.measurable k n)).norm).pow_const 2
  have hhad_int : Integrable (fun ω ↦ ‖had ω‖ ^ 2) P :=
    integrable_norm_samplingStd_mul_samplingNoiseVec_sq (u₀ := u₀) hDefect hLipG hDraws k n
  let c : ℝ := C₁ ^ 2 * ΔT ^ (2 * p + 2)
  have hc_nn : 0 ≤ c := mul_nonneg (sq_nonneg _) (pow_nonneg hDefect.step_pos.le _)
  have hpert_le : ∀ ω, ‖sampledPerturbation G F (U k n ω) (α ω)‖ ^ 2 ≤ c * ‖α ω - U k n ω‖ ^ 2 :=
    fun ω ↦ norm_defect_sq_le hDefect (α ω) (U k n ω)
  have hsplit : (rule = .rule2 ∨ rule = .rule4) ∨ (rule = .rule1 ∨ rule = .rule3) := by
    cases rule <;> simp
  rcases hsplit with hr24 | hr13
  · refine Integrable.mono' (hhad_int.const_mul c) hpert_m.aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hpert_le ω).trans_eq (by dsimp only [α, had]; rw [sampledAlpha_sub_of_rule24 hr24])
  · have hF_int := integrable_norm_lip_sq u₀ hDefect hLipG hDraws
      (hDefect.hasPropagatorLipschitz_fine hLipG) (k - 1) (n - 1)
    have hU_int := integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k n
    have hdom : Integrable (fun ω ↦ c * (4 * ‖F (U (k - 1) (n - 1) ω)‖ ^ 2 +
        4 * ‖U k n ω‖ ^ 2 + 2 * ‖had ω‖ ^ 2)) P :=
      (((hF_int.const_mul 4).add (hU_int.const_mul 4)).add (hhad_int.const_mul 2)).const_mul c
    refine Integrable.mono' hdom hpert_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (hpert_le ω).trans (mul_le_mul_of_nonneg_left ?_ hc_nn)
    dsimp only [α]; rw [sampledAlpha_sub_of_rule13 hr13]
    have h1 := norm_add_sq_le_two_mul (F (U (k - 1) (n - 1) ω) - U k n ω) (had ω)
    have h2 : ‖F (U (k - 1) (n - 1) ω) - U k n ω‖ ^ 2 ≤
        2 * (‖F (U (k - 1) (n - 1) ω)‖ ^ 2 + ‖U k n ω‖ ^ 2) := by
      simpa only [sub_eq_add_neg, norm_neg] using
        norm_add_sq_le_two_mul (F (U (k - 1) (n - 1) ω)) (-U k n ω)
    linarith

/-- Second-moment bound on the state-dependent perturbation $W_3$ for sampling rules `2` and `4`:
$\mathbb{E}[\|\Xi^k_n\|^2] \le \Lambda_{1, \mathrm{raw}} e^k_{n - 1} +
\Lambda_{2, \mathrm{raw}} e^{k - 1}_{n - 1}$. -/
theorem integral_norm_sampledPerturbation_sq_le_of_rule24
    (hr : rule = .rule2 ∨ rule = .rule4) (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    (∫ ω, ‖sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
          (sampledAlpha rule G F (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
            (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
            (spararealSamplingIter rule G F u₀ raw k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤
      sr24RawLambda1 rule d C₁ L_G ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) k (n - 1) +
        sr24RawLambda2 rule d C₁ L_G ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) (n - 1) := by
  let U := spararealSamplingIter rule G F u₀ raw
  let had (ω : Ω) :=
    samplingStd G (U k (n - 1) ω) (U (k - 1) (n - 1) ω) * samplingNoiseVec rule (raw k n ω)
  let c : ℝ := C₁ ^ 2 * ΔT ^ (2 * p + 2)
  have hc_nn : 0 ≤ c := mul_nonneg (sq_nonneg _) (pow_nonneg hDefect.step_pos.le _)
  have hpert_int := integrable_norm_sampledPerturbation_sq u₀ hDefect hLipG hDraws k n
  have hhad_int : Integrable (fun ω ↦ ‖had ω‖ ^ 2) P :=
    integrable_norm_samplingStd_mul_samplingNoiseVec_sq (u₀ := u₀) hDefect hLipG hDraws k n
  have hpw : ∀ ω, ‖sampledPerturbation G F (U k n ω)
      (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
        (U k n ω) (raw k n ω))‖ ^ 2 ≤ c * ‖had ω‖ ^ 2 := fun ω ↦
    (norm_defect_sq_le hDefect _ (U k n ω)).trans_eq (by rw [sampledAlpha_sub_of_rule24 hr])
  have h1 := (integral_mono hpert_int (hhad_int.const_mul c) hpw).trans_eq (integral_const_mul c _)
  have h2 :=
    integral_norm_samplingStd_mul_samplingNoiseVec_sq_le (u₀ := u₀) hDefect hLipG hDraws k n
  have h3 := integral_norm_iter_sub_sq_spararealSamplingIter_le u₀ u hDefect hLipG hDraws k (n - 1)
  have hκL_nn : 0 ≤ samplingMomentFactor rule d * L_G ^ 2 :=
    mul_nonneg (samplingMomentFactor_nonneg rule d) (sq_nonneg _)
  refine h1.trans ((mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left h3 hκL_nn)) hc_nn).trans_eq ?_)
  dsimp only [c]; rw [sr24RawLambda1_def, sr24RawLambda2_def]; ring

/-- Second-moment bound on the state-dependent perturbation $W_3$ for sampling rules `1` and `3`:
for $1 \le n \le N$, under `IsExactFlowOn F N u` and `HasPropagatorLipschitz F L_F`,
$\mathbb{E}[\|\Xi^k_n\|^2] \le \Lambda_{1, \mathrm{raw}} e^k_{n - 1} +
\Lambda_{2, \mathrm{raw}} e^{k - 1}_{n - 1} + \Lambda_{3, \mathrm{raw}} e^k_n$. -/
theorem integral_norm_sampledPerturbation_sq_le_of_rule13
    (hr : rule = .rule1 ∨ rule = .rule3) (u₀ : Fin d → ℝ) {N : ℕ} {u : ℕ → Fin d → ℝ}
    (hu : IsExactFlowOn F N u) {L_F : ℝ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hLipF : HasPropagatorLipschitz F L_F)
    (hDraws : HasIndependentSamplingDraws P rule raw)
    (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (∫ ω, ‖sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
          (sampledAlpha rule G F (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
            (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
            (spararealSamplingIter rule G F u₀ raw k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤
      sr13RawLambda1 rule d C₁ L_G ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) k (n - 1) +
        sr13RawLambda2 rule d C₁ L_G L_F ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) (n - 1) +
        sr13RawLambda3 C₁ ΔT p * mse P u (spararealSamplingIter rule G F u₀ raw) k n := by
  let U := spararealSamplingIter rule G F u₀ raw
  let had (ω : Ω) :=
    samplingStd G (U k (n - 1) ω) (U (k - 1) (n - 1) ω) * samplingNoiseVec rule (raw k n ω)
  let c : ℝ := C₁ ^ 2 * ΔT ^ (2 * p + 2)
  have hc_nn : 0 ≤ c := mul_nonneg (sq_nonneg _) (pow_nonneg hDefect.step_pos.le _)
  have hun_eq : u n = F (u (n - 1)) := by rw [← Nat.sub_add_cancel hn1]; exact hu.succ (by omega)
  have hpert_int := integrable_norm_sampledPerturbation_sq u₀ hDefect hLipG hDraws k n
  have hhad_int : Integrable (fun ω ↦ ‖had ω‖ ^ 2) P :=
    integrable_norm_samplingStd_mul_samplingNoiseVec_sq (u₀ := u₀) hDefect hLipG hDraws k n
  have hInt_prev := integrable_norm_sub_sq_spararealSamplingIter
    (u₀ := u₀) (u := u) hDefect hLipG hDraws (k - 1) (n - 1)
  have hInt_curr :=
    integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG hDraws k n
  have hpw : ∀ ω, ‖sampledPerturbation G F (U k n ω)
      (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
        (U k n ω) (raw k n ω))‖ ^ 2 ≤
      4 * c * L_F ^ 2 * ‖u (n - 1) - U (k - 1) (n - 1) ω‖ ^ 2 +
        4 * c * ‖u n - U k n ω‖ ^ 2 + 2 * c * ‖had ω‖ ^ 2 := fun ω ↦ by
    have hb_sq := norm_defect_sq_le hDefect
      (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω) (U k n ω) (raw k n ω)) (U k n ω)
    rw [sampledAlpha_sub_of_rule13 hr] at hb_sq
    have hsplit1 := norm_add_sq_le_two_mul (F (U (k - 1) (n - 1) ω) - U k n ω) (had ω)
    have hsplit2 : ‖F (U (k - 1) (n - 1) ω) - U k n ω‖ ^ 2 ≤
        2 * (L_F ^ 2 * ‖u (n - 1) - U (k - 1) (n - 1) ω‖ ^ 2 + ‖u n - U k n ω‖ ^ 2) := by
      rw [show F (U (k - 1) (n - 1) ω) - U k n ω =
        (F (U (k - 1) (n - 1) ω) - F (u (n - 1))) + (u n - U k n ω) by rw [hun_eq]; abel]
      have hF_sq := norm_lip_sq_le hLipF (u (n - 1)) (U (k - 1) (n - 1) ω)
      rw [norm_sub_rev (F (u (n - 1)))] at hF_sq
      linarith [norm_add_sq_le_two_mul (F (U (k - 1) (n - 1) ω) - F (u (n - 1))) (u n - U k n ω)]
    have hcomb : ‖(F (U (k - 1) (n - 1) ω) - U k n ω) + had ω‖ ^ 2 ≤
        4 * L_F ^ 2 * ‖u (n - 1) - U (k - 1) (n - 1) ω‖ ^ 2 +
          4 * ‖u n - U k n ω‖ ^ 2 + 2 * ‖had ω‖ ^ 2 := by linarith
    exact hb_sq.trans ((mul_le_mul_of_nonneg_left hcomb hc_nn).trans_eq (by dsimp only [c]; ring))
  have ht1 := hInt_prev.const_mul (4 * c * L_F ^ 2); have ht2 := hInt_curr.const_mul (4 * c)
  have ht3 := hhad_int.const_mul (2 * c)
  have hmono := integral_mono hpert_int ((ht1.add ht2).add ht3) hpw
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add₃ ht1 ht2 ht3, integral_const_mul, integral_const_mul, integral_const_mul,
    ← mse_def, ← mse_def] at hmono
  have h2 :=
    integral_norm_samplingStd_mul_samplingNoiseVec_sq_le (u₀ := u₀) hDefect hLipG hDraws k n
  have h3 := integral_norm_iter_sub_sq_spararealSamplingIter_le u₀ u hDefect hLipG hDraws k (n - 1)
  have hκL_nn : 0 ≤ samplingMomentFactor rule d * L_G ^ 2 :=
    mul_nonneg (samplingMomentFactor_nonneg rule d) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left h3 hκL_nn)) (mul_nonneg zero_le_two hc_nn)
  dsimp only [c] at hmono hmul
  rw [sr13RawLambda1_def, sr13RawLambda2_def, sr13RawLambda3_def]; linarith
end PerturbationSecondMoments

/-! ### 3. Repaired Five-Term Recurrences, Three-Term Maximal Recurrences, and Linear Bounds -/

section StateDependentMaxHelpers
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma mse_spararealSamplingIter_le_maxMse (P : Measure Ω) (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) {u₀ : Fin d → ℝ} {N : ℕ} {u : ℕ → Fin d → ℝ}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    (m : ℕ) (hm : m ≤ N) (j : ℕ) :
    mse P u (spararealSamplingIter rule G F u₀ raw) j m ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N j := by
  cases m with
  | zero =>
    rw [mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw (Nat.zero_le j) (Nat.zero_le N)]
    exact maxMse_nonneg P u _ N j
  | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm j

private lemma maxMse_succ_le_of_five_term {P : Measure Ω} {rule : SamplingRule}
    {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ} {u : ℕ → Fin d → ℝ}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {raw : ℕ → ℕ → Ω → Fin d → ℝ}
    {A_eff B Λ₁ Λ₂ : ℝ} (hA : 0 ≤ A_eff) (hB_nn : 0 ≤ B) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (hB : B < 1) {k : ℕ}
    (hstep : ∀ n < N, mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) (n + 1) ≤
      A_eff * mse P u (spararealSamplingIter rule G F u₀ raw) k n +
        B * mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) n +
        Λ₁ * mse P u (spararealSamplingIter rule G F u₀ raw) k (n - 1) +
        Λ₂ * mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) (n - 1)) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N (k + 1) ≤
      ((A_eff + Λ₁) / (1 - B)) * maxMse P u (spararealSamplingIter rule G F u₀ raw) N k +
        (Λ₂ / (1 - B)) * maxMse P u (spararealSamplingIter rule G F u₀ raw) N (k - 1) := by
  let U := spararealSamplingIter rule G F u₀ raw
  by_cases hN : 1 ≤ N
  · have hB_pos : 0 < 1 - B := sub_pos.mpr hB
    have hsup : maxMse P u U N (k + 1) ≤ (A_eff + Λ₁) * maxMse P u U N k +
        B * maxMse P u U N (k + 1) + Λ₂ * maxMse P u U N (k - 1) := by
      rw [maxMse_le_iff P u U hN (k + 1)]; intro n hn1 hnN; cases n with
      | zero => omega
      | succ m =>
        have hb1 := mse_spararealSamplingIter_le_maxMse P rule G F hu₀ hu raw m (by omega) k
        have hb2 := mse_spararealSamplingIter_le_maxMse P rule G F hu₀ hu raw m (by omega) (k + 1)
        have hb3 := mse_spararealSamplingIter_le_maxMse P rule G F hu₀ hu raw (m - 1) (by omega) k
        have hb4 :=
          mse_spararealSamplingIter_le_maxMse P rule G F hu₀ hu raw (m - 1) (by omega) (k - 1)
        exact ((hstep m hnN).trans (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hb1 hA) (mul_le_mul_of_nonneg_left hb2 hB_nn))
          (mul_le_mul_of_nonneg_left hb3 hΛ₁)) (mul_le_mul_of_nonneg_left hb4 hΛ₂))).trans_eq
          (by ring)
    have hmul : (1 - B) * maxMse P u U N (k + 1) ≤
        (A_eff + Λ₁) * maxMse P u U N k + Λ₂ * maxMse P u U N (k - 1) := by linarith
    exact ((le_div_iff₀' hB_pos).mpr hmul).trans_eq (by ring)
  · simp only [Nat.not_le, Nat.lt_one_iff] at hN; subst hN; simp [maxMse_zero]
end StateDependentMaxHelpers

section StateDependentBounds
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ}
  {u : ℕ → Fin d → ℝ} {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

private lemma mse_step_three_term_sampling_le (u₀ : Fin d → ℝ) {k n : ℕ}
    (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hExact : u (n + 1) = F (u n))
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) {Λraw : ℝ}
    (hnoise_bound : (∫ ω, ‖sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
      (sampledAlpha rule G F (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
        (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
        (spararealSamplingIter rule G F u₀ raw k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤ Λraw) :
    mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) (n + 1) ≤
      spararealConstA C₁ ΔT p * mse P u (spararealSamplingIter rule G F u₀ raw) k n +
        spararealConstB L_G ΔT * mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) n +
        (2 + ΔT⁻¹) * Λraw := by
  let U := spararealSamplingIter rule G F u₀ raw
  let noise (ω : Ω) := sampledPerturbation G F (U k n ω)
    (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω) (U k n ω) (raw k n ω))
  have hΔT : 0 < ΔT := hDefect.step_pos
  have ht1 := (integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG
    hDraws k n).const_mul (spararealConstA C₁ ΔT p)
  have ht2 := (integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG
    hDraws (k + 1) n).const_mul (spararealConstB L_G ΔT)
  have ht3 := (integrable_norm_sampledPerturbation_sq u₀ hDefect hLipG hDraws k n).const_mul
    (2 + ΔT⁻¹)
  have hpw : ∀ ω, ‖u (n + 1) - U (k + 1) (n + 1) ω‖ ^ 2 ≤
      spararealConstA C₁ ΔT p * ‖u n - U k n ω‖ ^ 2 +
        spararealConstB L_G ΔT * ‖u n - U (k + 1) n ω‖ ^ 2 +
        (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 := fun ω ↦ by
    let W₁ := (F (u n) - G (u n)) - (F (U k n ω) - G (U k n ω))
    let W₂ := G (u n) - G (U (k + 1) n ω); let W₃ := -noise ω
    have hid : u (n + 1) - U (k + 1) (n + 1) ω = W₁ + W₂ + W₃ := by
      dsimp only [U, W₁, W₂, W₃, noise]
      rw [hExact, spararealSamplingIter_succ_iter_succ_slice_of_one_le rule G F u₀ raw hk hn1 ω]
      abel
    rw [hid, spararealConstA_def, spararealConstB_def]
    refine (norm_add_three_sq_le_step W₁ W₂ W₃ hΔT).trans ?_
    rw [show ‖W₃‖ ^ 2 = ‖noise ω‖ ^ 2 from norm_neg (noise ω) ▸ rfl]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (norm_defect_sq_le hDefect (u n) (U k n ω)) (by positivity))
      (mul_le_mul_of_nonneg_left (norm_lip_sq_le hLipG (u n) (U (k + 1) n ω)) (by positivity)))
      le_rfl).trans_eq (by ring)
  have hmono := integral_mono (integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u)
    hDefect hLipG hDraws (k + 1) (n + 1)) ((ht1.add ht2).add ht3) hpw
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add₃ ht1 ht2 ht3, integral_const_mul, integral_const_mul, integral_const_mul,
    ← mse_def, ← mse_def, ← mse_def] at hmono
  have h2_pos : 0 ≤ 2 + ΔT⁻¹ := by positivity
  exact hmono.trans (by gcongr)

private lemma maxMse_le_pow_charRoot_of_five_term (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {A_eff Λ₁ Λ₂ : ℝ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hA_le : spararealConstA C₁ ΔT p ≤ A_eff + Λ₁)
    (hΛ₂ : 0 ≤ Λ₂) (hB : spararealConstB L_G ΔT < 1)
    (hmax_step : ∀ j, 1 ≤ j → maxMse P u (spararealSamplingIter rule G F u₀ raw) N (j + 1) ≤
      ((A_eff + Λ₁) / (1 - spararealConstB L_G ΔT)) *
          maxMse P u (spararealSamplingIter rule G F u₀ raw) N j +
        (Λ₂ / (1 - spararealConstB L_G ΔT)) *
          maxMse P u (spararealSamplingIter rule G F u₀ raw) N (j - 1))
    (k : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N k ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 *
        ((A_eff + Λ₁ + Real.sqrt ((A_eff + Λ₁) ^ 2 + 4 * Λ₂ * (1 - spararealConstB L_G ΔT))) /
          (2 * (1 - spararealConstB L_G ΔT))) ^ k := by
  let U := spararealSamplingIter rule G F u₀ raw; let B := spararealConstB L_G ΔT
  let a := (A_eff + Λ₁) / (1 - B); let b := Λ₂ / (1 - B)
  have hB_pos : 0 < 1 - B := sub_pos.mpr hB
  have ha : 0 ≤ a :=
    div_nonneg ((spararealConstA_nonneg C₁ hDefect.step_pos p).trans hA_le) hB_pos.le
  have hb : 0 ≤ b := div_nonneg hΛ₂ hB_pos.le
  have he1 : maxMse P u U N 1 ≤ maxMse P u U N 0 * charRoot a b := by
    have h1 := maxMse_spararealSamplingIter_one_le (P := P) rule hu₀ hu hDefect hLipG hB raw
    have hroot := (div_le_div_of_nonneg_right hA_le hB_pos.le).trans (le_charRoot hb)
    exact (h1.trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_left hroot (maxMse_nonneg P u U N 0))
  have hbound := two_step_rec_le_pow_charRoot ha hb he1 hmax_step k
  rwa [charRoot_div_one_sub (A_eff + Λ₁) hΛ₂ hB] at hbound

/-- Repaired five-term slicewise mean-square error recurrence for sampling rules `2` and `4`:
for every sweep $k \ge 1$ and slice $n < N$, $e^{k + 1}_{n + 1} \le A e^k_n + B e^{k + 1}_n +
\Lambda_1 e^k_{n - 1} + \Lambda_2 e^{k - 1}_{n - 1}$. -/
theorem mse_spararealSamplingIter_succ_succ_le_of_rule24 (hr : rule = .rule2 ∨ rule = .rule4)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n < N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) (n + 1) ≤
      spararealConstA C₁ ΔT p * mse P u (spararealSamplingIter rule G F u₀ raw) k n +
        spararealConstB L_G ΔT * mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) n +
        sr24ConstLambda1 rule d C₁ L_G ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) k (n - 1) +
        sr24ConstLambda2 rule d C₁ L_G ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) (n - 1) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  cases n with
  | zero =>
    rw [mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw (by omega) (by omega)]
    have := spararealConstA_nonneg C₁ hΔT p; have := spararealConstB_nonneg L_G hΔT.le
    have := sr24ConstLambda1_nonneg rule d C₁ L_G hΔT p
    have := sr24ConstLambda2_nonneg rule d C₁ L_G hΔT p
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) k 0
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) (k + 1) 0
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) (k - 1) 0; positivity
  | succ m =>
    refine (mse_step_three_term_sampling_le u₀ hk (Nat.succ_pos m) (hu.succ hn) hDefect hLipG
      hDraws (integral_norm_sampledPerturbation_sq_le_of_rule24 hr u₀ u hDefect hLipG hDraws
        k (m + 1))).trans_eq ?_
    rw [sr24ConstLambda1_def, sr24ConstLambda2_def]; ring

/-- Three-term maximal mean-square error recurrence for sampling rules `2` and `4` when $B < 1$:
for $k \ge 1$, $\hat{e}^{k + 1} \le \frac{A + \Lambda_1}{1 - B} \hat{e}^k +
\frac{\Lambda_2}{1 - B} \hat{e}^{k - 1}$. -/
theorem maxMse_spararealSamplingIter_succ_le_of_rule24 (hr : rule = .rule2 ∨ rule = .rule4)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N (k + 1) ≤
      ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
          (1 - spararealConstB L_G ΔT)) * maxMse P u (spararealSamplingIter rule G F u₀ raw) N k +
        (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT)) *
          maxMse P u (spararealSamplingIter rule G F u₀ raw) N (k - 1) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  exact maxMse_succ_le_of_five_term hu₀ hu (spararealConstA_nonneg C₁ hΔT p)
    (spararealConstB_nonneg L_G hΔT.le) (sr24ConstLambda1_nonneg rule d C₁ L_G hΔT p)
    (sr24ConstLambda2_nonneg rule d C₁ L_G hΔT p) hB fun n hn ↦
      mse_spararealSamplingIter_succ_succ_le_of_rule24 hr hu₀ hu hDefect hLipG hDraws hk hn

/-- **Linear maximal mean-square error bound for state-dependent sampling rules `2` and `4`** in
arbitrary dimension $d \in \mathbb{N}$ when $B < 1$. -/
theorem linear_bound_rule24 (hr : rule = .rule2 ∨ rule = .rule4)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) (k : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N k ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 *
        ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p +
            Real.sqrt ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) ^ 2 +
              4 * sr24ConstLambda2 rule d C₁ L_G ΔT p * (1 - spararealConstB L_G ΔT))) /
          (2 * (1 - spararealConstB L_G ΔT))) ^ k := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hL1 := sr24ConstLambda1_nonneg rule d C₁ L_G hΔT p
  have hL2 := sr24ConstLambda2_nonneg rule d C₁ L_G hΔT p
  exact maxMse_le_pow_charRoot_of_five_term hu₀ hu hDefect hLipG (by linarith) hL2 hB
    (fun j hj ↦ maxMse_spararealSamplingIter_succ_le_of_rule24 hr hu₀ hu hDefect hLipG hDraws hB
      hj) k

/-- Repaired five-term slicewise mean-square error recurrence for sampling rules `1` and `3`:
for every sweep $k \ge 1$ and slice $n < N$, $e^{k + 1}_{n + 1} \le (A + \Lambda_3) e^k_n +
B e^{k + 1}_n + \Lambda_1 e^k_{n - 1} + \Lambda_2 e^{k - 1}_{n - 1}$. -/
theorem mse_spararealSamplingIter_succ_succ_le_of_rule13 (hr : rule = .rule1 ∨ rule = .rule3)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {L_F : ℝ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n < N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) (n + 1) ≤
      (spararealConstA C₁ ΔT p + sr13ConstLambda3 C₁ ΔT p) *
          mse P u (spararealSamplingIter rule G F u₀ raw) k n +
        spararealConstB L_G ΔT * mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) n +
        sr13ConstLambda1 rule d C₁ L_G ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) k (n - 1) +
        sr13ConstLambda2 rule d C₁ L_G L_F ΔT p *
          mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) (n - 1) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  cases n with
  | zero =>
    rw [mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw (by omega) (by omega)]
    have := spararealConstA_nonneg C₁ hΔT p; have := spararealConstB_nonneg L_G hΔT.le
    have := sr13ConstLambda1_nonneg rule d C₁ L_G hΔT p
    have := sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT p
    have := sr13ConstLambda3_nonneg C₁ hΔT p
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) k 0
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) (k + 1) 0
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) (k - 1) 0; positivity
  | succ m =>
    refine (mse_step_three_term_sampling_le u₀ hk (Nat.succ_pos m) (hu.succ hn) hDefect hLipG
      hDraws (integral_norm_sampledPerturbation_sq_le_of_rule13 hr u₀ hu hDefect hLipG hLipF hDraws
        k (Nat.succ_pos m) hn.le)).trans_eq ?_
    rw [sr13ConstLambda1_def, sr13ConstLambda2_def, sr13ConstLambda3_def]; ring

/-- Three-term maximal mean-square error recurrence for sampling rules `1` and `3` when $B < 1$:
for $k \ge 1$, $\hat{e}^{k + 1} \le \frac{A + \Lambda_1 + \Lambda_3}{1 - B} \hat{e}^k +
\frac{\Lambda_2}{1 - B} \hat{e}^{k - 1}$. -/
theorem maxMse_spararealSamplingIter_succ_le_of_rule13 (hr : rule = .rule1 ∨ rule = .rule3)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {L_F : ℝ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N (k + 1) ≤
      ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
            sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT)) *
          maxMse P u (spararealSamplingIter rule G F u₀ raw) N k +
        (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT)) *
          maxMse P u (spararealSamplingIter rule G F u₀ raw) N (k - 1) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hstep := maxMse_succ_le_of_five_term hu₀ hu
    (add_nonneg (spararealConstA_nonneg C₁ hΔT p) (sr13ConstLambda3_nonneg C₁ hΔT p))
    (spararealConstB_nonneg L_G hΔT.le) (sr13ConstLambda1_nonneg rule d C₁ L_G hΔT p)
    (sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT p) hB fun n hn ↦
      mse_spararealSamplingIter_succ_succ_le_of_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hk hn
  rwa [add_right_comm (spararealConstA C₁ ΔT p)] at hstep

/-- **Linear maximal mean-square error bound for state-dependent sampling rules `1` and `3`** in
arbitrary dimension $d \in \mathbb{N}$ when $B < 1$. -/
theorem linear_bound_rule13 (hr : rule = .rule1 ∨ rule = .rule3)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {L_F : ℝ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) (k : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N k ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 *
        ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
              sr13ConstLambda3 C₁ ΔT p +
            Real.sqrt ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
                sr13ConstLambda3 C₁ ΔT p) ^ 2 +
              4 * sr13ConstLambda2 rule d C₁ L_G L_F ΔT p * (1 - spararealConstB L_G ΔT))) /
          (2 * (1 - spararealConstB L_G ΔT))) ^ k := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hL1 := sr13ConstLambda1_nonneg rule d C₁ L_G hΔT p
  have hL2 := sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT p
  have hL3 := sr13ConstLambda3_nonneg C₁ hΔT p
  have hbound := maxMse_le_pow_charRoot_of_five_term
    (A_eff := spararealConstA C₁ ΔT p + sr13ConstLambda3 C₁ ΔT p)
    (Λ₁ := sr13ConstLambda1 rule d C₁ L_G ΔT p) (Λ₂ := sr13ConstLambda2 rule d C₁ L_G L_F ΔT p)
    hu₀ hu hDefect hLipG (by linarith) hL2 hB
    (fun j hj ↦ by
      rw [add_right_comm (spararealConstA C₁ ΔT p)]
      exact maxMse_spararealSamplingIter_succ_le_of_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hB
        hj) k
  rwa [add_right_comm (spararealConstA C₁ ΔT p)] at hbound
end StateDependentBounds

section StateDependentDimOne
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {u₀ : Fin 1 → ℝ} {N : ℕ}
  {u : ℕ → Fin 1 → ℝ} {raw : ℕ → ℕ → Ω → Fin 1 → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

/-- Scalar ($d = 1$) specialization of `Papers.arxiv_2211_05496.linear_bound_rule24` with
$\kappa_{\mathrm{rule}, 1} = 1$ simplified out of $\Lambda_1$ and $\Lambda_2$. -/
theorem linear_bound_rule24_dim_one (hr : rule = .rule2 ∨ rule = .rule4)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) (k : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N k ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 *
        ((spararealConstA C₁ ΔT p +
              (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) +
            Real.sqrt ((spararealConstA C₁ ΔT p +
                (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹))) ^ 2 +
              4 * ((2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT))) *
                (1 - spararealConstB L_G ΔT))) /
          (2 * (1 - spararealConstB L_G ΔT))) ^ k := by
  simpa only [sr24ConstLambda1_one, sr24ConstLambda2_one] using
    linear_bound_rule24 hr hu₀ hu hDefect hLipG hDraws hB k

/-- Scalar ($d = 1$) specialization of `Papers.arxiv_2211_05496.linear_bound_rule13` with
$\kappa_{\mathrm{rule}, 1} = 1$ simplified out of $\Lambda_1$ and $\Lambda_2$. -/
theorem linear_bound_rule13_dim_one (hr : rule = .rule1 ∨ rule = .rule3)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {L_F : ℝ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) (k : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N k ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 *
        ((spararealConstA C₁ ΔT p +
              (2 + ΔT⁻¹) * (2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) +
              sr13ConstLambda3 C₁ ΔT p +
            Real.sqrt ((spararealConstA C₁ ΔT p +
                (2 + ΔT⁻¹) * (2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) +
                sr13ConstLambda3 C₁ ΔT p) ^ 2 +
              4 * ((2 + ΔT⁻¹) *
                  (2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * (L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2))) *
                (1 - spararealConstB L_G ΔT))) /
          (2 * (1 - spararealConstB L_G ΔT))) ^ k := by
  simpa only [sr13ConstLambda1_one, sr13ConstLambda2_one] using
    linear_bound_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hB k
end StateDependentDimOne

section AffineDefectHelpers
private lemma norm_fin_one_sq (v : Fin 1 → ℝ) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  have hnorm : ‖v‖ = |v 0| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
    rw [Subsingleton.elim i 0, Real.norm_eq_abs])
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0)
  rw [hnorm, sq_abs]

private lemma spararealSamplingIter_congr_draws_local {d : ℕ} {Ω₁ Ω₂ : Type*}
    (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ)
    (raw₁ : ℕ → ℕ → Ω₁ → Fin d → ℝ) (raw₂ : ℕ → ℕ → Ω₂ → Fin d → ℝ) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    ∀ k n : ℕ, (∀ q ∈ Finset.range k ×ˢ Finset.range n, raw₁ q.1 q.2 ω₁ = raw₂ q.1 q.2 ω₂) →
      spararealSamplingIter rule G F u₀ raw₁ k n ω₁ =
        spararealSamplingIter rule G F u₀ raw₂ k n ω₂ := by
  intro k; induction k using Nat.twoStepInduction with
  | zero => intro _ _; simp
  | one => intro _ _; simp
  | more m ih0 ih1 =>
    intro n hf; induction n with
    | zero => simp
    | succ r ihr =>
      rw [spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw₁ (Nat.le_add_left 1 m) r ω₁,
        spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw₂ (Nat.le_add_left 1 m) r ω₂,
        Nat.add_sub_cancel]
      have sub_eq {j s : ℕ} (hj : j ≤ m + 2) (hs : s ≤ r + 1) :
          ∀ q ∈ Finset.range j ×ˢ Finset.range s, raw₁ q.1 q.2 ω₁ = raw₂ q.1 q.2 ω₂ :=
        fun q hq ↦ hf q (by
          simp only [Finset.mem_product, Finset.mem_range] at hq ⊢; exact ⟨by omega, by omega⟩)
      rw [ihr (sub_eq le_rfl (Nat.le_succ r)), ih1 r (sub_eq (Nat.le_succ _) (Nat.le_succ r)),
        ih0 (r - 1) (sub_eq (by omega) (by omega)), ih1 (r - 1) (sub_eq (by omega) (by omega))]
      split_ifs with hlt <;> [rw [hf (m + 1, r) (by simp)]; rfl]

private lemma measurable_spararealSamplingIter_of_raw {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (rule : SamplingRule) {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ)
    {raw₀ : ℕ → ℕ → Ω₀ → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hraw : ∀ j m, Measurable (raw₀ j m)) :
    ∀ k n : ℕ, Measurable (spararealSamplingIter rule G F u₀ raw₀ k n) := by
  have hG := (continuous_of_prop_lip hLipG).measurable
  have hF := (continuous_of_prop_lip (hDefect.hasPropagatorLipschitz_fine hLipG)).measurable
  have hconst_of {g : Ω₀ → Fin d → ℝ} (c : Fin d → ℝ) (hc : ∀ ω, g ω = c) : Measurable g := by
    rw [show g = fun _ ↦ c from funext hc]; exact measurable_const
  intro k; induction k using Nat.twoStepInduction with
  | zero => intro n; exact hconst_of _ (spararealSamplingIter_zero_iter rule G F u₀ raw₀ n)
  | one => intro n; exact hconst_of _ (spararealSamplingIter_one_iter rule G F u₀ raw₀ n)
  | more m ih0 ih1 =>
    intro n; induction n with
    | zero => exact hconst_of _ (spararealSamplingIter_zero_slice rule G F u₀ raw₀ (m + 2))
    | succ r ihr =>
      let U := spararealSamplingIter rule G F u₀ raw₀
      have hstep : U (m + 2) (r + 1) = fun ω ↦ G (U (m + 2) r ω) +
          (F (U (m + 1) r ω) - G (U (m + 1) r ω)) + if m + 1 < r then
            sampledPerturbation G F (U (m + 1) r ω) (sampledAlpha rule G F (U m (r - 1) ω)
              (U (m + 1) (r - 1) ω) (U (m + 1) r ω) (raw₀ (m + 1) r ω)) else 0 := by
        ext1 ω; simpa only [U, Nat.add_sub_cancel] using
          spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw₀ (Nat.le_add_left 1 m) r ω
      change Measurable (U (m + 2) (r + 1)); rw [hstep]
      refine ((hG.comp ihr).add ((hF.comp (ih1 r)).sub (hG.comp (ih1 r)))).add ?_
      by_cases hlt : m + 1 < r
      · simp only [hlt, ↓reduceIte]
        exact measurable_sampledPerturbation_comp rule hDefect hLipG
          (ih0 (r - 1)) (ih1 (r - 1)) (ih1 r) (hraw (m + 1) r)
      · simp only [hlt, ↓reduceIte]; exact measurable_const

private lemma indepFun_spararealSamplingIter_four_raw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ)
    {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    IndepFun (fun ω ↦ (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω,
      spararealSamplingIter rule G F u₀ raw k (n - 1) ω,
      spararealSamplingIter rule G F u₀ raw k n ω,
      spararealSamplingIter rule G F u₀ raw (k + 1) n ω)) (raw k n) P := by
  classical
  let S : Finset (ℕ × ℕ) := Finset.range (k + 1) ×ˢ Finset.range n
  let T : Finset (ℕ × ℕ) := {(k, n)}
  have hdisj : Disjoint S T := Finset.disjoint_singleton_right.mpr fun hmem ↦ by
    simp only [S, Finset.mem_product, Finset.mem_range] at hmem; exact Nat.lt_irrefl n hmem.2
  have hST := iIndepFun.indepFun_finset S T hdisj hDraws.iIndepFun hDraws.measurable_uncurry
  let rawS (j m : ℕ) (x : (q : S) → Fin d → ℝ) : Fin d → ℝ :=
    if hq : (j, m) ∈ S then x ⟨(j, m), hq⟩ else 0
  have hrawS_m (j m : ℕ) : Measurable (rawS j m) := by
    dsimp only [rawS]; by_cases hq : (j, m) ∈ S <;> simp only [hq, ↓reduceDIte]
    · exact measurable_pi_apply (⟨(j, m), hq⟩ : S)
    · exact measurable_const
  have hmS := measurable_spararealSamplingIter_of_raw rule u₀ hDefect hLipG hrawS_m
  let ψ (x : (q : S) → Fin d → ℝ) := (spararealSamplingIter rule G F u₀ rawS (k - 1) (n - 1) x,
    spararealSamplingIter rule G F u₀ rawS k (n - 1) x,
    spararealSamplingIter rule G F u₀ rawS k n x,
    spararealSamplingIter rule G F u₀ rawS (k + 1) n x)
  have hψ_m : Measurable ψ :=
    (hmS (k - 1) (n - 1)).prodMk ((hmS k (n - 1)).prodMk ((hmS k n).prodMk (hmS (k + 1) n)))
  have hcomp_left : ψ ∘ (fun ω (i : S) ↦ Function.uncurry raw i.1 ω) = fun ω ↦
      (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω,
        spararealSamplingIter rule G F u₀ raw k (n - 1) ω,
        spararealSamplingIter rule G F u₀ raw k n ω,
        spararealSamplingIter rule G F u₀ raw (k + 1) n ω) := by
    ext1 ω
    have hext {j m : ℕ} (hj : j ≤ k + 1) (hm : m ≤ n) :
        spararealSamplingIter rule G F u₀ rawS j m (fun i : S ↦ Function.uncurry raw i.1 ω) =
          spararealSamplingIter rule G F u₀ raw j m ω :=
      spararealSamplingIter_congr_draws_local rule G F u₀ rawS raw _ ω j m fun q hq ↦ by
        have hqS : q ∈ S := by
          simp only [S, Finset.mem_product, Finset.mem_range] at hq ⊢
          exact ⟨lt_of_lt_of_le hq.1 hj, lt_of_lt_of_le hq.2 hm⟩
        simp only [rawS, hqS, ↓reduceDIte, Function.uncurry_def]
    simp only [ψ, Function.comp_apply,
      hext ((Nat.sub_le k 1).trans (Nat.le_succ k)) (Nat.sub_le n 1),
      hext (Nat.le_succ k) (Nat.sub_le n 1), hext (Nat.le_succ k) le_rfl, hext le_rfl le_rfl]
  let ptT : T := ⟨(k, n), Finset.mem_singleton_self _⟩
  simpa only [hcomp_left, ptT, Function.comp_def, Function.uncurry_apply_pair] using
    hST.comp hψ_m (measurable_pi_apply ptT)
end AffineDefectHelpers

section AffineDefectDimOne
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {u₀ : Fin 1 → ℝ} {N : ℕ}
  {u : ℕ → Fin 1 → ℝ} {raw : ℕ → ℕ → Ω → Fin 1 → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

private lemma integral_samplingNoiseVec_zero_of_rule24_dim_one
    (hr : rule = .rule2 ∨ rule = .rule4) {Z : Ω → Fin 1 → ℝ} (hLaw : HasSamplingNoiseLaw P rule Z) :
    Integrable (fun ω ↦ samplingNoiseVec rule (Z ω) 0) P ∧
      ∫ ω, samplingNoiseVec rule (Z ω) 0 ∂P = 0 := by
  have hY_m : Measurable (fun ω ↦ samplingNoiseVec rule (Z ω) 0) :=
    (measurable_pi_apply 0).comp ((measurable_samplingNoiseVec rule).comp hLaw.measurable)
  have hY_int : Integrable (fun ω ↦ samplingNoiseVec rule (Z ω) 0) P := by
    refine Integrable.mono'
      ((integrable_const (1 : ℝ)).add hLaw.integrable_norm_samplingNoiseVec_sq)
      hY_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, norm_fin_one_sq]
    nlinarith [sq_nonneg (|samplingNoiseVec rule (Z ω) 0| - 1),
      sq_abs (samplingNoiseVec rule (Z ω) 0)]
  refine ⟨hY_int, ?_⟩; rcases hr with rfl | rfl
  · simp only [samplingNoiseVec_rule2]
    have hcoord := ((hasSamplingNoiseLaw_rule2 P Z).mp hLaw).hasLaw_coord 0
    have hm := integral_map (μ := P) (φ := fun ω ↦ Z ω 0) (f := fun x : ℝ ↦ x)
      hcoord.aemeasurable measurable_id.aestronglyMeasurable
    rw [← hm, hcoord.map_eq, integral_id_gaussianReal]
  · simp only [samplingNoiseVec_rule4, uniformRescale_apply]
    have hcoord := ((hasSamplingNoiseLaw_rule4 P Z).mp hLaw).hasLaw_coord 0
    let g : ℝ → ℝ := fun x ↦ Real.sqrt 3 * (2 * x - 1)
    change ∫ ω, g (Z ω 0) ∂P = 0
    rw [← integral_map hcoord.aemeasurable (by fun_prop : Continuous g).aestronglyMeasurable,
      hcoord.map_eq]
    have hid_int : Integrable (fun x : ℝ ↦ 2 * x) (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.integrable_uniformMeasure
        ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
    have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (zero_lt_one : (0 : ℝ) < 1)
    dsimp only [g]
    rw [integral_const_mul, integral_sub hid_int (integrable_const 1), integral_const_mul,
      TauCeti.Probability.integral_id_uniformMeasure zero_lt_one, integral_const, probReal_univ]
    norm_num

private lemma integrable_and_integral_cross_zero_dim_one (hr : rule = .rule2 ∨ rule = .rule4)
    (u₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (a : ℝ)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k r : ℕ) :
    let U := spararealSamplingIter rule G F u₀ raw
    let X (ω : Ω) := ((((F (u r) - G (u r)) - (F (U k r ω) - G (U k r ω))) +
      (G (u r) - G (U (k + 1) r ω))) 0) *
      (-a * samplingStd G (U k (r - 1) ω) (U (k - 1) (r - 1) ω) 0)
    let Y (ω : Ω) := samplingNoiseVec rule (raw k r ω) 0
    Integrable (fun ω ↦ X ω * Y ω) P ∧ ∫ ω, X ω * Y ω ∂P = 0 := by
  intro U X Y
  have hG_c := continuous_of_prop_lip hLipG
  have hF_c := continuous_of_prop_lip (hDefect.hasPropagatorLipschitz_fine hLipG)
  let φ (q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
    ((((F (u r) - G (u r)) - (F q.2.2.1 - G q.2.2.1)) + (G (u r) - G q.2.2.2)) 0) *
      (-a * |G q.2.1 0 - G q.1 0|)
  have hc0 : Continuous (fun v : Fin 1 → ℝ ↦ v 0) := continuous_apply 0
  have hφ_m : Measurable φ := ((hc0.comp ((continuous_const.sub ((hF_c.comp continuous_snd.snd.fst
    ).sub (hG_c.comp continuous_snd.snd.fst))).add (continuous_const.sub (hG_c.comp
    continuous_snd.snd.snd)))).mul (continuous_const.mul (((hc0.comp (hG_c.comp continuous_snd.fst
    )).sub (hc0.comp (hG_c.comp continuous_fst))).abs))).measurable
  have hind_XY : IndepFun X Y P := by
    simpa only [X, Y, φ, samplingStd_apply, Function.comp_def] using
      (indepFun_spararealSamplingIter_four_raw u₀ hDefect hLipG hDraws k r).comp hφ_m
        ((measurable_pi_apply 0).comp (measurable_samplingNoiseVec rule))
  have hX_m : Measurable X := hφ_m.comp ((measurable_spararealSamplingIter u₀ hDefect hLipG hDraws
    (k - 1) (r - 1)).prodMk ((measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k
    (r - 1)).prodMk ((measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k r).prodMk
    (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws (k + 1) r))))
  let c1 := C₁ ^ 2 * ΔT ^ (2 * p + 2); let c3 := (a * L_G) ^ 2
  have hdom : Integrable (fun ω ↦ c1 * ‖u r - U k r ω‖ ^ 2 +
      L_G ^ 2 * ‖u r - U (k + 1) r ω‖ ^ 2 + c3 * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖ ^ 2) P :=
    (((integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG hDraws k r
      ).const_mul c1).add ((integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u)
      hDefect hLipG hDraws (k + 1) r).const_mul (L_G ^ 2))).add
      ((integrable_norm_iter_sub_sq_spararealSamplingIter (u₀ := u₀) hDefect hLipG hDraws k (r - 1)
        (k - 1) (r - 1)).const_mul c3)
  have hX_int : Integrable X P := by
    refine Integrable.mono' hdom hX_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    let W₁ := (F (u r) - G (u r)) - (F (U k r ω) - G (U k r ω))
    let W₂ := G (u r) - G (U (k + 1) r ω)
    have hA_abs : |(W₁ + W₂) 0| ≤ ‖W₁ + W₂‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (W₁ + W₂) 0
    have hB_abs : |-a * samplingStd G (U k (r - 1) ω) (U (k - 1) (r - 1) ω) 0| ≤
        |a| * L_G * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖ := by
      rw [abs_mul, abs_neg, samplingStd_apply, abs_abs]
      have hle1 : |G (U k (r - 1) ω) 0 - G (U (k - 1) (r - 1) ω) 0| ≤
          ‖G (U k (r - 1) ω) - G (U (k - 1) (r - 1) ω)‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          norm_le_pi_norm (G (U k (r - 1) ω) - G (U (k - 1) (r - 1) ω)) 0
      exact (mul_le_mul_of_nonneg_left
        (hle1.trans (hLipG.norm_sub_le (U k (r - 1) ω) (U (k - 1) (r - 1) ω)))
        (abs_nonneg a)).trans_eq (by ring)
    have hprod : |X ω| ≤ ‖W₁ + W₂‖ * (|a| * L_G * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖) := by
      dsimp only [X]; rw [abs_mul]
      exact mul_le_mul hA_abs hB_abs (abs_nonneg _) (norm_nonneg _)
    have hsq2 : (|a| * L_G * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖) ^ 2 =
        c3 * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖ ^ 2 := by
      dsimp only [c3]; rw [mul_pow, mul_pow, sq_abs]; ring
    have hsq := sq_nonneg (‖W₁ + W₂‖ - |a| * L_G * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖)
    have hyoung : ‖W₁ + W₂‖ * (|a| * L_G * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖) ≤
        (1 / 2 : ℝ) * ‖W₁ + W₂‖ ^ 2 + c3 * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖ ^ 2 := by
      nlinarith [sq_nonneg (|a| * L_G * ‖U k (r - 1) ω - U (k - 1) (r - 1) ω‖)]
    linarith [norm_add_sq_le_two_mul W₁ W₂, norm_defect_sq_le hDefect (u r) (U k r ω),
      norm_lip_sq_le hLipG (u r) (U (k + 1) r ω)]
  obtain ⟨hY_int, hY_zero⟩ :=
    integral_samplingNoiseVec_zero_of_rule24_dim_one hr (hDraws.hasSamplingNoiseLaw k r)
  refine ⟨hind_XY.integrable_mul hX_int hY_int, ?_⟩
  change ∫ ω, (X * Y) ω ∂P = 0
  rw [hind_XY.integral_mul_eq_mul_integral hX_int.aestronglyMeasurable hY_int.aestronglyMeasurable,
    hY_zero, mul_zero]

/-- Unmodified published five-term slicewise recurrence for sampling rules `2` and `4` in scalar
dimension $d = 1$ when $F - G$ is affine, for every $k \ge 1$ and $n < N$. -/
theorem mse_spararealSamplingIter_succ_succ_paper_le_of_affine_defect_dim_one
    (hr : rule = .rule2 ∨ rule = .rule4) (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw)
    (hAffine : ∃ a b : ℝ, ∀ x : Fin 1 → ℝ, (F x - G x) 0 = a * x 0 + b)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n < N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) (n + 1) ≤
      spararealConstA C₁ ΔT p * mse P u (spararealSamplingIter rule G F u₀ raw) k n +
        spararealConstB L_G ΔT * mse P u (spararealSamplingIter rule G F u₀ raw) (k + 1) n +
        (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) *
          mse P u (spararealSamplingIter rule G F u₀ raw) k (n - 1) +
        (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT)) *
          mse P u (spararealSamplingIter rule G F u₀ raw) (k - 1) (n - 1) := by
  obtain ⟨a, b, hab⟩ := hAffine; have hΔT : 0 < ΔT := hDefect.step_pos
  cases n with
  | zero =>
    rw [mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw (by omega) (by omega)]
    have := spararealConstA_nonneg C₁ hΔT p; have := spararealConstB_nonneg L_G hΔT.le
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) k 0
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) (k + 1) 0
    have := mse_nonneg P u (spararealSamplingIter rule G F u₀ raw) (k - 1) 0; positivity
  | succ m =>
    let r := m + 1; have hr1 : 1 ≤ r := Nat.succ_pos m
    let U := spararealSamplingIter rule G F u₀ raw
    let α (ω : Ω) := sampledAlpha rule G F (U (k - 1) (r - 1) ω) (U k (r - 1) ω)
      (U k r ω) (raw k r ω)
    let W₁ (ω : Ω) := (F (u r) - G (u r)) - (F (U k r ω) - G (U k r ω))
    let W₂ (ω : Ω) := G (u r) - G (U (k + 1) r ω)
    let noise (ω : Ω) := sampledPerturbation G F (U k r ω) (α ω)
    let X (ω : Ω) :=
      ((W₁ ω + W₂ ω) 0) * (-a * samplingStd G (U k (r - 1) ω) (U (k - 1) (r - 1) ω) 0)
    let Y (ω : Ω) := samplingNoiseVec rule (raw k r ω) 0
    obtain ⟨hXY_int₀, hXY_zero₀⟩ :=
      integrable_and_integral_cross_zero_dim_one hr u₀ u a hDefect hLipG hDraws k r
    have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := hXY_int₀
    have hXY_zero : ∫ ω, X ω * Y ω ∂P = 0 := hXY_zero₀
    have ht1 := (integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG
      hDraws k r).const_mul (spararealConstA C₁ ΔT p)
    have ht2 := (integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u) hDefect hLipG
      hDraws (k + 1) r).const_mul (spararealConstB L_G ΔT)
    have ht3 : Integrable (fun ω ↦ 2 * (X ω * Y ω)) P := hXY_int.const_mul 2
    have ht4 := integrable_norm_sampledPerturbation_sq u₀ hDefect hLipG hDraws k r
    have hpw : ∀ ω, ‖u (r + 1) - U (k + 1) (r + 1) ω‖ ^ 2 ≤
        spararealConstA C₁ ΔT p * ‖u r - U k r ω‖ ^ 2 +
          spararealConstB L_G ΔT * ‖u r - U (k + 1) r ω‖ ^ 2 +
          2 * (X ω * Y ω) + ‖noise ω‖ ^ 2 := fun ω ↦ by
      have hid : u (r + 1) - U (k + 1) (r + 1) ω = (W₁ ω + W₂ ω) + -noise ω := by
        dsimp only [U, W₁, W₂, noise, α]
        rw [hu.succ hn,
          spararealSamplingIter_succ_iter_succ_slice_of_one_le rule G F u₀ raw hk hr1 ω]; abel
      have hW3_eq : (-noise ω) 0 =
          (-a * samplingStd G (U k (r - 1) ω) (U (k - 1) (r - 1) ω) 0) * Y ω := by
        dsimp only [noise, Y]
        rw [Pi.neg_apply, sampledPerturbation_def, Pi.sub_apply, hab (α ω), hab (U k r ω)]
        have hsub := congr_fun (sampledAlpha_sub_of_rule24 hr G F (U (k - 1) (r - 1) ω)
          (U k (r - 1) ω) (U k r ω) (raw k r ω)) 0
        simp only [Pi.sub_apply, Pi.mul_apply] at hsub
        have hlin : -(a * α ω 0 + b - (a * U k r ω 0 + b)) = -a * (α ω 0 - U k r ω 0) := by ring
        rw [hlin, hsub]; ring
      have hnoise_sq : ‖noise ω‖ ^ 2 = ((-noise ω) 0) ^ 2 := by
        rw [norm_fin_one_sq, Pi.neg_apply, neg_sq]
      have hexp : ‖(W₁ ω + W₂ ω) + -noise ω‖ ^ 2 =
          ‖W₁ ω + W₂ ω‖ ^ 2 + 2 * (X ω * Y ω) + ‖noise ω‖ ^ 2 := by
        rw [norm_fin_one_sq, norm_fin_one_sq, hnoise_sq, Pi.add_apply, hW3_eq]; dsimp only [X]; ring
      have hc1 : 1 + ΔT⁻¹ ≤ 2 + ΔT⁻¹ := by linarith
      have hc2 : 1 + ΔT ≤ 1 + 2 * ΔT := by linarith
      have hW12_le : ‖W₁ ω + W₂ ω‖ ^ 2 ≤ spararealConstA C₁ ΔT p * ‖u r - U k r ω‖ ^ 2 +
          spararealConstB L_G ΔT * ‖u r - U (k + 1) r ω‖ ^ 2 := by
        rw [spararealConstA_def, spararealConstB_def]
        refine (norm_add_sq_le (W₁ ω) (W₂ ω) hΔT).trans ((add_le_add
          (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))).trans ?_)
        exact (add_le_add
          (mul_le_mul_of_nonneg_left (norm_defect_sq_le hDefect (u r) (U k r ω)) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_lip_sq_le hLipG (u r) (U (k + 1) r ω))
            (by positivity))).trans_eq (by ring)
      rw [hid, hexp]; linarith
    have hmono := integral_mono (integrable_norm_sub_sq_spararealSamplingIter (u₀ := u₀) (u := u)
      hDefect hLipG hDraws (k + 1) (r + 1)) (((ht1.add ht2).add ht3).add ht4) hpw
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add₄ ht1 ht2 ht3 ht4, integral_const_mul, integral_const_mul,
      integral_const_mul, hXY_zero, mul_zero, add_zero, ← mse_def, ← mse_def, ← mse_def] at hmono
    have hnoise_le :=
      integral_norm_sampledPerturbation_sq_le_of_rule24 hr u₀ u hDefect hLipG hDraws k r
    rw [sr24RawLambda1_one, sr24RawLambda2_one] at hnoise_le
    dsimp only [U, noise, α, r] at hmono hnoise_le ⊢; linarith

/-- **Exact unmodified published linear error bound** for sampling rules `2` and `4` in scalar
dimension $d = 1$ when $F - G$ is affine: whenever $B < 1$, for every sweep $k \in \mathbb{N}$,
$\hat{e}^k \le \hat{e}^0 \left[\frac{A + \Lambda_1 + \sqrt{(A + \Lambda_1)^2 +
4 \Lambda_2 (1 - B)}}{2 (1 - B)}\right]^k$ with $\Lambda_1 = C_1^2 \Delta T^{2p + 2} L_G^2
(1 + \Delta T^{-1})$ and $\Lambda_2 = C_1^2 \Delta T^{2p + 2} L_G^2 (1 + \Delta T)$. -/
theorem linear_bound_rule24_paper_of_affine_defect_dim_one
    (hr : rule = .rule2 ∨ rule = .rule4) (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw)
    (hAffine : ∃ a b : ℝ, ∀ x : Fin 1 → ℝ, (F x - G x) 0 = a * x 0 + b)
    (hB : spararealConstB L_G ΔT < 1) (k : ℕ) :
    maxMse P u (spararealSamplingIter rule G F u₀ raw) N k ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0 *
        ((spararealConstA C₁ ΔT p + C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹) +
            Real.sqrt ((spararealConstA C₁ ΔT p +
                C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)) ^ 2 +
              4 * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT)) *
                (1 - spararealConstB L_G ΔT))) /
          (2 * (1 - spararealConstB L_G ΔT))) ^ k := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hL1 : 0 ≤ C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹) := by positivity
  have hL2 : 0 ≤ C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT) := by positivity
  exact maxMse_le_pow_charRoot_of_five_term hu₀ hu hDefect hLipG (by linarith) hL2 hB
    (fun j hj ↦ maxMse_succ_le_of_five_term hu₀ hu
      (spararealConstA_nonneg C₁ hΔT p) (spararealConstB_nonneg L_G hΔT.le) hL1 hL2 hB
      fun n hn ↦ mse_spararealSamplingIter_succ_succ_paper_le_of_affine_defect_dim_one hr hu₀ hu
        hDefect hLipG hDraws hAffine hj hn) k
end AffineDefectDimOne
end Papers.arxiv_2211_05496
end
end

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2211_05496

/-! ### 4. Numerical Five-Term Recurrence Majorants -/

section NumericalFiveTermBound

private def fiveTermNumStep (A_eff B Λ₁ Λ₂ : ℝ) (k : ℕ) (Eprev2 Eprev1 : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n + 1 ≤ k + 2 then 0
      else A_eff * Eprev1 n + B * fiveTermNumStep A_eff B Λ₁ Λ₂ k Eprev2 Eprev1 n +
        Λ₁ * Eprev1 (n - 1) + Λ₂ * Eprev2 (n - 1)

private def fiveTermNumPair (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (e₀, e₁)
  | k + 1 => let prev := fiveTermNumPair e₀ e₁ A_eff B Λ₁ Λ₂ k
      (prev.2, fiveTermNumStep A_eff B Λ₁ Λ₂ k prev.1 prev.2)

/-- Numerical five-term recurrence majorant $E^k_n$ associated with initial slice-error profiles
$e_0, e_1 : \mathbb{N} \to \mathbb{R}$ and constants $A_{\mathrm{eff}}, B, \Lambda_1, \Lambda_2$:
equals $e_0(n)$ at $k = 0$, $e_1(n)$ at $k = 1$, $0$ on $n \le k$ for $k \ge 2$, and propagates
$A_{\mathrm{eff}} E^{k - 1}_n + B E^k_n + \Lambda_1 E^{k - 1}_{n - 1} + \Lambda_2 E^{k - 2}_{n - 1}$
at $(k, n + 1)$ for $k \ge 2$ and $n + 1 > k$. -/
def fiveTermNumBound (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) (k n : ℕ) : ℝ :=
  (fiveTermNumPair e₀ e₁ A_eff B Λ₁ Λ₂ k).1 n

private lemma fiveTermNumPair_snd_eq (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) (k : ℕ) :
    (fiveTermNumPair e₀ e₁ A_eff B Λ₁ Λ₂ k).2 =
      fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 1) := by cases k <;> rfl

lemma fiveTermNumBound_def (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) (k n : ℕ) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k n =
      match k, n with
      | 0, m => e₀ m | 1, m => e₁ m | _ + 2, 0 => 0
      | j + 2, m + 1 => if m + 1 ≤ j + 2 then 0
          else A_eff * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (j + 1) m +
            B * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (j + 2) m +
            Λ₁ * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (j + 1) (m - 1) +
            Λ₂ * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ j (m - 1) := by
  rcases k with _ | _ | j <;> [rfl; rfl; skip]
  cases n with
  | zero => rfl
  | succ m =>
    change fiveTermNumStep A_eff B Λ₁ Λ₂ j (fiveTermNumPair e₀ e₁ A_eff B Λ₁ Λ₂ j).1
      (fiveTermNumPair e₀ e₁ A_eff B Λ₁ Λ₂ j).2 (m + 1) = _
    rw [fiveTermNumStep, fiveTermNumPair_snd_eq]; rfl

@[simp, grind =] lemma fiveTermNumBound_zero_iter (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) (n : ℕ) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ 0 n = e₀ n := by rw [fiveTermNumBound_def]
@[simp, grind =] lemma fiveTermNumBound_one_iter (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) (n : ℕ) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ 1 n = e₁ n := by rw [fiveTermNumBound_def]
@[simp, grind =] lemma fiveTermNumBound_zero_slice (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ) (k : ℕ) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 2) 0 = 0 := by rw [fiveTermNumBound_def]
@[simp, grind =] lemma fiveTermNumBound_succ_succ_of_le (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ)
    {k n : ℕ} (hn : n + 1 ≤ k + 2) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 2) (n + 1) = 0 := by
  rw [fiveTermNumBound_def]; simp [hn]
@[simp, grind =] lemma fiveTermNumBound_succ_succ_of_lt (e₀ e₁ : ℕ → ℝ) (A_eff B Λ₁ Λ₂ : ℝ)
    {k n : ℕ} (hn : k + 2 < n + 1) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 2) (n + 1) =
      A_eff * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 1) n +
        B * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 2) n +
        Λ₁ * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 1) (n - 1) +
        Λ₂ * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k (n - 1) := by
  rw [fiveTermNumBound_def]; simp [not_le.mpr hn]

lemma fiveTermNumBound_nonneg {e₀ e₁ : ℕ → ℝ} {A_eff B Λ₁ Λ₂ : ℝ}
    (he₀ : ∀ n, 0 ≤ e₀ n) (he₁ : ∀ n, 0 ≤ e₁ n)
    (hA : 0 ≤ A_eff) (hB : 0 ≤ B) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (k n : ℕ) :
    0 ≤ fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact he₀ n
  | one => exact he₁ n
  | more k ih0 ih1 =>
    induction n with
    | zero => simp
    | succ m ihm =>
      by_cases hle : m + 1 ≤ k + 2
      · simp [hle]
      · rw [fiveTermNumBound_succ_succ_of_lt e₀ e₁ A_eff B Λ₁ Λ₂ (not_le.mp hle)]
        have := ih1 m; have := ih1 (m - 1); have := ih0 (m - 1); positivity

/-- Finite-horizon comparison theorem for `fiveTermNumBound`, valid without any restriction on
$B$. -/
theorem five_term_rec_le_fiveTermNumBound {e : ℕ → ℕ → ℝ} {e₀ e₁ : ℕ → ℝ}
    {A_eff B Λ₁ Λ₂ : ℝ} {N : ℕ} (hA : 0 ≤ A_eff) (hB : 0 ≤ B) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (he₀ : ∀ m ≤ N, e 0 m ≤ e₀ m) (he₁ : ∀ m ≤ N, e 1 m ≤ e₁ m)
    (hprefix : ∀ k, 2 ≤ k → ∀ m ≤ N, m ≤ k → e k m ≤ 0)
    (hrec : ∀ k, 1 ≤ k → ∀ m < N, e (k + 1) (m + 1) ≤
      A_eff * e k m + B * e (k + 1) m + Λ₁ * e k (m - 1) + Λ₂ * e (k - 1) (m - 1))
    (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    e k n ≤ fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact he₀ n hn
  | one => exact he₁ n hn
  | more k ih0 ih1 =>
    induction n with
    | zero =>
      rw [fiveTermNumBound_zero_slice]; exact hprefix (k + 2) (by omega) 0 hn (Nat.zero_le _)
    | succ m ihm =>
      by_cases hle : m + 1 ≤ k + 2
      · rw [fiveTermNumBound_succ_succ_of_le e₀ e₁ A_eff B Λ₁ Λ₂ hle]
        exact hprefix (k + 2) (by omega) (m + 1) hn hle
      · rw [fiveTermNumBound_succ_succ_of_lt e₀ e₁ A_eff B Λ₁ Λ₂ (not_le.mp hle)]
        have hm_lt : m < N := Nat.lt_of_succ_le hn
        have hstep := hrec (k + 1) (by omega) m hm_lt
        simp only [Nat.add_sub_cancel] at hstep
        have b1 := ih1 hm_lt.le; have b2 := ihm hm_lt.le
        have b3 := ih1 (n := m - 1) (by omega); have b4 := ih0 (n := m - 1) (by omega)
        exact hstep.trans (by gcongr)

/-- Closed-form characteristic-root upper bound on `Papers.arxiv_2211_05496.fiveTermNumBound`
when $B < 1$, $A_{\mathrm{eff}}, B, \Lambda_1, \Lambda_2, M_0 \ge 0$, $e_0(n) \le M_0$, and
$e_1(n) \le (A_{\mathrm{eff}} / (1 - B)) M_0$ for all $1 \le n \le N$. -/
theorem fiveTermNumBound_le_pow_charRoot {e₀ e₁ : ℕ → ℝ} {A_eff B Λ₁ Λ₂ M₀ : ℝ} {N : ℕ}
    (hB1 : B < 1) (hA : 0 ≤ A_eff) (hB : 0 ≤ B) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hM₀ : 0 ≤ M₀)
    (he₀ : ∀ n, 1 ≤ n → n ≤ N → e₀ n ≤ M₀)
    (he₁ : ∀ n, 1 ≤ n → n ≤ N → e₁ n ≤ (A_eff / (1 - B)) * M₀)
    (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k n ≤
      M₀ * charRoot ((A_eff + Λ₁) / (1 - B)) (Λ₂ / (1 - B)) ^ k := by
  let a := (A_eff + Λ₁) / (1 - B); let b := Λ₂ / (1 - B); let r := charRoot a b
  have hB_pos : 0 < 1 - B := sub_pos.mpr hB1; have hB_ne : 1 - B ≠ 0 := hB_pos.ne'
  have ha : 0 ≤ a := div_nonneg (add_nonneg hA hΛ₁) hB_pos.le
  have hb : 0 ≤ b := div_nonneg hΛ₂ hB_pos.le
  have hr_nn : 0 ≤ r := charRoot_nonneg ha hb
  have hr_sq : (1 - B) * r ^ 2 = (A_eff + Λ₁) * r + Λ₂ := by
    have hsq : r ^ 2 = a * r + b := charRoot_sq hb; rw [hsq]; dsimp only [a, b]; field_simp
  change fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k n ≤ M₀ * r ^ k
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simpa only [fiveTermNumBound_zero_iter, pow_zero, mul_one] using he₀ n hn1 hnN
  | one =>
    rw [fiveTermNumBound_one_iter, pow_one]
    have hroot : A_eff / (1 - B) ≤ r :=
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hΛ₁) hB_pos.le).trans (le_charRoot hb)
    exact ((he₁ n hn1 hnN).trans (mul_le_mul_of_nonneg_right hroot hM₀)).trans_eq (mul_comm _ _)
  | more k ih0 ih1 =>
    induction n with
    | zero => omega
    | succ s ihs =>
      by_cases hle : s + 1 ≤ k + 2
      · rw [fiveTermNumBound_succ_succ_of_le e₀ e₁ A_eff B Λ₁ Λ₂ hle]
        exact mul_nonneg hM₀ (pow_nonneg hr_nn _)
      · rw [fiveTermNumBound_succ_succ_of_lt e₀ e₁ A_eff B Λ₁ Λ₂ (not_le.mp hle)]
        have b1 := ih1 (n := s) (by omega) (by omega); have b2 := ihs (by omega) (by omega)
        have b3 := ih1 (n := s - 1) (by omega) (by omega)
        have b4 := ih0 (n := s - 1) (by omega) (by omega)
        calc
          A_eff * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 1) s +
              B * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 2) s +
              Λ₁ * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ (k + 1) (s - 1) +
              Λ₂ * fiveTermNumBound e₀ e₁ A_eff B Λ₁ Λ₂ k (s - 1) ≤
              A_eff * (M₀ * r ^ (k + 1)) + B * (M₀ * r ^ (k + 2)) +
                Λ₁ * (M₀ * r ^ (k + 1)) + Λ₂ * (M₀ * r ^ k) := by gcongr
          _ = B * (M₀ * r ^ (k + 2)) + M₀ * r ^ k * ((A_eff + Λ₁) * r + Λ₂) := by
              rw [pow_succ r k]; ring
          _ = B * (M₀ * r ^ (k + 2)) + M₀ * r ^ k * ((1 - B) * r ^ 2) := by rw [← hr_sq]
          _ = M₀ * r ^ (k + 2) := by rw [pow_add r k 2]; ring
end NumericalFiveTermBound

section NumericalFiveTermSParareal
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ}
  {u : ℕ → Fin d → ℝ} {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

/-- Unconditional slicewise majorization of `spararealSamplingIter` by `fiveTermNumBound` for
sampling rules `2` and `4` across all sweeps $k \in \mathbb{N}$ and slices $n \le N$. -/
theorem mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24 (hr : rule = .rule2 ∨ rule = .rule4)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) k n ≤
      fiveTermNumBound (mse P u (spararealSamplingIter rule G F u₀ raw) 0)
        (mse P u (spararealSamplingIter rule G F u₀ raw) 1) (spararealConstA C₁ ΔT p)
        (spararealConstB L_G ΔT) (sr24ConstLambda1 rule d C₁ L_G ΔT p)
        (sr24ConstLambda2 rule d C₁ L_G ΔT p) k n := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  exact five_term_rec_le_fiveTermNumBound (spararealConstA_nonneg C₁ hΔT p)
    (spararealConstB_nonneg L_G hΔT.le) (sr24ConstLambda1_nonneg rule d C₁ L_G hΔT p)
    (sr24ConstLambda2_nonneg rule d C₁ L_G hΔT p) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun j _ m hmN hmj ↦ (mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw hmj hmN).le)
    (fun j hj m hm ↦
      mse_spararealSamplingIter_succ_succ_le_of_rule24 hr hu₀ hu hDefect hLipG hDraws hj hm) k hn

/-- Unconditional slicewise majorization of `spararealSamplingIter` by `fiveTermNumBound` for
sampling rules `1` and `3` across all sweeps $k \in \mathbb{N}$ and slices $n \le N$. -/
theorem mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13 (hr : rule = .rule1 ∨ rule = .rule3)
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {L_F : ℝ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) k n ≤
      fiveTermNumBound (mse P u (spararealSamplingIter rule G F u₀ raw) 0)
        (mse P u (spararealSamplingIter rule G F u₀ raw) 1)
        (spararealConstA C₁ ΔT p + sr13ConstLambda3 C₁ ΔT p) (spararealConstB L_G ΔT)
        (sr13ConstLambda1 rule d C₁ L_G ΔT p) (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p) k n := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  exact five_term_rec_le_fiveTermNumBound
    (add_nonneg (spararealConstA_nonneg C₁ hΔT p) (sr13ConstLambda3_nonneg C₁ hΔT p))
    (spararealConstB_nonneg L_G hΔT.le) (sr13ConstLambda1_nonneg rule d C₁ L_G hΔT p)
    (sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT p) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun j _ m hmN hmj ↦ (mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw hmj hmN).le)
    (fun j hj m hm ↦
      mse_spararealSamplingIter_succ_succ_le_of_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hj hm)
    k hn
end NumericalFiveTermSParareal
end Papers.arxiv_2211_05496
end
end
