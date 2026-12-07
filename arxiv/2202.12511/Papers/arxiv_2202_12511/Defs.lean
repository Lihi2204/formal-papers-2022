module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v2),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.HypothesisTesting.GeneralizedNeymanPearson
public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Quantile

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tie-Breaker Design Definitions, Information Matrices, and Fixed-`x` Reduction

Foundational definitions, design classes, conditional moment transformations, expected information
matrices, Schur complements, finite-dimensional fixed-`x` regression problem, and generalized RDD
boundary designs for optimal tie-breaker designs under standard Lean axioms.

## Source correspondence

From `rev2.tex`:

- `\label{eq:two_line_model}`, `\label{eq:short_term_gain}`, `\label{eq:p_opt_problem_fd}`
  (`rev2.tex:244-337`): `finiteTwoLineExpectedY`, `finiteTwoLineExpectedY_eq_short_term_gain`,
  `finiteTwoLineExpectedY_eq_short_term_gain_counterexample`, `finiteInfoMatrix`,
  `IsFiniteFeasibleFor`, `IsFiniteOptimalDesign`.
- `\label{ass:F}`, `\label{eq:p_opt_problem}`, `\label{eq:tower}` (`rev2.tex:586-645`):
  `IsCenteredFiniteVar`, `IsOptimalDesign`, `ez`, `exz`, `ex2z`, `exPowZ`, `phi1Homeo`,
  `phi2Homeo`.
- `\label{eq:p_A}`, `\label{eq:twolevel}`, `\label{eq:3_level_tie-breaker}`,
  `\label{eq:3_level_quantile_tie-breaker}` (`rev2.tex:651-689`): `setDesign`, `twoLevelDesign`,
  `IsSymmetricDesign`, `threeLevelTieBreaker`, `threeLevelQuantileTieBreaker`.
- `\label{eq:generalized_rdd}`, `\label{eq:defj}` (`rev2.tex:702-795`): `genRddThreshold`,
  `genRdd`, `exzMax`, `feasibleInputSpace`.
- `\label{eq:I}`, `\label{eq:var_beta_3}`, `\label{eq:M}` (`rev2.tex:812-895`): `infoMatrix`,
  `infoMatrixScaled`, `blockD`, `blockC`, `schurM`, `eff`, `psiD`.
-/

public section

namespace Papers.arxiv_2202_12511

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

/-! ### 1. Centered Running Variable with Positive Finite Variance -/

section RunningVariableAssumption

/-- Probability measure on `ℝ` whose running variable is in `L²`, has mean `0`, and has strictly
positive variance. -/
def IsCenteredFiniteVar (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∫ x, x ∂μ = 0) ∧ 0 < variance id μ

theorem isCenteredFiniteVar_def (μ : Measure ℝ) :
    IsCenteredFiniteVar μ =
      (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∫ x, x ∂μ = 0) ∧ 0 < variance id μ) := by
  rfl

@[simp, grind =]
theorem isCenteredFiniteVar_iff {μ : Measure ℝ} :
    IsCenteredFiniteVar μ ↔
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∫ x, x ∂μ = 0) ∧ 0 < variance id μ := by rfl

theorem IsCenteredFiniteVar.isProbabilityMeasure {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    IsProbabilityMeasure μ := hμ.1

theorem IsCenteredFiniteVar.memLp_two {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    MemLp id 2 μ := hμ.2.1

theorem IsCenteredFiniteVar.integral_id_eq_zero {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    ∫ x, x ∂μ = 0 := hμ.2.2.1

theorem IsCenteredFiniteVar.variance_pos {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    0 < variance id μ := hμ.2.2.2

theorem IsCenteredFiniteVar.integrable_id {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    Integrable id μ := by
  have _ := hμ.isProbabilityMeasure
  exact hμ.memLp_two.integrable one_le_two

theorem IsCenteredFiniteVar.integrable_sq {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa using hμ.memLp_two.integrable_sq

theorem IsCenteredFiniteVar.integral_sq_eq_variance {μ : Measure ℝ}
    (hμ : IsCenteredFiniteVar μ) : ∫ x : ℝ, x ^ 2 ∂μ = variance id μ :=
  (variance_of_integral_eq_zero measurable_id.aemeasurable hμ.integral_id_eq_zero).symm

theorem IsCenteredFiniteVar.integral_sq_pos {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    0 < ∫ x : ℝ, x ^ 2 ∂μ := by rw [hμ.integral_sq_eq_variance]; exact hμ.variance_pos

theorem integrable_pow_of_integrable_abs_pow {μ : Measure ℝ} {k : ℕ}
    (hk : Integrable (fun x : ℝ ↦ |x| ^ k) μ) : Integrable (fun x : ℝ ↦ x ^ k) μ := by
  refine hk.mono' (measurable_id.pow_const k).aestronglyMeasurable ?_
  filter_upwards with x; simp [Real.norm_eq_abs]

theorem ez_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) : Integrable p μ := hp.integrable μ

theorem exPowZ_integrable {μ : Measure ℝ} {k : ℕ}
    (hk : Integrable (fun x : ℝ ↦ |x| ^ k) μ) {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    Integrable (fun x : ℝ ↦ x ^ k * p x) μ := by
  refine hk.mono' ((measurable_id.pow_const k).mul hp.measurable).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) k)
    (abs_le.mpr ⟨by linarith [hp.nonneg x], hp.le_one x⟩)

theorem exPowZ_integrable_of_memLp {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ}
    (hk : MemLp id k μ) {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    Integrable (fun x : ℝ ↦ x ^ k * p x) μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using ez_integrable hp
  · have hkabs : Integrable (fun x : ℝ ↦ |x| ^ k) μ := by
      simpa [Real.norm_eq_abs] using hk.integrable_norm_pow hkpos.ne'
    exact exPowZ_integrable hkabs hp

theorem exz_integrable {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) : Integrable (fun x : ℝ ↦ x * p x) μ := by
  have hk : Integrable (fun x : ℝ ↦ |x| ^ 1) μ := by simpa using hμ.integrable_id.abs
  simpa using exPowZ_integrable (k := 1) hk hp

theorem ex2z_integrable {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) : Integrable (fun x : ℝ ↦ x ^ 2 * p x) μ := by
  have hsq : Integrable (fun x : ℝ ↦ |x| ^ 2) μ := by simpa [sq_abs] using hμ.integrable_sq
  exact exPowZ_integrable (k := 2) hsq hp

theorem IsCenteredFiniteVar.abs_mul_integrable {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : IsRandomizedTest p) : Integrable (fun x : ℝ ↦ |x * p x|) μ :=
  (exz_integrable hμ hp).abs

end RunningVariableAssumption

/-! ### 2. Moment Identities and Affine/Homeomorphic Equivalences -/

section Moments

/-- Expected treatment indicator `E_p(z) = 2 E(p(x)) - 1` for `z ∈ {-1, 1}`. -/
noncomputable def ez (μ : Measure ℝ) (p : ℝ → ℝ) : ℝ := 2 * (∫ x, p x ∂μ) - 1

/-- Expected cross-moment `E_p(xz) = 2 E(x p(x)) - E(x)`. -/
noncomputable def exz (μ : Measure ℝ) (p : ℝ → ℝ) : ℝ := 2 * (∫ x, x * p x ∂μ) - ∫ x, x ∂μ

/-- Expected quadratic moment `E_p(x^2 z) = 2 E(x^2 p(x)) - E(x^2)`. -/
noncomputable def ex2z (μ : Measure ℝ) (p : ℝ → ℝ) : ℝ :=
  2 * (∫ x, x ^ 2 * p x ∂μ) - ∫ x, x ^ 2 ∂μ

/-- General power moment `E_p(x^k z) = 2 E(x^k p(x)) - E(x^k)`. -/
noncomputable def exPowZ (μ : Measure ℝ) (k : ℕ) (p : ℝ → ℝ) : ℝ :=
  2 * (∫ x, x ^ k * p x ∂μ) - ∫ x, x ^ k ∂μ

theorem ez_def (μ : Measure ℝ) (p : ℝ → ℝ) : ez μ p = 2 * (∫ x, p x ∂μ) - 1 := by rfl

theorem exz_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    exz μ p = 2 * (∫ x, x * p x ∂μ) - ∫ x, x ∂μ := by rfl

theorem ex2z_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    ex2z μ p = 2 * (∫ x, x ^ 2 * p x ∂μ) - ∫ x, x ^ 2 ∂μ := by rfl

theorem exPowZ_def (μ : Measure ℝ) (k : ℕ) (p : ℝ → ℝ) :
    exPowZ μ k p = 2 * (∫ x, x ^ k * p x ∂μ) - ∫ x, x ^ k ∂μ := by rfl

@[simp] theorem ez_zero (μ : Measure ℝ) : ez μ 0 = -1 := by simp [ez_def]

@[simp] theorem ez_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : ez μ 1 = 1 := by
  simp [ez_def]; norm_num

theorem ez_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    ez μ (fun _ ↦ c) = 2 * c - 1 := by simp [ez_def]

@[simp] theorem exz_zero (μ : Measure ℝ) : exz μ 0 = -∫ x, x ∂μ := by simp [exz_def]

@[simp] theorem exz_one (μ : Measure ℝ) : exz μ 1 = ∫ x, x ∂μ := by simp [exz_def]; ring

@[simp] theorem ex2z_zero (μ : Measure ℝ) : ex2z μ 0 = -∫ x, x ^ 2 ∂μ := by simp [ex2z_def]

@[simp] theorem ex2z_one (μ : Measure ℝ) : ex2z μ 1 = ∫ x, x ^ 2 ∂μ := by simp [ex2z_def]; ring

@[simp] theorem exPowZ_zero_right (μ : Measure ℝ) (k : ℕ) :
    exPowZ μ k 0 = -∫ x, x ^ k ∂μ := by simp [exPowZ_def]

@[simp] theorem exPowZ_one_right (μ : Measure ℝ) (k : ℕ) :
    exPowZ μ k 1 = ∫ x, x ^ k ∂μ := by simp [exPowZ_def]; ring

theorem exPowZ_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ → ℝ) :
    exPowZ μ 0 p = ez μ p := by simp [exPowZ_def, ez_def]

theorem exPowZ_one (μ : Measure ℝ) (p : ℝ → ℝ) : exPowZ μ 1 p = exz μ p := by
  simp [exPowZ_def, exz_def]

theorem exPowZ_two (μ : Measure ℝ) (p : ℝ → ℝ) : exPowZ μ 2 p = ex2z μ p := by rfl

theorem ez_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (h : p =ᵐ[μ] q) : ez μ p = ez μ q := by
  rw [ez_def, ez_def, integral_congr_ae h]

theorem exz_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (h : p =ᵐ[μ] q) : exz μ p = exz μ q := by
  rw [exz_def, exz_def, integral_congr_ae (h.mono fun x hx ↦ congrArg (x * ·) hx)]

theorem ex2z_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (h : p =ᵐ[μ] q) : ex2z μ p = ex2z μ q := by
  rw [ex2z_def, ex2z_def, integral_congr_ae (h.mono fun x hx ↦ congrArg (x ^ 2 * ·) hx)]

theorem exPowZ_ae_eq {μ : Measure ℝ} {k : ℕ} {p q : ℝ → ℝ} (h : p =ᵐ[μ] q) :
    exPowZ μ k p = exPowZ μ k q := by
  rw [exPowZ_def, exPowZ_def, integral_congr_ae (h.mono fun x hx ↦ congrArg (x ^ k * ·) hx)]

theorem ez_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → ℝ}
    (hp : Integrable p μ) : ez μ p = ∫ x, (2 * p x - 1) ∂μ := by
  rw [ez_def, integral_sub (hp.const_mul 2) (integrable_const 1), integral_const_mul]; simp

theorem exz_eq_two_mul_integral {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (p : ℝ → ℝ) :
    exz μ p = 2 * ∫ x, x * p x ∂μ := by rw [exz_def, hμ.integral_id_eq_zero, sub_zero]

theorem exPowZ_eq_integral {μ : Measure ℝ} {k : ℕ}
    (hk : Integrable (fun x : ℝ ↦ x ^ k) μ) {p : ℝ → ℝ}
    (hkp : Integrable (fun x : ℝ ↦ x ^ k * p x) μ) :
    exPowZ μ k p = ∫ x, x ^ k * (2 * p x - 1) ∂μ := by
  have hrew : (fun x : ℝ ↦ x ^ k * (2 * p x - 1)) = (fun x ↦ 2 * (x ^ k * p x) - x ^ k) := by
    ext x; ring
  rw [exPowZ_def, hrew, integral_sub (hkp.const_mul 2) hk, integral_const_mul]

theorem neg_one_le_ez {μ : Measure ℝ} {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    -1 ≤ ez μ p := by
  rw [ez_def]
  have h0 : 0 ≤ ∫ x, p x ∂μ := integral_nonneg fun x ↦ hp.nonneg x
  linarith

theorem ez_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) : ez μ p ≤ 1 := by
  rw [ez_def]
  have h1 : ∫ x, p x ∂μ ≤ 1 :=
    (integral_mono (hp.integrable μ) (integrable_const 1) hp.le_one).trans_eq (by simp)
  linarith

theorem neg_integral_sq_le_ex2z {μ : Measure ℝ} {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    -∫ x, x ^ 2 ∂μ ≤ ex2z μ p := by
  rw [ex2z_def]
  have h0 : 0 ≤ ∫ x, x ^ 2 * p x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (hp.nonneg x)
  linarith

theorem ex2z_le_integral_sq {μ : Measure ℝ} (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    {p : ℝ → ℝ} (hp : IsRandomizedTest p) : ex2z μ p ≤ ∫ x, x ^ 2 ∂μ := by
  rw [ex2z_def]
  have hmul : Integrable (fun x : ℝ ↦ x ^ 2 * p x) μ :=
    exPowZ_integrable (k := 2) (by simpa [sq_abs] using hsq) hp
  have hle : ∫ x, x ^ 2 * p x ∂μ ≤ ∫ x, x ^ 2 ∂μ :=
    integral_mono hmul hsq fun x ↦ mul_le_of_le_one_right (sq_nonneg x) (hp.le_one x)
  linarith

theorem ez_add_mix {μ : Measure ℝ} {p q : ℝ → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    {a b : ℝ} (hab : a + b = 1) :
    ez μ (fun x ↦ a * p x + b * q x) = a * ez μ p + b * ez μ q := by
  rw [ez_def, ez_def, ez_def, integral_add (hp.const_mul a) (hq.const_mul b),
    integral_const_mul, integral_const_mul]
  calc 2 * (a * ∫ x, p x ∂μ + b * ∫ x, q x ∂μ) - 1
      = 2 * (a * ∫ x, p x ∂μ + b * ∫ x, q x ∂μ) - (a + b) := by rw [hab]
    _ = a * (2 * ∫ x, p x ∂μ - 1) + b * (2 * ∫ x, q x ∂μ - 1) := by ring

theorem exPowZ_add_mix {μ : Measure ℝ} {k : ℕ} {p q : ℝ → ℝ}
    (hp : Integrable (fun x : ℝ ↦ x ^ k * p x) μ)
    (hq : Integrable (fun x : ℝ ↦ x ^ k * q x) μ) {a b : ℝ} (hab : a + b = 1) :
    exPowZ μ k (fun x ↦ a * p x + b * q x) = a * exPowZ μ k p + b * exPowZ μ k q := by
  have hrew : (fun x : ℝ ↦ x ^ k * (a * p x + b * q x)) =
      (fun x ↦ a * (x ^ k * p x) + b * (x ^ k * q x)) := by ext x; ring
  rw [exPowZ_def, exPowZ_def, exPowZ_def, hrew,
    integral_add (hp.const_mul a) (hq.const_mul b), integral_const_mul, integral_const_mul]
  calc 2 * (a * ∫ x, x ^ k * p x ∂μ + b * ∫ x, x ^ k * q x ∂μ) - ∫ x, x ^ k ∂μ
      = 2 * (a * ∫ x, x ^ k * p x ∂μ + b * ∫ x, x ^ k * q x ∂μ) -
          (a + b) * ∫ x, x ^ k ∂μ := by rw [hab, one_mul]
    _ = a * (2 * ∫ x, x ^ k * p x ∂μ - ∫ x, x ^ k ∂μ) +
          b * (2 * ∫ x, x ^ k * q x ∂μ - ∫ x, x ^ k ∂μ) := by ring

theorem exz_add_mix {μ : Measure ℝ} {p q : ℝ → ℝ}
    (hp : Integrable (fun x : ℝ ↦ x * p x) μ)
    (hq : Integrable (fun x : ℝ ↦ x * q x) μ) {a b : ℝ} (hab : a + b = 1) :
    exz μ (fun x ↦ a * p x + b * q x) = a * exz μ p + b * exz μ q := by
  simpa [exPowZ_one] using exPowZ_add_mix (k := 1) (by simpa using hp) (by simpa using hq) hab

theorem ex2z_add_mix {μ : Measure ℝ} {p q : ℝ → ℝ}
    (hp : Integrable (fun x : ℝ ↦ x ^ 2 * p x) μ)
    (hq : Integrable (fun x : ℝ ↦ x ^ 2 * q x) μ) {a b : ℝ} (hab : a + b = 1) :
    ex2z μ (fun x ↦ a * p x + b * q x) = a * ex2z μ p + b * ex2z μ q :=
  exPowZ_add_mix (k := 2) hp hq hab

private noncomputable def phi1Linear : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun q := ![q.1 / 2, q.2 / 2]
  invFun v := (2 * v 0, 2 * v 1)
  map_add' q₁ q₂ := by ext i; fin_cases i <;> simp [add_div]
  map_smul' c q := by ext i; fin_cases i <;> simp [mul_div_assoc]
  left_inv q := by ext <;> dsimp <;> ring
  right_inv v := by ext i; fin_cases i <;> dsimp <;> ring

private noncomputable def phi2Linear : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q.1 / 2, q.2.1 / 2, q.2.2 / 2]
  invFun v := (2 * v 0, 2 * v 1, 2 * v 2)
  map_add' q₁ q₂ := by ext i; fin_cases i <;> simp [add_div]
  map_smul' c q := by ext i; fin_cases i <;> simp [mul_div_assoc]
  left_inv q := by ext <;> dsimp <;> ring
  right_inv v := by ext i; fin_cases i <;> dsimp <;> ring

/-- Invertible affine equivalence sending `(ez, exz)` to `(E[p(x)], E[x p(x)])`. -/
noncomputable def phi1 (μ : Measure ℝ) : (ℝ × ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun q := ![(1 + q.1) / 2, (q.2 + ∫ x, x ∂μ) / 2]
  invFun v := (2 * v 0 - 1, 2 * v 1 - ∫ x, x ∂μ)
  left_inv q := by ext <;> dsimp <;> ring
  right_inv v := by ext i; fin_cases i <;> dsimp <;> ring
  linear := phi1Linear
  map_vadd' p v := by ext i; fin_cases i <;> simp [phi1Linear, add_div] <;> ring

/-- Invertible affine equivalence sending `(ez, exz, ex2z)` to
`(E[p(x)], E[x p(x)], E[x^2 p(x)])`. -/
noncomputable def phi2 (μ : Measure ℝ) : (ℝ × ℝ × ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![(1 + q.1) / 2, (q.2.1 + ∫ x, x ∂μ) / 2, (q.2.2 + ∫ x, x ^ 2 ∂μ) / 2]
  invFun v := (2 * v 0 - 1, 2 * v 1 - ∫ x, x ∂μ, 2 * v 2 - ∫ x, x ^ 2 ∂μ)
  left_inv q := by ext <;> dsimp <;> ring
  right_inv v := by ext i; fin_cases i <;> dsimp <;> ring
  linear := phi2Linear
  map_vadd' p v := by ext i; fin_cases i <;> simp [phi2Linear, add_div] <;> ring

@[simp]
theorem phi1_apply (μ : Measure ℝ) (q : ℝ × ℝ) :
    phi1 μ q = ![(1 + q.1) / 2, (q.2 + ∫ x, x ∂μ) / 2] := by rfl

@[simp]
theorem phi1_symm_apply (μ : Measure ℝ) (v : Fin 2 → ℝ) :
    (phi1 μ).symm v = (2 * v 0 - 1, 2 * v 1 - ∫ x, x ∂μ) := by rfl

@[simp]
theorem phi2_apply (μ : Measure ℝ) (q : ℝ × ℝ × ℝ) :
    phi2 μ q = ![(1 + q.1) / 2, (q.2.1 + ∫ x, x ∂μ) / 2, (q.2.2 + ∫ x, x ^ 2 ∂μ) / 2] := by rfl

@[simp]
theorem phi2_symm_apply (μ : Measure ℝ) (v : Fin 3 → ℝ) :
    (phi2 μ).symm v = (2 * v 0 - 1, 2 * v 1 - ∫ x, x ∂μ, 2 * v 2 - ∫ x, x ^ 2 ∂μ) := by rfl

/-- Homeomorphism sending `(ez, exz)` to `(E[p(x)], E[x p(x)])`. -/
noncomputable def phi1Homeo (μ : Measure ℝ) : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) where
  toEquiv := (phi1 μ).toEquiv
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp [phi1] <;> fun_prop
  continuous_invFun := by
    change Continuous fun v : Fin 2 → ℝ ↦ (phi1 μ).symm v
    simp only [phi1_symm_apply]
    refine Continuous.prodMk ?_ ?_ <;> fun_prop

/-- Homeomorphism sending `(ez, exz, ex2z)` to `(E[p(x)], E[x p(x)], E[x^2 p(x)])`. -/
noncomputable def phi2Homeo (μ : Measure ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (Fin 3 → ℝ) where
  toEquiv := (phi2 μ).toEquiv
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp [phi2] <;> fun_prop
  continuous_invFun := by
    change Continuous fun v : Fin 3 → ℝ ↦ (phi2 μ).symm v
    simp only [phi2_symm_apply]
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> fun_prop

@[simp, grind =]
theorem phi1Homeo_apply (μ : Measure ℝ) (q : ℝ × ℝ) :
    phi1Homeo μ q = ![(1 + q.1) / 2, (q.2 + ∫ x, x ∂μ) / 2] := by rfl

@[simp, grind =]
theorem phi1Homeo_symm_apply (μ : Measure ℝ) (v : Fin 2 → ℝ) :
    (phi1Homeo μ).symm v = (2 * v 0 - 1, 2 * v 1 - ∫ x, x ∂μ) := by rfl

@[simp, grind =]
theorem phi2Homeo_apply (μ : Measure ℝ) (q : ℝ × ℝ × ℝ) :
    phi2Homeo μ q =
      ![(1 + q.1) / 2, (q.2.1 + ∫ x, x ∂μ) / 2, (q.2.2 + ∫ x, x ^ 2 ∂μ) / 2] := by rfl

@[simp, grind =]
theorem phi2Homeo_symm_apply (μ : Measure ℝ) (v : Fin 3 → ℝ) :
    (phi2Homeo μ).symm v =
      (2 * v 0 - 1, 2 * v 1 - ∫ x, x ∂μ, 2 * v 2 - ∫ x, x ^ 2 ∂μ) := by rfl

theorem phi1Homeo_isOpenMap (μ : Measure ℝ) : IsOpenMap (phi1Homeo μ) :=
  (phi1Homeo μ).isOpenMap

theorem phi2Homeo_isOpenMap (μ : Measure ℝ) : IsOpenMap (phi2Homeo μ) :=
  (phi2Homeo μ).isOpenMap

theorem phi1Homeo_image_interior (μ : Measure ℝ) (S : Set (ℝ × ℝ)) :
    phi1Homeo μ '' interior S = interior (phi1Homeo μ '' S) :=
  (phi1Homeo μ).image_interior S

theorem phi2Homeo_image_interior (μ : Measure ℝ) (S : Set (ℝ × ℝ × ℝ)) :
    phi2Homeo μ '' interior S = interior (phi2Homeo μ '' S) :=
  (phi2Homeo μ).image_interior S

theorem phi1Homeo_moments (μ : Measure ℝ) (p : ℝ → ℝ) :
    phi1Homeo μ (ez μ p, exz μ p) = momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] p := by
  ext i; fin_cases i <;> simp [ez_def, exz_def, mul_comm]

theorem phi1Homeo_moments_pow (μ : Measure ℝ) (p : ℝ → ℝ) :
    phi1Homeo μ (ez μ p, exz μ p) = momentVec μ (fun (i : Fin 2) (x : ℝ) ↦ x ^ (i : ℕ)) p := by
  rw [phi1Homeo_moments]; ext i; fin_cases i <;> simp

theorem phi2Homeo_moments (μ : Measure ℝ) (p : ℝ → ℝ) :
    phi2Homeo μ (ez μ p, exz μ p, ex2z μ p) =
      momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] p := by
  ext i; fin_cases i <;> simp [ez_def, exz_def, ex2z_def, mul_comm]

theorem phi2Homeo_moments_pow (μ : Measure ℝ) (p : ℝ → ℝ) :
    phi2Homeo μ (ez μ p, exz μ p, ex2z μ p) =
      momentVec μ (fun (i : Fin 3) (x : ℝ) ↦ x ^ (i : ℕ)) p := by
  rw [phi2Homeo_moments]; ext i; fin_cases i <;> simp

end Moments

/-! ### 3. Design Classes and Specific Design Families -/

section DesignFamilies

/-- The class of all measurable design functions `p : ℝ → [0, 1]`. -/
def allDesigns : Set (ℝ → ℝ) := {p | IsRandomizedTest p}

theorem allDesigns_def : allDesigns = {p | IsRandomizedTest p} := by rfl

@[simp, grind =]
theorem mem_allDesigns_iff {p : ℝ → ℝ} : p ∈ allDesigns ↔ IsRandomizedTest p := by rfl

theorem convex_allDesigns : Convex ℝ allDesigns := convex_isRandomizedTest

/-- The class of all monotone measurable design functions `p : ℝ → [0, 1]`. -/
def monotoneDesigns : Set (ℝ → ℝ) := {p | IsMonotoneRandomizedTest p}

theorem monotoneDesigns_def : monotoneDesigns = {p | IsMonotoneRandomizedTest p} := by rfl

@[simp, grind =]
theorem mem_monotoneDesigns_iff {p : ℝ → ℝ} :
    p ∈ monotoneDesigns ↔ IsMonotoneRandomizedTest p := by rfl

theorem monotoneDesigns_subset_allDesigns : monotoneDesigns ⊆ allDesigns :=
  fun _ hp ↦ hp.isRandomizedTest

theorem convex_monotoneDesigns : Convex ℝ monotoneDesigns := convex_isMonotoneRandomizedTest

/-- The `{0, 1}`-valued set indicator design `p_A(x) = 1_{x ∈ A}`. -/
noncomputable def setDesign (A : Set ℝ) : ℝ → ℝ := A.indicator 1

theorem setDesign_def (A : Set ℝ) : setDesign A = A.indicator 1 := by rfl

@[simp, grind =]
theorem setDesign_apply (A : Set ℝ) (x : ℝ) : setDesign A x = A.indicator 1 x := by rfl

theorem isRandomizedTest_setDesign {A : Set ℝ} (hA : MeasurableSet A) :
    IsRandomizedTest (setDesign A) :=
  isRandomizedTest_indicator_one hA

/-- Two-level design taking value `ℓ` for `(x : EReal) < t` and `u` for `t ≤ (x : EReal)`. -/
noncomputable def twoLevelDesign (ℓ u : ℝ) (t : EReal) : ℝ → ℝ :=
  fun (x : ℝ) ↦ @ite ℝ ((x : EReal) < t) (Classical.propDecidable _) ℓ u

theorem twoLevelDesign_def (ℓ u : ℝ) (t : EReal) :
    twoLevelDesign ℓ u t =
      fun (x : ℝ) ↦ @ite ℝ ((x : EReal) < t) (Classical.propDecidable _) ℓ u := by rfl

@[simp, grind =]
theorem twoLevelDesign_apply (ℓ u : ℝ) (t : EReal) (x : ℝ) :
    twoLevelDesign ℓ u t x = @ite ℝ ((x : EReal) < t) (Classical.propDecidable _) ℓ u := by rfl

theorem twoLevelDesign_bot (ℓ u : ℝ) (x : ℝ) : twoLevelDesign ℓ u ⊥ x = u := by
  simp [twoLevelDesign_apply]

theorem twoLevelDesign_top (ℓ u : ℝ) (x : ℝ) : twoLevelDesign ℓ u ⊤ x = ℓ := by
  simp [twoLevelDesign_apply, EReal.coe_lt_top]

theorem twoLevelDesign_coe (ℓ u r x : ℝ) :
    twoLevelDesign ℓ u (r : EReal) x =
      @ite ℝ (x < r) (Classical.propDecidable _) ℓ u := by
  simp only [twoLevelDesign_apply, EReal.coe_lt_coe_iff]

theorem isRandomizedTest_twoLevelDesign {ℓ u : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (t : EReal) : IsRandomizedTest (twoLevelDesign ℓ u t) := by
  classical
  refine isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩
  · have hmeas : MeasurableSet {x : ℝ | (x : EReal) < t} :=
      measurableSet_lt continuous_coe_real_ereal.measurable measurable_const
    have hfun : twoLevelDesign ℓ u t =
        fun x ↦ if x ∈ {x : ℝ | (x : EReal) < t} then ℓ else u := by
      ext x
      simp only [twoLevelDesign_apply, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [hfun]
    exact measurable_const.ite hmeas measurable_const
  · simp only [twoLevelDesign_apply]; split_ifs <;> assumption

theorem isMonotoneRandomizedTest_twoLevelDesign {ℓ u : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hℓu : ℓ ≤ u) (t : EReal) :
    IsMonotoneRandomizedTest (twoLevelDesign ℓ u t) := by
  refine isMonotoneRandomizedTest_iff.mpr
    ⟨isRandomizedTest_twoLevelDesign hℓ hu t, fun x y hxy ↦ ?_⟩
  simp only [twoLevelDesign_apply]
  split_ifs with hx hy1 hy2
  · exact le_rfl
  · exact hℓu
  · exact absurd (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hxy) hy2) hx
  · exact le_rfl

/-- Symmetry predicate `p (-x) = 1 - p x` for a design function. -/
def IsSymmetricDesign (p : ℝ → ℝ) : Prop := ∀ x, p (-x) = 1 - p x

theorem isSymmetricDesign_def (p : ℝ → ℝ) : IsSymmetricDesign p = (∀ x, p (-x) = 1 - p x) := by
  rfl

@[simp, grind =]
theorem isSymmetricDesign_iff {p : ℝ → ℝ} : IsSymmetricDesign p ↔ ∀ x, p (-x) = 1 - p x := by rfl

/-- Three-level symmetric tie-breaker design `p_{3, Δ}`. -/
noncomputable def threeLevelTieBreaker (Δ : ℝ) : ℝ → ℝ := by
  classical exact fun x ↦ if |x| ≤ Δ then (1 / 2 : ℝ) else if Δ < x then 1 else 0

theorem threeLevelTieBreaker_def (Δ : ℝ) :
    threeLevelTieBreaker Δ = fun x ↦
      @ite ℝ (|x| ≤ Δ) (Classical.propDecidable _) (1 / 2 : ℝ)
        (@ite ℝ (Δ < x) (Classical.propDecidable _) 1 0) := by rfl

@[simp, grind =]
theorem threeLevelTieBreaker_apply (Δ x : ℝ) :
    threeLevelTieBreaker Δ x =
      @ite ℝ (|x| ≤ Δ) (Classical.propDecidable _) (1 / 2 : ℝ)
        (@ite ℝ (Δ < x) (Classical.propDecidable _) 1 0) := by rfl

theorem isMonotoneRandomizedTest_threeLevelTieBreaker (Δ : ℝ) :
    IsMonotoneRandomizedTest (threeLevelTieBreaker Δ) := by
  classical
  refine isMonotoneRandomizedTest_iff.mpr
    ⟨isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · have h1 : MeasurableSet {x : ℝ | |x| ≤ Δ} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have h2 : MeasurableSet {x : ℝ | Δ < x} := measurableSet_lt measurable_const measurable_id
    exact measurable_const.ite h1 (measurable_const.ite h2 measurable_const)
  · simp only [threeLevelTieBreaker_apply]; split_ifs <;> norm_num
  · simp only [threeLevelTieBreaker_apply]
    split_ifs with hx1 hy1 hy2 hx2 hy2 hx3 <;> try (norm_num; done)
    · exfalso
      have h1 : Δ < |y| := lt_of_not_ge hy1
      rcases lt_or_ge y 0 with hy0 | hy0
      · rw [abs_of_neg hy0] at h1; linarith [(abs_le.mp hx1).1]
      · rw [abs_of_nonneg hy0] at h1; exact hy2 h1
    · exfalso; linarith [le_abs_self y]
    · exfalso; exact hx3 (lt_of_lt_of_le hx2 hxy)

theorem isSymmetricDesign_threeLevelTieBreaker {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsSymmetricDesign (threeLevelTieBreaker Δ) := by
  classical
  intro x
  simp only [threeLevelTieBreaker_apply, abs_neg]
  split_ifs with h1 h2 h3 h4 <;> try (norm_num; done)
  · linarith
  · exfalso
    have hlt : Δ < |x| := lt_of_not_ge h1
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hlt; exact h4 hlt
    · rw [abs_of_neg hx] at hlt; exact h2 hlt

/-- Quantile-based three-level tie-breaker design `p_{3; zBar, Δ}`. -/
noncomputable def threeLevelQuantileTieBreaker (μ : Measure ℝ) (zBar Δ : ℝ) : ℝ → ℝ := by
  classical
  exact fun x ↦
    let a := μ.quantile ((1 - zBar) / 2 - Δ)
    let b := μ.quantile ((1 - zBar) / 2 + Δ)
    if b ≤ x then 1 else if a < x then (1 / 2 : ℝ) else 0

theorem threeLevelQuantileTieBreaker_def (μ : Measure ℝ) (zBar Δ : ℝ) :
    threeLevelQuantileTieBreaker μ zBar Δ = fun x ↦
      @ite ℝ (μ.quantile ((1 - zBar) / 2 + Δ) ≤ x) (Classical.propDecidable _) 1
        (@ite ℝ (μ.quantile ((1 - zBar) / 2 - Δ) < x) (Classical.propDecidable _)
          (1 / 2 : ℝ) 0) := by rfl

@[simp, grind =]
theorem threeLevelQuantileTieBreaker_apply (μ : Measure ℝ) (zBar Δ x : ℝ) :
    threeLevelQuantileTieBreaker μ zBar Δ x =
      @ite ℝ (μ.quantile ((1 - zBar) / 2 + Δ) ≤ x) (Classical.propDecidable _) 1
        (@ite ℝ (μ.quantile ((1 - zBar) / 2 - Δ) < x) (Classical.propDecidable _)
          (1 / 2 : ℝ) 0) := by rfl

theorem threeLevelQuantileTieBreaker_eq_indicator (μ : Measure ℝ) (zBar Δ x : ℝ) :
    threeLevelQuantileTieBreaker μ zBar Δ x =
      0.5 * (Ioo (μ.quantile ((1 - zBar) / 2 - Δ))
        (μ.quantile ((1 - zBar) / 2 + Δ))).indicator 1 x +
        (Ici (μ.quantile ((1 - zBar) / 2 + Δ))).indicator 1 x := by
  classical
  simp only [threeLevelQuantileTieBreaker_apply, indicator_apply, mem_Ioo, mem_Ici, Pi.one_apply]
  by_cases h1 : μ.quantile ((1 - zBar) / 2 + Δ) ≤ x <;>
    by_cases h2 : μ.quantile ((1 - zBar) / 2 - Δ) < x
  · simp [h1, h1.not_gt]
  · simp [h1, h1.not_gt]
  · simp [h1, h2, lt_of_not_ge h1]; norm_num
  · simp [h1, h2]

theorem isMonotoneRandomizedTest_threeLevelQuantileTieBreaker (μ : Measure ℝ)
    (zBar Δ : ℝ) : IsMonotoneRandomizedTest (threeLevelQuantileTieBreaker μ zBar Δ) := by
  classical
  set a := μ.quantile ((1 - zBar) / 2 - Δ)
  set b := μ.quantile ((1 - zBar) / 2 + Δ)
  refine isMonotoneRandomizedTest_iff.mpr
    ⟨isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · have h1 : MeasurableSet {x : ℝ | b ≤ x} := measurableSet_le measurable_const measurable_id
    have h2 : MeasurableSet {x : ℝ | a < x} := measurableSet_lt measurable_const measurable_id
    exact measurable_const.ite h1 (measurable_const.ite h2 measurable_const)
  · simp only [threeLevelQuantileTieBreaker_apply]; split_ifs <;> norm_num
  · simp only [threeLevelQuantileTieBreaker_apply]
    split_ifs with hx1 hy1 hy2 hx2 hy2 hx3 <;> try (norm_num; done)
    · exact absurd (hx1.trans hxy) hy1
    · exact absurd (hx1.trans hxy) hy1
    · exact absurd (lt_of_lt_of_le hx2 hxy) hx3

end DesignFamilies

/-! ### 4. Information Matrix, Schur Complement, Efficiency, and Optimality -/

section InfoMatrixAndOptimality

/-- Diagonal block `D = diag(1, E[x^2])` of the expected information matrix. -/
noncomputable def blockD (μ : Measure ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, ∫ x, x ^ 2 ∂μ]

theorem blockD_def (μ : Measure ℝ) : blockD μ = Matrix.diagonal ![1, ∫ x, x ^ 2 ∂μ] := by rfl

@[simp, grind =]
theorem blockD_apply (μ : Measure ℝ) (i j : Fin 2) :
    blockD μ i j = Matrix.diagonal ![1, ∫ x, x ^ 2 ∂μ] i j := by rfl

/-- Off-diagonal block `C` of the expected information matrix. -/
noncomputable def blockC (μ : Measure ℝ) (p : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then ez μ p else exz μ p)
    else (if j = 0 then exz μ p else ex2z μ p)

theorem blockC_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    blockC μ p = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then ez μ p else exz μ p)
      else (if j = 0 then exz μ p else ex2z μ p) := by rfl

@[simp, grind =]
theorem blockC_apply (μ : Measure ℝ) (p : ℝ → ℝ) (i j : Fin 2) :
    blockC μ p i j =
      if i = 0 then (if j = 0 then ez μ p else exz μ p)
      else (if j = 0 then exz μ p else ex2z μ p) := by rfl

theorem blockC_isSymm (μ : Measure ℝ) (p : ℝ → ℝ) : (blockC μ p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem blockD_isSymm (μ : Measure ℝ) : (blockD μ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Expected 4x4 information matrix `I(p)` with unit noise variance (`σ = 1`). -/
noncomputable def infoMatrix (μ : Measure ℝ) (p : ℝ → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then ez μ p else exz μ p)
    else if i = 1 then
      (if j = 0 then 0 else if j = 1 then ∫ x, x ^ 2 ∂μ else if j = 2 then exz μ p else ex2z μ p)
    else if i = 2 then
      (if j = 0 then ez μ p else if j = 1 then exz μ p else if j = 2 then 1 else 0)
    else
      (if j = 0 then exz μ p else if j = 1 then ex2z μ p
        else if j = 2 then 0 else ∫ x, x ^ 2 ∂μ)

theorem infoMatrix_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    infoMatrix μ p = Matrix.of fun i j : Fin 4 ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then ez μ p else exz μ p)
      else if i = 1 then
        (if j = 0 then 0 else if j = 1 then ∫ x, x ^ 2 ∂μ
          else if j = 2 then exz μ p else ex2z μ p)
      else if i = 2 then
        (if j = 0 then ez μ p else if j = 1 then exz μ p else if j = 2 then 1 else 0)
      else
        (if j = 0 then exz μ p else if j = 1 then ex2z μ p
          else if j = 2 then 0 else ∫ x, x ^ 2 ∂μ) := by rfl

@[simp, grind =]
theorem infoMatrix_apply (μ : Measure ℝ) (p : ℝ → ℝ) (i j : Fin 4) :
    infoMatrix μ p i j =
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then ez μ p else exz μ p)
      else if i = 1 then
        (if j = 0 then 0 else if j = 1 then ∫ x, x ^ 2 ∂μ
          else if j = 2 then exz μ p else ex2z μ p)
      else if i = 2 then
        (if j = 0 then ez μ p else if j = 1 then exz μ p else if j = 2 then 1 else 0)
      else
        (if j = 0 then exz μ p else if j = 1 then ex2z μ p
          else if j = 2 then 0 else ∫ x, x ^ 2 ∂μ) := by rfl

theorem infoMatrix_isSymm (μ : Measure ℝ) (p : ℝ → ℝ) : (infoMatrix μ p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem infoMatrix_reindex_eq_fromBlocks (μ : Measure ℝ) (p : ℝ → ℝ) :
    Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)).symm
        (finSumFinEquiv (m := 2) (n := 2)).symm (infoMatrix μ p) =
      Matrix.fromBlocks (blockD μ) (blockC μ p) (blockC μ p) (blockD μ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, finSumFinEquiv]

/-- Noise-variance-scaled 4x4 expected information matrix `σ⁻¹ ^ 2 • infoMatrix μ p`. -/
noncomputable def infoMatrixScaled (μ : Measure ℝ) (σ : ℝ) (p : ℝ → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := σ⁻¹ ^ 2 • infoMatrix μ p

theorem infoMatrixScaled_def (μ : Measure ℝ) (σ : ℝ) (p : ℝ → ℝ) :
    infoMatrixScaled μ σ p = σ⁻¹ ^ 2 • infoMatrix μ p := by rfl

@[simp, grind =]
theorem infoMatrixScaled_apply (μ : Measure ℝ) (σ : ℝ) (p : ℝ → ℝ) (i j : Fin 4) :
    infoMatrixScaled μ σ p i j = σ⁻¹ ^ 2 * infoMatrix μ p i j := by rfl

@[simp]
theorem infoMatrixScaled_one (μ : Measure ℝ) (p : ℝ → ℝ) :
    infoMatrixScaled μ 1 p = infoMatrix μ p := by simp [infoMatrixScaled_def]

/-- Explicit 2x2 Schur complement `M(p) = D - C D⁻¹ C`. Note `(schurM μ p) 0 0` is 1-indexed
`M₁₁(p)` in the paper. -/
noncomputable def schurM (μ : Measure ℝ) (p : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let s := ∫ x, x ^ 2 ∂μ
    if i = 0 then
      if j = 0 then 1 - ez μ p ^ 2 - exz μ p ^ 2 / s
      else -exz μ p * ez μ p - ex2z μ p * exz μ p / s
    else
      if j = 0 then -exz μ p * ez μ p - ex2z μ p * exz μ p / s
      else s - exz μ p ^ 2 - ex2z μ p ^ 2 / s

theorem schurM_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    schurM μ p = Matrix.of fun i j : Fin 2 ↦
      let s := ∫ x, x ^ 2 ∂μ
      if i = 0 then
        if j = 0 then 1 - ez μ p ^ 2 - exz μ p ^ 2 / s
        else -exz μ p * ez μ p - ex2z μ p * exz μ p / s
      else
        if j = 0 then -exz μ p * ez μ p - ex2z μ p * exz μ p / s
        else s - exz μ p ^ 2 - ex2z μ p ^ 2 / s := by rfl

/-- Entrywise evaluation of `schurM`. Note `(schurM μ p) 0 0` is 1-indexed `M₁₁(p)`. -/
@[simp, grind =]
theorem schurM_apply (μ : Measure ℝ) (p : ℝ → ℝ) (i j : Fin 2) :
    schurM μ p i j =
      let s := ∫ x, x ^ 2 ∂μ
      if i = 0 then
        if j = 0 then 1 - ez μ p ^ 2 - exz μ p ^ 2 / s
        else -exz μ p * ez μ p - ex2z μ p * exz μ p / s
      else
        if j = 0 then -exz μ p * ez μ p - ex2z μ p * exz μ p / s
        else s - exz μ p ^ 2 - ex2z μ p ^ 2 / s := by rfl

theorem schurM_isSymm (μ : Measure ℝ) (p : ℝ → ℝ) : (schurM μ p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem schurM_eq_schurComplement {μ : Measure ℝ} (hs : ∫ x, x ^ 2 ∂μ ≠ 0) (p : ℝ → ℝ) :
    schurM μ p = Matrix.schurComplement (blockD μ) (blockC μ p) (blockD μ) := by
  have hD_inv : (blockD μ)⁻¹ = Matrix.diagonal ![1, (∫ x, x ^ 2 ∂μ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j
    · simp [blockD_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockD_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockD_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_diagonal, blockD_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq]
      exact mul_inv_cancel₀ hs
  rw [Matrix.schurComplement_eq_sub_transpose, hD_inv, (blockC_isSymm μ p).eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, blockD_apply, blockC_apply, div_eq_mul_inv] <;>
    ring

theorem det_infoMatrix {μ : Measure ℝ} (hs : ∫ x, x ^ 2 ∂μ ≠ 0) (p : ℝ → ℝ) :
    (infoMatrix μ p).det = (∫ x, x ^ 2 ∂μ) * (schurM μ p).det := by
  have hre : (infoMatrix μ p).det =
      (Matrix.fromBlocks (blockD μ) (blockC μ p) (blockC μ p) (blockD μ)).det := by
    rw [← infoMatrix_reindex_eq_fromBlocks, Matrix.det_reindex_self]
  have hunit : IsUnit (blockD μ) := by
    rw [Matrix.isUnit_iff_isUnit_det, blockD_def, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, hs]
  let _ : Invertible (blockD μ) := hunit.invertible
  have hsc : blockD μ - blockC μ p * (blockD μ)⁻¹ * blockC μ p = schurM μ p := by
    conv_lhs => enter [2, 2]; rw [← (blockC_isSymm μ p).eq]
    rw [← Matrix.schurComplement_eq_sub_transpose, ← schurM_eq_schurComplement hs p]
  rw [hre, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, hsc]
  simp [blockD_def, Matrix.det_diagonal, Fin.prod_univ_two]

/-- The `c`-optimality efficiency criterion `Eff(p) = det(M(p)) / M₁₁(p)`. Note that 1-indexed
`M₁₁(p)` in the paper is `(schurM μ p) 0 0` in 0-indexed `Fin 2`. -/
noncomputable def eff (μ : Measure ℝ) (p : ℝ → ℝ) : ℝ :=
  (schurM μ p).det / schurM μ p 0 0

theorem eff_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    eff μ p = (schurM μ p).det / schurM μ p 0 0 := by rfl

/-- The `D`-optimality objective `Ψ_D(A) = log(det(A))`. -/
noncomputable def psiD (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := Real.log A.det

theorem psiD_def (A : Matrix (Fin 4) (Fin 4) ℝ) : psiD A = Real.log A.det := by rfl

/-- Feasibility of a design function `p` in class `F` for constraints `(zBar, xzBar)`. -/
def IsFeasibleFor (μ : Measure ℝ) (F : Set (ℝ → ℝ)) (zBar xzBar : ℝ) (p : ℝ → ℝ) : Prop :=
  p ∈ F ∧ ez μ p = zBar ∧ exz μ p = xzBar

theorem isFeasibleFor_def (μ : Measure ℝ) (F : Set (ℝ → ℝ)) (zBar xzBar : ℝ) (p : ℝ → ℝ) :
    IsFeasibleFor μ F zBar xzBar p = (p ∈ F ∧ ez μ p = zBar ∧ exz μ p = xzBar) := by rfl

@[simp, grind =]
theorem isFeasibleFor_iff {μ : Measure ℝ} {F : Set (ℝ → ℝ)} {zBar xzBar : ℝ} {p : ℝ → ℝ} :
    IsFeasibleFor μ F zBar xzBar p ↔ p ∈ F ∧ ez μ p = zBar ∧ exz μ p = xzBar := by rfl

/-- Optimality of a design function `p` for objective `Ψ` over class `F` subject to
`(zBar, xzBar)`. -/
def IsOptimalDesign (μ : Measure ℝ) (F : Set (ℝ → ℝ)) (Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (zBar xzBar : ℝ) (p : ℝ → ℝ) : Prop :=
  IsFeasibleFor μ F zBar xzBar p ∧
    ∀ q, IsFeasibleFor μ F zBar xzBar q → Ψ (infoMatrix μ q) ≤ Ψ (infoMatrix μ p)

theorem isOptimalDesign_def (μ : Measure ℝ) (F : Set (ℝ → ℝ))
    (Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (zBar xzBar : ℝ) (p : ℝ → ℝ) :
    IsOptimalDesign μ F Ψ zBar xzBar p =
      (IsFeasibleFor μ F zBar xzBar p ∧
        ∀ q, IsFeasibleFor μ F zBar xzBar q → Ψ (infoMatrix μ q) ≤ Ψ (infoMatrix μ p)) := by rfl

@[simp, grind =]
theorem isOptimalDesign_iff {μ : Measure ℝ} {F : Set (ℝ → ℝ)}
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} {zBar xzBar : ℝ} {p : ℝ → ℝ} :
    IsOptimalDesign μ F Ψ zBar xzBar p ↔
      IsFeasibleFor μ F zBar xzBar p ∧
        ∀ q, IsFeasibleFor μ F zBar xzBar q → Ψ (infoMatrix μ q) ≤ Ψ (infoMatrix μ p) := by rfl

end InfoMatrixAndOptimality

/-! ### 5. Finite-Dimensional Fixed-`x` Problem and Reduction -/

section FixedXReduction

/-- Empirical average expected response under the two-line regression model. -/
noncomputable def finiteTwoLineExpectedY (β₀ β₁ β₂ β₃ : ℝ) {n : ℕ} (x p : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (β₀ + β₁ * x i + β₂ * (2 * p i - 1) + β₃ * x i * (2 * p i - 1))

theorem finiteTwoLineExpectedY_def (β₀ β₁ β₂ β₃ : ℝ) {n : ℕ} (x p : Fin n → ℝ) :
    finiteTwoLineExpectedY β₀ β₁ β₂ β₃ x p =
      (n : ℝ)⁻¹ *
        ∑ i : Fin n, (β₀ + β₁ * x i + β₂ * (2 * p i - 1) + β₃ * x i * (2 * p i - 1)) := by rfl

/-- Repaired short-term gain identity under centered fixed running variables:
equals `β₀ + β₂ * (2 * pBar - 1) + β₃ * (2 * xpBar)` (without `- 1` inside the `β₃` factor). -/
theorem finiteTwoLineExpectedY_eq_short_term_gain (β₀ β₁ β₂ β₃ : ℝ) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0) (p : Fin n → ℝ) :
    finiteTwoLineExpectedY β₀ β₁ β₂ β₃ x p =
      β₀ + β₂ * (2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) - 1) +
        β₃ * (2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * p i)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [finiteTwoLineExpectedY_def]
  have h1 : ∀ i : Fin n,
      β₀ + β₁ * x i + β₂ * (2 * p i - 1) + β₃ * x i * (2 * p i - 1) =
        (β₀ - β₂) + (β₁ - β₃) * x i + 2 * β₂ * p i + 2 * β₃ * (x i * p i) := fun i ↦ by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hx, mul_zero, add_zero]
  field_simp [hn0]
  ring

/-- Counterexample refuting the literal source formula `β₀ + β₂ * (2 * pBar - 1) + β₃ * (2 * xpBar
- 1)` whenever `β₃ ≠ 0`. -/
theorem finiteTwoLineExpectedY_eq_short_term_gain_counterexample (β₀ β₁ β₂ β₃ : ℝ)
    (hβ₃ : β₃ ≠ 0) :
    ∃ (n : ℕ) (_ : 0 < n) (x p : Fin n → ℝ),
      ∑ i : Fin n, x i = 0 ∧ (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧
        finiteTwoLineExpectedY β₀ β₁ β₂ β₃ x p ≠
          β₀ + β₂ * (2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) - 1) +
            β₃ * (2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * p i) - 1) := by
  refine ⟨2, by norm_num, ![-1, 1], ![1 / 2, 1 / 2], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · rw [finiteTwoLineExpectedY_eq_short_term_gain β₀ β₁ β₂ β₃ (by norm_num)
      (by simp [Fin.sum_univ_two])]
    simp only [Nat.cast_ofNat, one_div, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_inv_cancel_left₀, neg_mul, one_mul, neg_add_cancel, mul_zero,
      add_zero, zero_sub, mul_neg, mul_one, left_eq_add, neg_eq_zero]
    intro h; exact hβ₃ (by linarith)

/-- Finite-dimensional fixed-`x` 4x4 information matrix. -/
noncomputable def finiteInfoMatrix {n : ℕ} (x p : Fin n → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    (p i • elemInfoMatrix ![1, x i, 1, x i] + (1 - p i) • elemInfoMatrix ![1, x i, -1, -x i])

theorem finiteInfoMatrix_def {n : ℕ} (x p : Fin n → ℝ) :
    finiteInfoMatrix x p = (n : ℝ)⁻¹ • ∑ i : Fin n,
      (p i • elemInfoMatrix ![1, x i, 1, x i] +
        (1 - p i) • elemInfoMatrix ![1, x i, -1, -x i]) := by rfl

@[simp, grind =]
theorem finiteInfoMatrix_apply {n : ℕ} (x p : Fin n → ℝ) (a b : Fin 4) :
    finiteInfoMatrix x p a b = (n : ℝ)⁻¹ * ∑ i : Fin n,
      (p i * ((![1, x i, 1, x i] : Fin 4 → ℝ) a * (![1, x i, 1, x i] : Fin 4 → ℝ) b) +
        (1 - p i) * ((![1, x i, -1, -x i] : Fin 4 → ℝ) a *
          (![1, x i, -1, -x i] : Fin 4 → ℝ) b)) := by
  rw [finiteInfoMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp [elemInfoMatrix_apply]

private lemma elemInfoMatrix_twoLine_entry (p r : ℝ) (a b : Fin 4) :
    (p • elemInfoMatrix ![1, r, 1, r] + (1 - p) • elemInfoMatrix ![1, r, -1, -r]) a b =
      match a.1, b.1 with
      | 0, 0 => 1
      | 0, 1 => r
      | 0, 2 => 2 * p - 1
      | 0, 3 => r * (2 * p - 1)
      | 1, 0 => r
      | 1, 1 => r ^ 2
      | 1, 2 => r * (2 * p - 1)
      | 1, 3 => r ^ 2 * (2 * p - 1)
      | 2, 0 => 2 * p - 1
      | 2, 1 => r * (2 * p - 1)
      | 2, 2 => 1
      | 2, 3 => r
      | 3, 0 => r * (2 * p - 1)
      | 3, 1 => r ^ 2 * (2 * p - 1)
      | 3, 2 => r
      | _, _ => r ^ 2 := by
  fin_cases a <;> fin_cases b <;> simp [elemInfoMatrix_apply] <;> ring

private lemma integral_empiricalFin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (g : ℝ → ℝ) :
    ∫ y, g y ∂(DiscreteDesign.empiricalFin hn x).toMeasure =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) := by
  let ξ := DiscreteDesign.empiricalFin hn x
  rw [DiscreteDesign.integral_toMeasure]
  have hsub : ξ.support ⊆ Finset.univ.image x := by rw [DiscreteDesign.empiricalFin_support]
  calc ∑ y ∈ ξ.support, ξ y * g y
      = ∑ y ∈ Finset.univ.image x, ξ y * g y :=
        Finset.sum_subset hsub fun y _ hy ↦ by
          have hy0 : ξ y = 0 := by simpa [DiscreteDesign.mem_support_iff] using hy
          simp [hy0]
    _ = ∑ y ∈ Finset.univ.image x,
          ((n : ℝ)⁻¹ * ∑ i : Fin n, DiscreteDesign.dirac (x i) y) * g y :=
        Finset.sum_congr rfl fun y _ ↦ by rw [DiscreteDesign.empiricalFin_apply]
    _ = ∑ i : Fin n, (n : ℝ)⁻¹ * ∑ y ∈ Finset.univ.image x,
          DiscreteDesign.dirac (x i) y * g y := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) := by
        rw [← Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (x i)]
        · rw [DiscreteDesign.dirac_apply_self, one_mul]
        · intro y _ hy; rw [DiscreteDesign.dirac_apply_ne hy.symm, zero_mul]
        · intro hmem; exact absurd (Finset.mem_image_of_mem x (Finset.mem_univ i)) hmem

theorem ez_empiricalFin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (p : ℝ → ℝ) :
    ez (DiscreteDesign.empiricalFin hn x).toMeasure p =
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, p (x i)) - 1 := by
  rw [ez_def, integral_empiricalFin hn x p]

theorem exz_empiricalFin {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0)
    (p : ℝ → ℝ) :
    exz (DiscreteDesign.empiricalFin hn x).toMeasure p =
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * p (x i)) := by
  rw [exz_def, integral_empiricalFin hn x (fun y ↦ y * p y),
    integral_empiricalFin hn x (fun y ↦ y)]
  simp [hx]

private lemma finiteInfoMatrix_eq_infoMatrix_of_moments {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i = 0) {pVec : Fin n → ℝ} {p : ℝ → ℝ}
    (hp0 : ∑ i : Fin n, pVec i = ∑ i : Fin n, p (x i))
    (hp1 : ∑ i : Fin n, x i * pVec i = ∑ i : Fin n, x i * p (x i))
    (hp2 : ∑ i : Fin n, x i ^ 2 * pVec i = ∑ i : Fin n, x i ^ 2 * p (x i)) :
    finiteInfoMatrix x pVec = infoMatrix (DiscreteDesign.empiricalFin hn x).toMeasure p := by
  let μ := (DiscreteDesign.empiricalFin hn x).toMeasure
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint_id : ∫ y, y ∂μ = 0 := by rw [integral_empiricalFin hn x (fun y ↦ y)]; simp [hx]
  have hint_sq : ∫ y, y ^ 2 ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 :=
    integral_empiricalFin hn x (fun y ↦ y ^ 2)
  have hez : (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * pVec i - 1) = ez μ p := by
    rw [ez_def, integral_empiricalFin hn x p, ← hp0]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hn0]
  have hexz : (n : ℝ)⁻¹ * ∑ i : Fin n, x i * (2 * pVec i - 1) = exz μ p := by
    rw [exz_def, integral_empiricalFin hn x (fun y ↦ y * p y), hint_id, sub_zero, ← hp1]
    have hsplit : ∑ i : Fin n, x i * (2 * pVec i - 1) =
        ∑ i : Fin n, (2 * (x i * pVec i) - x i) := Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, sub_zero]; ring
  have hex2z : (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 * (2 * pVec i - 1) = ex2z μ p := by
    rw [ex2z_def, integral_empiricalFin hn x (fun y ↦ y ^ 2 * p y), hint_sq, ← hp2]
    have hsplit : ∑ i : Fin n, x i ^ 2 * (2 * pVec i - 1) =
        ∑ i : Fin n, (2 * (x i ^ 2 * pVec i) - x i ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  change finiteInfoMatrix x pVec = infoMatrix μ p
  ext a b
  rw [finiteInfoMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [elemInfoMatrix_twoLine_entry]
  fin_cases a <;> fin_cases b <;> dsimp
  · simp [infoMatrix_apply, hn0]
  · simp [infoMatrix_apply, hx]
  · exact hez.trans (by simp [infoMatrix_apply])
  · exact hexz.trans (by simp [infoMatrix_apply])
  · simp [infoMatrix_apply, hx]
  · simp [infoMatrix_apply, hint_sq]
  · exact hexz.trans (by simp [infoMatrix_apply])
  · exact hex2z.trans (by simp [infoMatrix_apply])
  · exact hez.trans (by simp [infoMatrix_apply])
  · exact hexz.trans (by simp [infoMatrix_apply])
  · simp [infoMatrix_apply, hn0]
  · simp [infoMatrix_apply, hx]
  · exact hexz.trans (by simp [infoMatrix_apply])
  · exact hex2z.trans (by simp [infoMatrix_apply])
  · simp [infoMatrix_apply, hx]
  · simp [infoMatrix_apply, hint_sq]

theorem finiteInfoMatrix_eq_infoMatrix_empiricalFin {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i = 0) (p : ℝ → ℝ) :
    finiteInfoMatrix x (fun i ↦ p (x i)) =
      infoMatrix (DiscreteDesign.empiricalFin hn x).toMeasure p :=
  finiteInfoMatrix_eq_infoMatrix_of_moments hn hx rfl rfl rfl

/-- The finite-dimensional unconstrained design class `[0, 1]^n`. -/
def finiteAllDesigns (n : ℕ) : Set (Fin n → ℝ) := {p | ∀ i, p i ∈ Icc (0 : ℝ) 1}

theorem finiteAllDesigns_def (n : ℕ) :
    finiteAllDesigns n = {p | ∀ i, p i ∈ Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_finiteAllDesigns_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ finiteAllDesigns n ↔ ∀ i, p i ∈ Icc (0 : ℝ) 1 := by rfl

/-- The finite-dimensional monotone design class `{p ∈ [0, 1]^n | Monotone p}`. -/
def finiteMonotoneDesigns (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ Monotone p}

theorem finiteMonotoneDesigns_def (n : ℕ) :
    finiteMonotoneDesigns n = {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ Monotone p} := by rfl

@[simp, grind =]
theorem mem_finiteMonotoneDesigns_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ finiteMonotoneDesigns n ↔ (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ Monotone p := by rfl

/-- Feasibility of a finite design vector `p ∈ A` for constraints `(pBar, xpBar)`. -/
def IsFiniteFeasibleFor {n : ℕ} (x : Fin n → ℝ) (A : Set (Fin n → ℝ)) (pBar xpBar : ℝ)
    (p : Fin n → ℝ) : Prop :=
  p ∈ A ∧ (n : ℝ)⁻¹ * ∑ i : Fin n, p i = pBar ∧ (n : ℝ)⁻¹ * ∑ i : Fin n, x i * p i = xpBar

theorem isFiniteFeasibleFor_def {n : ℕ} (x : Fin n → ℝ) (A : Set (Fin n → ℝ)) (pBar xpBar : ℝ)
    (p : Fin n → ℝ) :
    IsFiniteFeasibleFor x A pBar xpBar p =
      (p ∈ A ∧ (n : ℝ)⁻¹ * ∑ i : Fin n, p i = pBar ∧
        (n : ℝ)⁻¹ * ∑ i : Fin n, x i * p i = xpBar) := by rfl

@[simp, grind =]
theorem isFiniteFeasibleFor_iff {n : ℕ} {x : Fin n → ℝ} {A : Set (Fin n → ℝ)} {pBar xpBar : ℝ}
    {p : Fin n → ℝ} :
    IsFiniteFeasibleFor x A pBar xpBar p ↔
      p ∈ A ∧ (n : ℝ)⁻¹ * ∑ i : Fin n, p i = pBar ∧
        (n : ℝ)⁻¹ * ∑ i : Fin n, x i * p i = xpBar := by rfl

/-- Optimality of a finite design vector `p ∈ A` for objective `Ψ` subject to `(pBar, xpBar)`. -/
def IsFiniteOptimalDesign {n : ℕ} (x : Fin n → ℝ) (A : Set (Fin n → ℝ))
    (Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (pBar xpBar : ℝ) (p : Fin n → ℝ) : Prop :=
  IsFiniteFeasibleFor x A pBar xpBar p ∧
    ∀ q, IsFiniteFeasibleFor x A pBar xpBar q →
      Ψ (finiteInfoMatrix x q) ≤ Ψ (finiteInfoMatrix x p)

theorem isFiniteOptimalDesign_def {n : ℕ} (x : Fin n → ℝ) (A : Set (Fin n → ℝ))
    (Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (pBar xpBar : ℝ) (p : Fin n → ℝ) :
    IsFiniteOptimalDesign x A Ψ pBar xpBar p =
      (IsFiniteFeasibleFor x A pBar xpBar p ∧
        ∀ q, IsFiniteFeasibleFor x A pBar xpBar q →
          Ψ (finiteInfoMatrix x q) ≤ Ψ (finiteInfoMatrix x p)) := by rfl

@[simp, grind =]
theorem isFiniteOptimalDesign_iff {n : ℕ} {x : Fin n → ℝ} {A : Set (Fin n → ℝ)}
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} {pBar xpBar : ℝ} {p : Fin n → ℝ} :
    IsFiniteOptimalDesign x A Ψ pBar xpBar p ↔
      IsFiniteFeasibleFor x A pBar xpBar p ∧
        ∀ q, IsFiniteFeasibleFor x A pBar xpBar q →
          Ψ (finiteInfoMatrix x q) ≤ Ψ (finiteInfoMatrix x p) := by rfl

private noncomputable def tieAverageFn {n : ℕ} (x q : Fin n → ℝ) (r : ℝ) : ℝ := by
  classical
  exact ∑ v ∈ Finset.univ.image x, Set.indicator {v}
    (fun _ ↦ ((Finset.univ.filter (fun j : Fin n ↦ x j = v)).card : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = v), q j) r

private lemma tieAverageFn_mem_Icc {n : ℕ} (x q : Fin n → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (r : ℝ) : tieAverageFn x q r ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hr : r ∈ Finset.univ.image x
  · rw [tieAverageFn, Finset.sum_eq_single r]
    · simp only [Set.indicator_of_mem (Set.mem_singleton r)]
      set S := Finset.univ.filter (fun j : Fin n ↦ x j = r)
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hr
      have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr
        (Finset.Nonempty.card_pos ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩)
      refine ⟨mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun j _ ↦ (hq j).1), ?_⟩
      rw [inv_mul_le_iff₀ hcard, mul_one]
      exact (Finset.sum_le_sum fun j _ ↦ (hq j).2).trans_eq (by simp)
    · intro v _ hv; simp [Set.indicator_of_notMem, Ne.symm hv]
    · intro hnot; exact absurd hr hnot
  · rw [tieAverageFn, Finset.sum_eq_zero]
    · exact ⟨le_rfl, zero_le_one⟩
    · intro v hv
      have hne : r ∉ ({v} : Set ℝ) :=
        fun hmem ↦ hr (by simpa [Set.mem_singleton_iff.mp hmem] using hv)
      simp [Set.indicator_of_notMem hne]

private lemma isRandomizedTest_tieAverageFn {n : ℕ} (x q : Fin n → ℝ)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) : IsRandomizedTest (tieAverageFn x q) := by
  classical
  refine isRandomizedTest_iff.mpr ⟨?_, tieAverageFn_mem_Icc x q hq⟩
  exact Finset.measurable_sum _ fun v _ ↦ measurable_const.indicator (measurableSet_singleton v)

private lemma sum_mul_tieAverageFn {n : ℕ} (x q : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (x i) * tieAverageFn x q (x i) = ∑ i : Fin n, f (x i) * q i := by
  classical
  have hfiber (g : Fin n → ℝ) :
      ∑ i : Fin n, g i = ∑ v ∈ Finset.univ.image x,
        ∑ j ∈ Finset.univ.filter (fun k : Fin n ↦ x k = v), g j := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ _))]
  rw [hfiber (fun i ↦ f (x i) * tieAverageFn x q (x i)), hfiber (fun i ↦ f (x i) * q i)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  set S := Finset.univ.filter (fun k : Fin n ↦ x k = v)
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hv
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.Nonempty.card_pos ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩).ne'
  have hval : tieAverageFn x q v = (S.card : ℝ)⁻¹ * ∑ j ∈ S, q j := by
    rw [tieAverageFn, Finset.sum_eq_single v]
    · simp [S]
    · intro w _ hw; simp [Set.indicator_of_notMem, Ne.symm hw]
    · intro hnot; exact absurd hv hnot
  have hL : ∑ j ∈ S, f (x j) * tieAverageFn x q (x j) =
      (S.card : ℝ) * (f v * tieAverageFn x q v) := by
    calc ∑ j ∈ S, f (x j) * tieAverageFn x q (x j)
        = ∑ _j ∈ S, (f v * tieAverageFn x q v) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = (S.card : ℝ) * (f v * tieAverageFn x q v) := by simp [nsmul_eq_mul]
  have hR : ∑ j ∈ S, f (x j) * q j = f v * ∑ j ∈ S, q j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hL, hR, hval]; field_simp [hcard]

private noncomputable def tieAverageMonoFn {n : ℕ} (x q : Fin n → ℝ) (r : ℝ) : ℝ := by
  classical
  exact if hr : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ r)).Nonempty then
    tieAverageFn x q ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ r)).sup' hr x)
  else 0

private lemma tieAverageMonoFn_eq_on_range {n : ℕ} (x q : Fin n → ℝ) (i : Fin n) :
    tieAverageMonoFn x q (x i) = tieAverageFn x q (x i) := by
  classical
  set B := Finset.univ.filter (fun j : Fin n ↦ x j ≤ x i)
  have hi : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  rw [tieAverageMonoFn, dite_eq_left hi]
  have hsup : B.sup' hi x = x i :=
    le_antisymm (Finset.sup'_le _ _ fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (Finset.le_sup' (s := B) x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))
  rw [hsup]

private lemma isMonotoneRandomizedTest_tieAverageMonoFn {n : ℕ} (x q : Fin n → ℝ)
    (hx : Monotone x) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hqm : Monotone q) :
    IsMonotoneRandomizedTest (tieAverageMonoFn x q) := by
  classical
  have hmono : Monotone (tieAverageMonoFn x q) := by
    intro r₁ r₂ hr
    by_cases h1 : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ r₁)).Nonempty
    · have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≤ r₁) ⊆
          Finset.univ.filter (fun i : Fin n ↦ x i ≤ r₂) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans hr⟩
      have h2 : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ r₂)).Nonempty := h1.mono hsub
      rw [tieAverageMonoFn, dite_eq_left h1, tieAverageMonoFn, dite_eq_left h2]
      obtain ⟨i₁, _, hmax₁⟩ := Finset.exists_mem_eq_sup' h1 x
      obtain ⟨i₂, _, hmax₂⟩ := Finset.exists_mem_eq_sup' h2 x
      rw [hmax₁, hmax₂]
      have hle : x i₁ ≤ x i₂ := by
        rw [← hmax₁, ← hmax₂]; exact Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' x (hsub hj)
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · have hval (i : Fin n) : tieAverageFn x q (x i) =
            ((Finset.univ.filter (fun j : Fin n ↦ x j = x i)).card : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j = x i), q j := by
          rw [tieAverageFn, Finset.sum_eq_single (x i)]
          · simp
          · intro v _ hv; simp [Set.indicator_of_notMem, Ne.symm hv]
          · intro hnot; exact absurd (Finset.mem_image_of_mem x (Finset.mem_univ i)) hnot
        rw [hval i₁, hval i₂]
        set S₁ := Finset.univ.filter (fun j : Fin n ↦ x j = x i₁)
        set S₂ := Finset.univ.filter (fun j : Fin n ↦ x j = x i₂)
        have hc1 : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr
          (Finset.Nonempty.card_pos ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, rfl⟩⟩)
        have hc2 : (0 : ℝ) < S₂.card := Nat.cast_pos.mpr
          (Finset.Nonempty.card_pos ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, rfl⟩⟩)
        have hsum_le : (S₂.card : ℝ) * ∑ j₁ ∈ S₁, q j₁ ≤
            (S₁.card : ℝ) * ∑ j₂ ∈ S₂, q j₂ := by
          calc (S₂.card : ℝ) * ∑ j₁ ∈ S₁, q j₁
              = ∑ _j₂ ∈ S₂, ∑ j₁ ∈ S₁, q j₁ := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j₂ ∈ S₂, ∑ _j₁ ∈ S₁, q j₂ := Finset.sum_le_sum fun j₂ hj₂ ↦
                Finset.sum_le_sum fun j₁ hj₁ ↦ hqm (hx.reflect_lt (by
                  rw [(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
                  exact hlt)).le
            _ = (S₁.card : ℝ) * ∑ j₂ ∈ S₂, q j₂ := by
                simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hc1 hc2]; linarith
    · rw [tieAverageMonoFn, dite_eq_right h1, tieAverageMonoFn]
      split_ifs
      · exact (tieAverageFn_mem_Icc x q hq _).1
      · exact le_rfl
  refine isMonotoneRandomizedTest_iff.mpr
    ⟨isRandomizedTest_iff.mpr ⟨hmono.measurable, fun r ↦ ?_⟩, hmono⟩
  dsimp only [tieAverageMonoFn]; split_ifs
  · exact tieAverageFn_mem_Icc x q hq _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Exact reduction equivalence between finite-dimensional fixed-`x` optimality over
`finiteAllDesigns n` and random-`x` optimality over `allDesigns` for `empiricalFin`. -/
theorem isFiniteOptimalDesign_allDesigns_iff_isOptimalDesign {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0) {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ}
    {pBar xpBar : ℝ} {p : ℝ → ℝ} (hp : p ∈ allDesigns) :
    IsFiniteOptimalDesign x (finiteAllDesigns n) Ψ pBar xpBar (fun i ↦ p (x i)) ↔
      IsOptimalDesign (DiscreteDesign.empiricalFin hn x).toMeasure allDesigns Ψ
        (2 * pBar - 1) (2 * xpBar) p := by
  let μ := (DiscreteDesign.empiricalFin hn x).toMeasure
  have hfeas_iff (q : ℝ → ℝ) (hq : q ∈ allDesigns) :
      IsFiniteFeasibleFor x (finiteAllDesigns n) pBar xpBar (fun i ↦ q (x i)) ↔
        IsFeasibleFor μ allDesigns (2 * pBar - 1) (2 * xpBar) q := by
    rw [isFiniteFeasibleFor_iff, isFeasibleFor_iff, mem_finiteAllDesigns_iff,
      ez_empiricalFin hn x q, exz_empiricalFin hn hx q]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hq, by rw [h1], by rw [h2]⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨fun i ↦ (mem_allDesigns_iff.mp hq).mem_Icc (x i),
        by linarith, by linarith⟩⟩
  constructor
  · intro ⟨hfp, hopt⟩
    refine ⟨(hfeas_iff p hp).mp hfp, fun q hfq ↦ ?_⟩
    rw [← finiteInfoMatrix_eq_infoMatrix_empiricalFin hn hx p,
      ← finiteInfoMatrix_eq_infoMatrix_empiricalFin hn hx q]
    exact hopt _ ((hfeas_iff q hfq.1).mpr hfq)
  · intro ⟨hfp, hopt⟩
    refine ⟨(hfeas_iff p hp).mpr hfp, fun q hfq ↦ ?_⟩
    obtain ⟨hq, hq1, hq2⟩ := hfq
    let qFn := tieAverageFn x q
    have hs0 : ∑ i, qFn (x i) = ∑ i, q i := by simpa using sum_mul_tieAverageFn x q (fun _ ↦ 1)
    have hs1 : ∑ i, x i * qFn (x i) = ∑ i, x i * q i := sum_mul_tieAverageFn x q id
    have hs2 : ∑ i, x i ^ 2 * qFn (x i) = ∑ i, x i ^ 2 * q i :=
      sum_mul_tieAverageFn x q (fun y ↦ y ^ 2)
    have hqFn_feas : IsFeasibleFor μ allDesigns (2 * pBar - 1) (2 * xpBar) qFn := by
      rw [isFeasibleFor_iff, ez_empiricalFin hn x qFn, exz_empiricalFin hn hx qFn, hs0, hs1,
        hq1, hq2]
      exact ⟨isRandomizedTest_tieAverageFn x q hq, rfl, rfl⟩
    have hle := hopt qFn hqFn_feas
    rwa [← finiteInfoMatrix_eq_infoMatrix_empiricalFin hn hx p,
      ← finiteInfoMatrix_eq_infoMatrix_of_moments hn hx hs0.symm hs1.symm hs2.symm] at hle

/-- Exact reduction equivalence between finite-dimensional fixed-`x` optimality over
`finiteMonotoneDesigns n` and random-`x` optimality over `monotoneDesigns` when `Monotone x`. -/
theorem isFiniteOptimalDesign_monotoneDesigns_iff_isOptimalDesign {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0) (hx_mono : Monotone x)
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} {pBar xpBar : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ monotoneDesigns) :
    IsFiniteOptimalDesign x (finiteMonotoneDesigns n) Ψ pBar xpBar (fun i ↦ p (x i)) ↔
      IsOptimalDesign (DiscreteDesign.empiricalFin hn x).toMeasure monotoneDesigns Ψ
        (2 * pBar - 1) (2 * xpBar) p := by
  let μ := (DiscreteDesign.empiricalFin hn x).toMeasure
  have hfeas_iff (q : ℝ → ℝ) (hq : q ∈ monotoneDesigns) :
      IsFiniteFeasibleFor x (finiteMonotoneDesigns n) pBar xpBar (fun i ↦ q (x i)) ↔
        IsFeasibleFor μ monotoneDesigns (2 * pBar - 1) (2 * xpBar) q := by
    rw [isFiniteFeasibleFor_iff, isFeasibleFor_iff, mem_finiteMonotoneDesigns_iff,
      ez_empiricalFin hn x q, exz_empiricalFin hn hx q]
    have hqm : Monotone (fun i ↦ q (x i)) := (mem_monotoneDesigns_iff.mp hq).monotone.comp hx_mono
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hq, by rw [h1], by rw [h2]⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨⟨fun i ↦ (mem_monotoneDesigns_iff.mp hq).isRandomizedTest.mem_Icc (x i),
        hqm⟩, by linarith, by linarith⟩⟩
  constructor
  · intro ⟨hfp, hopt⟩
    refine ⟨(hfeas_iff p hp).mp hfp, fun q hfq ↦ ?_⟩
    rw [← finiteInfoMatrix_eq_infoMatrix_empiricalFin hn hx p,
      ← finiteInfoMatrix_eq_infoMatrix_empiricalFin hn hx q]
    exact hopt _ ((hfeas_iff q hfq.1).mpr hfq)
  · intro ⟨hfp, hopt⟩
    refine ⟨(hfeas_iff p hp).mpr hfp, fun q hfq ↦ ?_⟩
    obtain ⟨⟨hq_icc, hq_mono⟩, hq1, hq2⟩ := hfq
    let qFn := tieAverageMonoFn x q
    have heq (i : Fin n) : qFn (x i) = tieAverageFn x q (x i) :=
      tieAverageMonoFn_eq_on_range x q i
    have hs0 : ∑ i, qFn (x i) = ∑ i, q i := by
      simp_rw [heq]; simpa using sum_mul_tieAverageFn x q (fun _ ↦ 1)
    have hs1 : ∑ i, x i * qFn (x i) = ∑ i, x i * q i := by
      simp_rw [heq]; exact sum_mul_tieAverageFn x q id
    have hs2 : ∑ i, x i ^ 2 * qFn (x i) = ∑ i, x i ^ 2 * q i := by
      simp_rw [heq]; exact sum_mul_tieAverageFn x q (fun y ↦ y ^ 2)
    have hqFn_feas : IsFeasibleFor μ monotoneDesigns (2 * pBar - 1) (2 * xpBar) qFn := by
      rw [isFeasibleFor_iff, ez_empiricalFin hn x qFn, exz_empiricalFin hn hx qFn, hs0, hs1,
        hq1, hq2]
      exact ⟨isMonotoneRandomizedTest_tieAverageMonoFn x q hx_mono hq_icc hq_mono, rfl, rfl⟩
    have hle := hopt qFn hqFn_feas
    rwa [← finiteInfoMatrix_eq_infoMatrix_empiricalFin hn hx p,
      ← finiteInfoMatrix_eq_infoMatrix_of_moments hn hx hs0.symm hs1.symm hs2.symm] at hle

end FixedXReduction

/-! ### 6. Generalized RDD and Feasible Input Space -/

section GeneralizedRDD

/-- Threshold `t ∈ [-∞, ∞]` of the generalized RDD at level `zBar`. -/
noncomputable def genRddThreshold (μ : Measure ℝ) (zBar : ℝ) : EReal :=
  if 1 ≤ zBar then ⊥ else if zBar ≤ -1 then ⊤ else (μ.quantile ((1 - zBar) / 2) : EReal)

theorem genRddThreshold_def (μ : Measure ℝ) (zBar : ℝ) :
    genRddThreshold μ zBar =
      if 1 ≤ zBar then ⊥ else if zBar ≤ -1 then ⊤ else (μ.quantile ((1 - zBar) / 2) : EReal) := by
  rfl

@[simp]
theorem genRddThreshold_of_one_le (μ : Measure ℝ) {zBar : ℝ} (hz : 1 ≤ zBar) :
    genRddThreshold μ zBar = ⊥ := by
  rw [genRddThreshold_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

@[simp]
theorem genRddThreshold_of_le_neg_one (μ : Measure ℝ) {zBar : ℝ} (hz : zBar ≤ -1) :
    genRddThreshold μ zBar = ⊤ := by
  rw [genRddThreshold_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

theorem genRddThreshold_of_Ioo (μ : Measure ℝ) {zBar : ℝ} (hz1 : -1 < zBar) (hz2 : zBar < 1) :
    genRddThreshold μ zBar = (μ.quantile ((1 - zBar) / 2) : EReal) := by
  rw [genRddThreshold_def, ite_eq_right_iff.mpr (fun h ↦ absurd hz2 h.not_gt),
    ite_eq_right_iff.mpr (fun h ↦ absurd hz1 h.not_gt)]

/-- Generalized RDD design `p_{zBar}` maximizing short-term gain at treatment level `zBar`. -/
noncomputable def genRdd (μ : Measure ℝ) (zBar : ℝ) : ℝ → ℝ :=
  if 1 ≤ zBar then fun _ ↦ 1
  else if zBar ≤ -1 then fun _ ↦ 0
  else
    let t := μ.quantile ((1 - zBar) / 2)
    fun x ↦ if x < t then 0 else if t < x then 1
      else if 0 < μ.real {t} then (cdf μ t - (1 - zBar) / 2) / μ.real {t} else 0

theorem genRdd_def (μ : Measure ℝ) (zBar : ℝ) :
    genRdd μ zBar =
      if 1 ≤ zBar then fun _ ↦ 1
      else if zBar ≤ -1 then fun _ ↦ 0
      else
        let t := μ.quantile ((1 - zBar) / 2)
        fun x ↦ if x < t then 0 else if t < x then 1
          else if 0 < μ.real {t} then (cdf μ t - (1 - zBar) / 2) / μ.real {t} else 0 := by rfl

theorem genRdd_apply (μ : Measure ℝ) (zBar x : ℝ) :
    genRdd μ zBar x =
      if 1 ≤ zBar then 1
      else if zBar ≤ -1 then 0
      else
        let t := μ.quantile ((1 - zBar) / 2)
        if x < t then 0 else if t < x then 1
        else if 0 < μ.real {t} then (cdf μ t - (1 - zBar) / 2) / μ.real {t} else 0 := by
  rw [genRdd_def]
  split_ifs <;> rfl

@[simp]
theorem genRdd_of_one_le (μ : Measure ℝ) {zBar : ℝ} (hz : 1 ≤ zBar) :
    genRdd μ zBar = fun _ ↦ 1 := by rw [genRdd_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

@[simp]
theorem genRdd_of_le_neg_one (μ : Measure ℝ) {zBar : ℝ} (hz : zBar ≤ -1) :
    genRdd μ zBar = fun _ ↦ 0 := by
  rw [genRdd_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

theorem genRdd_of_Ioo (μ : Measure ℝ) {zBar : ℝ} (hz1 : -1 < zBar) (hz2 : zBar < 1) :
    genRdd μ zBar =
      let t := μ.quantile ((1 - zBar) / 2)
      fun x ↦ if x < t then 0 else if t < x then 1
        else if 0 < μ.real {t} then (cdf μ t - (1 - zBar) / 2) / μ.real {t} else 0 := by
  rw [genRdd_def, ite_eq_right_iff.mpr (fun h ↦ absurd hz2 h.not_gt),
    ite_eq_right_iff.mpr (fun h ↦ absurd hz1 h.not_gt)]

theorem isMonotoneRandomizedTest_genRdd (μ : Measure ℝ) [IsProbabilityMeasure μ] (zBar : ℝ) :
    IsMonotoneRandomizedTest (genRdd μ zBar) := by
  rcases le_or_gt 1 zBar with hz1 | hz1
  · rw [genRdd_of_one_le μ hz1]; exact isMonotoneRandomizedTest_const ⟨zero_le_one, le_rfl⟩
  rcases le_or_gt zBar (-1) with hz0 | hz0
  · rw [genRdd_of_le_neg_one μ hz0]; exact isMonotoneRandomizedTest_const ⟨le_rfl, zero_le_one⟩
  rw [genRdd_of_Ioo μ hz0 hz1]
  set u := (1 - zBar) / 2
  set t := μ.quantile u
  set c : ℝ := if 0 < μ.real {t} then (cdf μ t - u) / μ.real {t} else 0
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := by
    dsimp [c]
    split_ifs with hpos
    · have hlow : u ≤ cdf μ t := Measure.le_cdf_quantile μ hu1
      have hleft : μ.real (Iio t) ≤ u := Measure.measureReal_Iio_quantile_le μ hu0
      have hset : Iio t ∪ {t} = Iic t := by ext z; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint (Iio t) {t} :=
        Set.disjoint_left.mpr fun z hz hzt ↦
          absurd ((Set.mem_singleton_iff.mp hzt) ▸ hz) (lt_irrefl t)
      have hsplit : cdf μ t = μ.real (Iio t) + μ.real {t} := by
        rw [cdf_eq_real, ← hset, measureReal_union hdisj (measurableSet_singleton t)]
      exact ⟨div_nonneg (sub_nonneg.mpr hlow) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine isMonotoneRandomizedTest_iff.mpr
    ⟨isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · have hlt : MeasurableSet {x : ℝ | x < t} := measurableSet_lt measurable_id measurable_const
    have hgt : MeasurableSet {x : ℝ | t < x} := measurableSet_lt measurable_const measurable_id
    exact measurable_const.ite hlt (measurable_const.ite hgt measurable_const)
  · split_ifs with hx1 hx2 hpos
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · simpa [c, hpos] using hc_mem
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp only
    change (if x < t then (0 : ℝ) else if t < x then 1 else c) ≤
      (if y < t then (0 : ℝ) else if t < y then 1 else c)
    split_ifs with hx1 hy1 hy2 hx2 hy2 hx3 <;> try (norm_num; done)
    · exact hc_mem.1
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact hc_mem.2

theorem isRandomizedTest_genRdd (μ : Measure ℝ) [IsProbabilityMeasure μ] (zBar : ℝ) :
    IsRandomizedTest (genRdd μ zBar) :=
  (isMonotoneRandomizedTest_genRdd μ zBar).isRandomizedTest

/-- Maximum attainable short-term gain `xz_max(zBar) = exz μ (genRdd μ zBar)`. -/
noncomputable def exzMax (μ : Measure ℝ) (zBar : ℝ) : ℝ := exz μ (genRdd μ zBar)

theorem exzMax_def (μ : Measure ℝ) (zBar : ℝ) : exzMax μ zBar = exz μ (genRdd μ zBar) := by rfl

/-- Feasible input space `J = {(zBar, xzBar) | -1 < zBar < 1 ∧ 0 ≤ xzBar ≤ xz_max(zBar)}`. -/
def feasibleInputSpace (μ : Measure ℝ) : Set (ℝ × ℝ) :=
  {q | -1 < q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ exzMax μ q.1}

theorem feasibleInputSpace_def (μ : Measure ℝ) :
    feasibleInputSpace μ = {q | -1 < q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ exzMax μ q.1} := by rfl

@[simp, grind =]
theorem mem_feasibleInputSpace_iff {μ : Measure ℝ} {q : ℝ × ℝ} :
    q ∈ feasibleInputSpace μ ↔ -1 < q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ exzMax μ q.1 := by rfl

end GeneralizedRDD

end Papers.arxiv_2202_12511
