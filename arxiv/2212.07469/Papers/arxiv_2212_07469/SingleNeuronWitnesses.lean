module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v1), https://arxiv.org/abs/2212.07469v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.LossExamples
public import Papers.arxiv_2212_07469.QuasiStatic
public import Papers.arxiv_2212_07469.QuasiStaticLower
public import Papers.arxiv_2212_07469.SingleNeuronBasic
public import Papers.arxiv_2212_07469.SingleNeuronCrossing
public import Papers.arxiv_2212_07469.SingleNeuronGFRate
public import Papers.arxiv_2212_07469.SingleNeuronPhase3

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Single-Neuron Linear Network: Hitting Counterexamples and Non-Vacuity Witnesses

Formalization under standard Lean axioms of the remarks on the non-hitting hypothesis
(`main_neurips.tex`, line 466) together with concrete intended-domain non-vacuity witnesses for
all main single-neuron theorems (`singleNeuron_eos`, `singleNeuron_eos_top`,
`singleNeuron_eos_of_lipschitz_deriv`, `singleNeuron_gf_regime`,
`singleNeuron_gf_convergence_rate`, `singleNeuron_quasi_static`, `quasi_static_warmup_bound`,
`bouncing_phase_upper_bound`, and `bouncing_phase_lower_bound`).

## Main declarations

- `gdX_eq_zero_stationary`: exact stationarity of `(x_t, y_t)` once `x_t = 0`.
- `sqrtLoss_hitting_necessity_before_crossing`, `sqrtLoss_arbitrary_small_hitting_counterexample`:
  concrete `sqrtLoss` trajectories hitting `x_1 = 0` with limiting sharpness strictly exceeding
  `2 / η`.
- `huberLoss_non_hitting_exists`, `huberLoss_eos_witness`: non-hitting and full `β = ⊤` EoS
  witnesses for `huberLoss`.
- `analytic_loss_non_hitting_exists`, `sqrtLoss_non_hitting_exists`, `sqrtLoss_eos_witness`,
  `rescaledSymLogisticLoss_non_hitting_exists`, `rescaledSymLogisticLoss_eos_witness`: generic
  real-analytic non-hitting existence theorem via `η → +∞` asymptotics and isolated-zero
  countability, and full `β = 2` EoS witnesses for `sqrtLoss` and `rescaledSymLogisticLoss`.
- `sqrtLoss_gf_witness`, `sqrtLoss_quasi_static_and_bouncing_witness`, `sqrtLoss_warmup_witness`,
  `higherOrderLoss_three_halves_warmup_witness`: joint intended-domain witnesses for the GF regime,
  GF convergence rate, quasi-static principle, warm-up bound, and bouncing-phase bounds.
-/

public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped ContDiff Topology Papers.arxiv_2212_07469

namespace Papers.arxiv_2212_07469

/-! ### Stationarity on the y-Axis and Hitting Necessity Counterexamples -/

section HittingNecessity

/-- Once `gdX ℓ η x₀ y₀ t = 0`, `(gdX, gdY)` remains constant at `(0, gdY ℓ η x₀ y₀ t)`, so
gradient descent converges to `(0, gdY ℓ η x₀ y₀ t)` with limiting sharpness
`gdY ℓ η x₀ y₀ t ^ 2`. -/
theorem gdX_eq_zero_stationary {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ} {t : ℕ}
    (hx : gdX ℓ η x₀ y₀ t = 0) :
    (∀ t' ≥ t, gdX ℓ η x₀ y₀ t' = 0 ∧ gdY ℓ η x₀ y₀ t' = gdY ℓ η x₀ y₀ t) ∧
      Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 (gdY ℓ η x₀ y₀ t)) ∧
      ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, gdY ℓ η x₀ y₀ t])
        (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = gdY ℓ η x₀ y₀ t ^ 2 := by
  have hrec : ∀ k : ℕ,
      gdX ℓ η x₀ y₀ (t + k) = 0 ∧ gdY ℓ η x₀ y₀ (t + k) = gdY ℓ η x₀ y₀ t := fun k ↦ by
    induction k with
    | zero => exact ⟨hx, rfl⟩
    | succ k ih =>
      rw [← Nat.add_assoc, gdX_succ, gdY_succ, gdStepX_def, gdStepY_def, ih.1, ih.2]
      simp [deriv_zero_eq_zero]
  have hall : ∀ t' ≥ t, gdX ℓ η x₀ y₀ t' = 0 ∧ gdY ℓ η x₀ y₀ t' = gdY ℓ η x₀ y₀ t := by
    intro t' ht'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact hrec k
  have htx : Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun t' ht' ↦ (hall t' ht').1.symm)
  have hty : Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 (gdY ℓ η x₀ y₀ t)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun t' ht' ↦ (hall t' ht').2.symm)
  have heig := maxEigenvalue_hessian_singleNeuronObj_zero_left (gdY ℓ η x₀ y₀ t)
    (IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))
    (deriv_zero_eq_zero (ℓ := ℓ)) (IsSingleNeuronLoss.secondDeriv_zero (ℓ := ℓ))
  exact ⟨hall, htx, hty, heig⟩

/-- Exact hitting counterexample showing necessity of the non-hitting hypothesis
(`main_neurips.tex`, line 466): for `sqrtLoss` with `(xTil, yTil, δ) = (3/4, 5/4, 2)` and
`η = √(75 / 203) ∈ (0, 1)`, iterate `t = 1` hits `x₁ = 0` while `y₁² = 64 / (25 η) > 2 / η`,
freezing the trajectory with limiting sharpness strictly above `2 / η`. -/
theorem sqrtLoss_hitting_necessity_before_crossing :
    let xTil : ℝ := 3 / 4
    let yTil : ℝ := 5 / 4
    let δ : ℝ := 2
    let η : ℝ := Real.sqrt (75 / 203)
    let x₀ : ℝ := Real.sqrt ((2 + δ) / η) * xTil
    let y₀ : ℝ := Real.sqrt ((2 + δ) / η) * yTil
    0 < xTil ∧ xTil < yTil ∧ yTil ^ 2 - xTil ^ 2 = 1 ∧ 0 < δ ∧
    η ∈ Ioo (0 : ℝ) 1 ∧
    gdX sqrtLoss η x₀ y₀ 1 = 0 ∧
    gdY sqrtLoss η x₀ y₀ 1 ^ 2 = 64 / (25 * η) ∧
    2 / η < gdY sqrtLoss η x₀ y₀ 1 ^ 2 ∧
    Tendsto (gdX sqrtLoss η x₀ y₀) atTop (𝓝 0) ∧
    Tendsto (gdY sqrtLoss η x₀ y₀) atTop (𝓝 (gdY sqrtLoss η x₀ y₀ 1)) ∧
    ((isSymmetric_hessian_singleNeuronObj (ℓ := sqrtLoss)
      (z := !₂[0, gdY sqrtLoss η x₀ y₀ 1])
      (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := sqrtLoss))).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = gdY sqrtLoss η x₀ y₀ 1 ^ 2 := by
  dsimp only
  set xTil : ℝ := 3 / 4; set yTil : ℝ := 5 / 4; set δ : ℝ := 2
  set η : ℝ := Real.sqrt (75 / 203)
  set x₀ : ℝ := Real.sqrt ((2 + δ) / η) * xTil
  set y₀ : ℝ := Real.sqrt ((2 + δ) / η) * yTil
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by norm_num)
  have hη_sq : η ^ 2 = 75 / 203 := Real.sq_sqrt (by norm_num)
  have hη_lt1 : η < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [hη_sq]; norm_num)
  have hrt_sq : Real.sqrt ((2 + δ) / η) ^ 2 = 4 / η := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hs₀ : x₀ * y₀ = 15 / (4 * η) := by
    calc x₀ * y₀ = Real.sqrt ((2 + δ) / η) ^ 2 * (xTil * yTil) := by dsimp [x₀, y₀]; ring
      _ = (4 / η) * (15 / 16) := by rw [hrt_sq]; norm_num [xTil, yTil]
      _ = 15 / (4 * η) := by ring
  have hsqrt_s₀ : Real.sqrt (1 + (x₀ * y₀) ^ 2) = 25 / 4 := by
    have hsq : 1 + (x₀ * y₀) ^ 2 = (25 / 4 : ℝ) ^ 2 := by
      rw [hs₀, div_pow, mul_pow, hη_sq]
      field_simp [hη_pos.ne']
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hder : deriv sqrtLoss (x₀ * y₀) = 3 / (5 * η) := by
    rw [deriv_sqrtLoss, hsqrt_s₀, hs₀]
    field_simp [hη_pos.ne']
    norm_num
  have hx₁ : gdX sqrtLoss η x₀ y₀ 1 = 0 := by
    rw [gdX_succ, gdStepX_def, gdX_zero, gdY_zero, hder]
    dsimp [x₀, y₀, xTil, yTil]
    field_simp [hη_pos.ne']
    ring
  have hy₁ : gdY sqrtLoss η x₀ y₀ 1 = (16 / 25 : ℝ) * y₀ := by
    rw [gdY_succ, gdStepY_def, gdX_zero, gdY_zero, hder]
    dsimp [x₀, y₀, xTil, yTil]
    field_simp [hη_pos.ne']
    ring
  have hy₁_sq : gdY sqrtLoss η x₀ y₀ 1 ^ 2 = 64 / (25 * η) := by
    rw [hy₁, mul_pow]
    dsimp [y₀]
    rw [mul_pow, hrt_sq]
    norm_num [yTil]
    ring
  have hy₁_gt : 2 / η < gdY sqrtLoss η x₀ y₀ 1 ^ 2 := by
    rw [hy₁_sq]
    exact (div_lt_div_iff₀ hη_pos (by positivity)).mpr (by nlinarith [hη_pos])
  obtain ⟨_, htx, hty, heig⟩ := gdX_eq_zero_stationary hx₁
  exact ⟨by norm_num [xTil], by norm_num [xTil, yTil], by norm_num [xTil, yTil], by norm_num [δ],
    ⟨hη_pos, hη_lt1⟩, hx₁, hy₁_sq, hy₁_gt, htx, hty, heig⟩

/-- Even for arbitrarily small step sizes `η ≤ η₀`, dropping the non-hitting hypothesis in
`singleNeuron_eos` fails on `sqrtLoss` because `(xTil, yTil, δ)` can be chosen so `x₁ = 0` and
limiting sharpness exceeds `3 / η > 2 / η`. -/
theorem sqrtLoss_arbitrary_small_hitting_counterexample :
    ∀ {η₀ : ℝ}, η₀ ∈ Ioo (0 : ℝ) 1 →
      ∃ xTil yTil δ η : ℝ,
        0 < xTil ∧ xTil < yTil ∧ yTil ^ 2 - xTil ^ 2 = 1 ∧ 0 < δ ∧
        0 < η ∧ η ≤ η₀ ∧
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil
        let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        gdX sqrtLoss η x₀ y₀ 1 = 0 ∧
        3 / η < gdY sqrtLoss η x₀ y₀ 1 ^ 2 ∧
        ∃ y_inf > 0,
          Tendsto (gdX sqrtLoss η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY sqrtLoss η x₀ y₀) atTop (𝓝 y_inf) ∧
          2 / η < y_inf ^ 2 := by
  intro η₀ hη₀
  set a : ℝ := min (η₀ / 3) (1 / 3)
  have ha_pos : 0 < a := lt_min (by linarith [hη₀.1]) (by norm_num)
  have ha_le : a ≤ 1 / 3 := min_le_right _ _
  have ha_η₀ : a ≤ η₀ / 3 := min_le_left _ _
  set xTil : ℝ := a
  set yTil : ℝ := Real.sqrt (1 + a ^ 2)
  set δ : ℝ := 2
  set D : ℝ := 15 + 32 * a ^ 2 + 16 * a ^ 4
  have hD_gt9 : 9 < D := by dsimp [D]; nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  have hD_eq : D = 16 * (1 + a ^ 2) ^ 2 - 1 := by dsimp [D]; ring
  set η : ℝ := 4 * a * yTil / Real.sqrt D
  have hyTil_pos : 0 < yTil := Real.sqrt_pos.mpr (by positivity)
  have hyTil_sq : yTil ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hyTil_lt : yTil < 3 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [hyTil_sq]; nlinarith [ha_pos, ha_le])
  have hsqrtD_gt3 : 3 < Real.sqrt D := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ η₀ := by
    have h1 : 4 * a * yTil < 6 * a := by nlinarith [ha_pos, hyTil_lt]
    have h2 : η < 6 * a / 3 := by
      calc η = 4 * a * yTil / Real.sqrt D := rfl
        _ < 6 * a / Real.sqrt D := div_lt_div_of_pos_right h1 (by positivity)
        _ < 6 * a / 3 := div_lt_div_of_pos_left (by positivity) (by norm_num) hsqrtD_gt3
    linarith [ha_η₀]
  have hη_sq : η ^ 2 = 16 * a ^ 2 * (1 + a ^ 2) / D := by
    dsimp [η]
    rw [div_pow, mul_pow, mul_pow, hyTil_sq, Real.sq_sqrt (by positivity)]
    ring
  set x₀ : ℝ := Real.sqrt ((2 + δ) / η) * xTil
  set y₀ : ℝ := Real.sqrt ((2 + δ) / η) * yTil
  have hrt_pos : 0 < Real.sqrt ((2 + δ) / η) := Real.sqrt_pos.mpr (by positivity)
  have hrt_sq : Real.sqrt ((2 + δ) / η) ^ 2 = 4 / η := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hs₀ : x₀ * y₀ = 4 * a * yTil / η := by
    calc x₀ * y₀ = Real.sqrt ((2 + δ) / η) ^ 2 * (a * yTil) := by dsimp [x₀, y₀, xTil]; ring
      _ = 4 * a * yTil / η := by rw [hrt_sq]; ring
  have hsqrt_s₀ : Real.sqrt (1 + (x₀ * y₀) ^ 2) = 4 * (1 + a ^ 2) := by
    have hsq : 1 + (x₀ * y₀) ^ 2 = (4 * (1 + a ^ 2)) ^ 2 := by
      have h16 : (16 : ℝ) * a ^ 2 * (1 + a ^ 2) ≠ 0 := by positivity
      calc 1 + (x₀ * y₀) ^ 2
          = 1 + (16 * a ^ 2 * (1 + a ^ 2)) / (16 * a ^ 2 * (1 + a ^ 2) / D) := by
              rw [hs₀, div_pow, mul_pow, mul_pow, hyTil_sq, hη_sq]; ring_nf
        _ = 1 + D := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h16]
        _ = (4 * (1 + a ^ 2)) ^ 2 := by rw [hD_eq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hder : deriv sqrtLoss (x₀ * y₀) = a * yTil / (η * (1 + a ^ 2)) := by
    rw [deriv_sqrtLoss, hsqrt_s₀, hs₀]
    field_simp [hη_pos.ne', (by positivity : 1 + a ^ 2 ≠ 0)]
  have hx₁ : gdX sqrtLoss η x₀ y₀ 1 = 0 := by
    rw [gdX_succ, gdStepX_def, gdX_zero, gdY_zero, hder]
    dsimp [x₀, y₀, xTil]
    field_simp [hη_pos.ne', (by positivity : 1 + a ^ 2 ≠ 0)]
    rw [hyTil_sq]
    ring
  have hy₁ : gdY sqrtLoss η x₀ y₀ 1 = y₀ / (1 + a ^ 2) := by
    rw [gdY_succ, gdStepY_def, gdX_zero, gdY_zero, hder]
    dsimp [x₀, y₀, xTil]
    field_simp [hη_pos.ne', (by positivity : 1 + a ^ 2 ≠ 0)]
    ring
  have hy₁_pos : 0 < gdY sqrtLoss η x₀ y₀ 1 := by
    rw [hy₁]
    exact div_pos (mul_pos hrt_pos hyTil_pos) (by positivity)
  have hy₁_sq : gdY sqrtLoss η x₀ y₀ 1 ^ 2 = 4 / ((1 + a ^ 2) * η) := by
    rw [hy₁, div_pow]
    dsimp [y₀]
    rw [mul_pow, hrt_sq, hyTil_sq]
    field_simp [(by positivity : 1 + a ^ 2 ≠ 0), hη_pos.ne']
  have hy₁_gt3 : 3 / η < gdY sqrtLoss η x₀ y₀ 1 ^ 2 := by
    rw [hy₁_sq]
    have ha_lt : 3 * (1 + a ^ 2) < 4 := by nlinarith [ha_pos, ha_le]
    exact (div_lt_div_iff₀ hη_pos (by positivity)).mpr (by nlinarith [hη_pos, ha_lt])
  obtain ⟨_, htx, hty, _⟩ := gdX_eq_zero_stationary hx₁
  refine ⟨xTil, yTil, δ, η, ha_pos, ?_, ?_, by norm_num [δ], hη_pos, hη_le, hx₁, hy₁_gt3,
    gdY sqrtLoss η x₀ y₀ 1, hy₁_pos, htx, hty, ?_⟩
  · exact lt_of_pow_lt_pow_left₀ 2 hyTil_pos.le (by rw [hyTil_sq]; linarith)
  · rw [hyTil_sq]
    ring
  · linarith [div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 3) hη_pos]

end HittingNecessity

/-! ### Shared Rational Asymptotic Core and Analytic Isolated-Zero Tools -/

section NonHittingInfrastructure

private def uvInf : ℕ → ℚ × ℚ
  | 0 => (3 / 4, 5 / 4)
  | t + 1 =>
    let (u, v) := uvInf t
    ((1 - 3 * v ^ 2) * u, (1 - 3 * u ^ 2) * v)

private lemma uvInf_zero : uvInf 0 = (3 / 4, 5 / 4) := rfl

private lemma uvInf_succ (t : ℕ) :
    uvInf (t + 1) =
      ((1 - 3 * (uvInf t).2 ^ 2) * (uvInf t).1,
       (1 - 3 * (uvInf t).1 ^ 2) * (uvInf t).2) := rfl

private lemma three_mul_sq_ne_one_rat (q : ℚ) : (3 : ℚ) * q ^ 2 ≠ 1 := by
  intro h
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hr : ((|q⁻¹| : ℚ) : ℝ) ^ 2 = 3 := by
    have h1 : (3 : ℝ) * (q : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [Rat.cast_abs, sq_abs, Rat.cast_inv, inv_pow, ← one_div,
      div_eq_iff (sq_pos_of_ne_zero (Rat.cast_ne_zero.mpr hq0)).ne']
    linarith [mul_comm ((q : ℝ) ^ 2) 3]
  have hsq : Real.sqrt 3 = ((|q⁻¹| : ℚ) : ℝ) := by
    rw [← hr, Real.sqrt_sq (by exact_mod_cast abs_nonneg q⁻¹)]
  exact Nat.prime_three.irrational_sqrt ⟨|q⁻¹|, hsq.symm⟩

private lemma uvInf_ne_zero (t : ℕ) : (uvInf t).1 ≠ 0 ∧ (uvInf t).2 ≠ 0 := by
  induction t with
  | zero => simp [uvInf_zero]
  | succ t ih =>
    rw [uvInf_succ]
    refine ⟨mul_ne_zero (sub_ne_zero.mpr (three_mul_sq_ne_one_rat _).symm) ih.1,
      mul_ne_zero (sub_ne_zero.mpr (three_mul_sq_ne_one_rat _).symm) ih.2⟩

private lemma countable_of_not_frequently_mem_nhdsNE {S : Set ℝ}
    (hiso : ∀ z ∈ S, ¬ ∃ᶠ w in 𝓝[≠] z, w ∈ S) : S.Countable := by
  have hpair : ∀ z : S, ∃ pq : ℚ × ℚ,
      (pq.1 : ℝ) < z.1 ∧ (z.1 : ℝ) < pq.2 ∧
        ∀ w ∈ S, (pq.1 : ℝ) < w → w < pq.2 → w = z.1 := by
    intro ⟨z, hz⟩
    have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ S := not_frequently.mp (hiso z hz)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnot
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show z - r < z by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show z < z + r by linarith)
    refine ⟨(q₁, q₂), hq₁b, hq₂a, fun w hw hw1 hw2 ↦ ?_⟩
    by_contra hne
    have hmem : w ∈ Metric.ball z r ∩ {z}ᶜ :=
      ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith), hne⟩
    exact hball hmem hw
  choose f hf using hpair
  have hinj : Function.Injective f := fun z₁ z₂ heq ↦ by
    have h1 := hf z₁
    have h2 := hf z₂
    rw [heq] at h1
    exact Subtype.ext (h1.2.2 z₂.1 z₂.2 h2.1 h2.2.1).symm
  exact hinj.countable

private lemma countable_zeros_analyticOnNhd_Ioi {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 0))
    {c : ℝ} (hc : c ∈ Ioi (0 : ℝ)) (hfc : f c ≠ 0) :
    {x ∈ Ioi (0 : ℝ) | f x = 0}.Countable := by
  refine countable_of_not_frequently_mem_nhdsNE fun z hz hfreq ↦ hfc ?_
  have hfreq0 : ∃ᶠ w in 𝓝[≠] z, f w = 0 := hfreq.mono fun _ hw ↦ hw.2
  exact hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi hz.1 hfreq0 hc

private lemma countable_zeros_analyticOnNhd_univ {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {c : ℝ} (hfc : f c ≠ 0) : {x : ℝ | f x = 0}.Countable := by
  refine countable_of_not_frequently_mem_nhdsNE fun z _ hfreq ↦ hfc ?_
  have hfreq0 : ∃ᶠ w in 𝓝[≠] z, f w = 0 := hfreq.mono fun _ hw ↦ hw
  exact hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) hfreq0 (mem_univ c)

private lemma exists_mem_Ioc_notMem_of_countable {η₀ : ℝ} (hη₀ : 0 < η₀) {B : Set ℝ}
    (hB : B.Countable) : ∃ η ∈ Ioc (0 : ℝ) η₀, η ∉ B := by
  by_contra hsub
  push Not at hsub
  have hunc : ¬ (Ioc (0 : ℝ) η₀).Countable := by simp [Cardinal.Real.Ioc_countable_iff, hη₀]
  exact hunc (hB.mono fun η hη ↦ hsub η hη)

private lemma exists_mem_Icc_notMem_of_countable {a b : ℝ} (hab : a < b) {B : Set ℝ}
    (hB : B.Countable) : ∃ x ∈ Icc a b, x ∉ B := by
  by_contra hsub
  push Not at hsub
  have hunc : ¬ (Icc a b).Countable := by simp [Cardinal.Real.Icc_countable_iff, hab]
  exact hunc (hB.mono fun x hx ↦ hsub x hx)

private lemma analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  have hpow : AnalyticAt ℝ (fun x : ℝ ↦ Real.sqrt c * (1 + (x - c) / c) ^ ((1 : ℝ) / 2)) c :=
    analyticAt_const.mul
      ((Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt.comp_of_eq
        ((analyticAt_id.sub analyticAt_const).div analyticAt_const hc.ne') (by simp))
  refine hpow.congr ?_
  filter_upwards [Ioi_mem_nhds hc] with x hx
  rw [show 1 + (x - c) / c = x / c by field_simp [hc.ne']; ring, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.div_rpow hx.le hc.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']

private lemma eos_witness_of_non_hitting {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (heos_all : ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + 1) / η) * (3 / 4)
        let y₀ := Real.sqrt ((2 + 1) / η) * (5 / 4)
        (∀ t : ℕ, 1 ≤ t → 2 / η < gdY ℓ η x₀ y₀ t ^ 2 → gdX ℓ η x₀ y₀ t ≠ 0) →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧ Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
            (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
          2 / η - C * η ^ eosRateExponent β ≤ y_inf ^ 2 ∧ y_inf ^ 2 ≤ 2 / η)
    (hnonhit : ∀ {η₀ : ℝ}, 0 < η₀ →
      ∃ η ∈ Ioc (0 : ℝ) η₀,
        let x₀ := Real.sqrt (3 / η) * (3 / 4)
        let y₀ := Real.sqrt (3 / η) * (5 / 4)
        ∀ t : ℕ, gdX ℓ η x₀ y₀ t ≠ 0) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ y_inf > 0,
      let x₀ := Real.sqrt ((2 + 1) / η) * (3 / 4)
      let y₀ := Real.sqrt ((2 + 1) / η) * (5 / 4)
      (∀ t : ℕ, gdX ℓ η x₀ y₀ t ≠ 0) ∧
      Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
      ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
        (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
      2 / η - C * η ^ eosRateExponent β ≤ y_inf ^ 2 ∧
      y_inf ^ 2 ≤ 2 / η := by
  obtain ⟨η₀, hη₀, C, hC, heos⟩ := heos_all
  obtain ⟨η, hη_mem, h_nz⟩ := hnonhit hη₀.1
  have hη_lt1 : η < 1 := hη_mem.2.trans_lt hη₀.2
  have h_nz' : ∀ t : ℕ, 1 ≤ t →
      2 / η < gdY ℓ η (Real.sqrt ((2 + 1) / η) * (3 / 4))
        (Real.sqrt ((2 + 1) / η) * (5 / 4)) t ^ 2 →
      gdX ℓ η (Real.sqrt ((2 + 1) / η) * (3 / 4))
        (Real.sqrt ((2 + 1) / η) * (5 / 4)) t ≠ 0 :=
    fun t _ _ ↦ by simpa [show (2 + 1 : ℝ) = 3 by norm_num] using h_nz t
  obtain ⟨y_inf, hy_inf_pos, htx, hty, heig, hlb, hub⟩ := heos hη_mem.1 hη_mem.2 h_nz'
  refine ⟨η, ⟨hη_mem.1, hη_lt1⟩, C, hC, y_inf, hy_inf_pos, ?_, htx, hty, heig, hlb, hub⟩
  simpa [show (2 + 1 : ℝ) = 3 by norm_num] using h_nz

end NonHittingInfrastructure

/-! ### Huber Loss Non-Hitting and Edge-of-Stability Witness -/

section HuberWitness

private noncomputable def huberStepPolys :
    List (Fin 3) → Polynomial ℚ × Polynomial ℚ
  | [] => (Polynomial.C (3 / 4), Polynomial.C (5 / 4))
  | m :: σ =>
    let pq := huberStepPolys σ
    if m = 0 then ((1 - 3 * pq.2 ^ 2) * pq.1, (1 - 3 * pq.1 ^ 2) * pq.2)
    else if m = 1 then (pq.1 - Polynomial.X * pq.2, pq.2 - Polynomial.X * pq.1)
    else (pq.1 + Polynomial.X * pq.2, pq.2 + Polynomial.X * pq.1)

private lemma huberStepPolys_eval_zero_ne_zero (σ : List (Fin 3)) :
    (huberStepPolys σ).1.eval 0 ≠ 0 ∧ (huberStepPolys σ).2.eval 0 ≠ 0 := by
  induction σ with
  | nil => simp [huberStepPolys]
  | cons m σ ih =>
    dsimp [huberStepPolys]
    split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      zero_mul, sub_zero, add_zero]
    · exact ⟨mul_ne_zero (sub_ne_zero.mpr (three_mul_sq_ne_one_rat _).symm) ih.1,
        mul_ne_zero (sub_ne_zero.mpr (three_mul_sq_ne_one_rat _).symm) ih.2⟩
    · exact ih
    · exact ih

private lemma huberStepPolys_ne_zero (σ : List (Fin 3)) : (huberStepPolys σ).1 ≠ 0 := by
  intro h0
  exact (huberStepPolys_eval_zero_ne_zero σ).1 (by simp [h0])

private lemma gd_huber_eq_huberStepPolys {η : ℝ} (hη : 0 < η) (t : ℕ) :
    let x₀ := Real.sqrt (3 / η) * (3 / 4)
    let y₀ := Real.sqrt (3 / η) * (5 / 4)
    ∃ σ : List (Fin 3),
      gdX huberLoss η x₀ y₀ t = Real.sqrt (3 / η) * Polynomial.aeval η (huberStepPolys σ).1 ∧
      gdY huberLoss η x₀ y₀ t = Real.sqrt (3 / η) * Polynomial.aeval η (huberStepPolys σ).2 := by
  dsimp only
  set x₀ := Real.sqrt (3 / η) * (3 / 4)
  set y₀ := Real.sqrt (3 / η) * (5 / 4)
  induction t with
  | zero =>
    refine ⟨[], ?_, ?_⟩ <;> simp [huberStepPolys, gdX_zero, gdY_zero, x₀, y₀]
  | succ t ih =>
    obtain ⟨σ, hx_t, hy_t⟩ := ih
    set P := (huberStepPolys σ).1; set Q := (huberStepPolys σ).2
    set p : ℝ := Polynomial.aeval η P; set q : ℝ := Polynomial.aeval η Q
    have hrt_sq : Real.sqrt (3 / η) ^ 2 = 3 / η := Real.sq_sqrt (by positivity)
    rw [gdX_succ, gdY_succ, gdStepX_def, gdStepY_def, deriv_huberLoss]
    by_cases h1 : |gdX huberLoss η x₀ y₀ t * gdY huberLoss η x₀ y₀ t| ≤ 1
    · refine ⟨(0 : Fin 3) :: σ, ?_, ?_⟩
      · simp only [h1, ↓reduceIte, huberStepPolys, map_mul, map_sub, map_one, map_ofNat, map_pow]
        rw [hx_t, hy_t]
        have hrt : Real.sqrt (3 / η) * p * (Real.sqrt (3 / η) * q) = (3 / η) * (p * q) := by
          calc Real.sqrt (3 / η) * p * (Real.sqrt (3 / η) * q)
              = Real.sqrt (3 / η) ^ 2 * (p * q) := by ring
            _ = (3 / η) * (p * q) := by rw [hrt_sq]
        change Real.sqrt (3 / η) * p -
            η * (Real.sqrt (3 / η) * p * (Real.sqrt (3 / η) * q)) * (Real.sqrt (3 / η) * q) = _
        rw [hrt]
        field_simp [hη.ne']
        ring
      · simp only [h1, ↓reduceIte, huberStepPolys, map_mul, map_sub, map_one, map_ofNat, map_pow]
        rw [hx_t, hy_t]
        have hrt : Real.sqrt (3 / η) * p * (Real.sqrt (3 / η) * q) = (3 / η) * (p * q) := by
          calc Real.sqrt (3 / η) * p * (Real.sqrt (3 / η) * q)
              = Real.sqrt (3 / η) ^ 2 * (p * q) := by ring
            _ = (3 / η) * (p * q) := by rw [hrt_sq]
        change Real.sqrt (3 / η) * q -
            η * (Real.sqrt (3 / η) * p * (Real.sqrt (3 / η) * q)) * (Real.sqrt (3 / η) * p) = _
        rw [hrt]
        field_simp [hη.ne']
        ring
    · by_cases h2 : 0 < gdX huberLoss η x₀ y₀ t * gdY huberLoss η x₀ y₀ t
      · refine ⟨(1 : Fin 3) :: σ, ?_, ?_⟩
        · simp only [h1, ↓reduceIte, h2, huberStepPolys, Fin.reduceEq, map_sub, map_mul,
            Polynomial.aeval_X]
          rw [hx_t, hy_t]
          ring
        · simp only [h1, ↓reduceIte, h2, huberStepPolys, Fin.reduceEq, map_sub, map_mul,
            Polynomial.aeval_X]
          rw [hx_t, hy_t]
          ring
      · refine ⟨(2 : Fin 3) :: σ, ?_, ?_⟩
        · simp only [h1, ↓reduceIte, h2, huberStepPolys, Fin.reduceEq, map_add, map_mul,
            Polynomial.aeval_X]
          rw [hx_t, hy_t]
          ring
        · simp only [h1, ↓reduceIte, h2, huberStepPolys, Fin.reduceEq, map_add, map_mul,
            Polynomial.aeval_X]
          rw [hx_t, hy_t]
          ring

/-- Existence of arbitrarily small step sizes `η ∈ (0, η₀]` for which `huberLoss` initialized at
`√(3 / η) * (3 / 4, 5 / 4)` never hits the `y`-axis (`x_t ≠ 0` for all `t`). -/
theorem huberLoss_non_hitting_exists :
    ∀ {η₀ : ℝ}, 0 < η₀ →
      ∃ η ∈ Ioc (0 : ℝ) η₀,
        let x₀ := Real.sqrt (3 / η) * (3 / 4)
        let y₀ := Real.sqrt (3 / η) * (5 / 4)
        ∀ t : ℕ, gdX huberLoss η x₀ y₀ t ≠ 0 := by
  intro η₀ hη₀
  let bad : Set ℝ := ⋃ σ : List (Fin 3), (huberStepPolys σ).1.rootSet ℝ
  have hbad : bad.Countable := Set.countable_iUnion fun σ ↦
    (Polynomial.rootSet_finite (huberStepPolys σ).1 ℝ).countable
  obtain ⟨η, hη_mem, hη_not⟩ := exists_mem_Ioc_notMem_of_countable hη₀ hbad
  refine ⟨η, hη_mem, fun t hx_zero ↦ hη_not ?_⟩
  obtain ⟨σ, hx_eq, _⟩ := gd_huber_eq_huberStepPolys hη_mem.1 t
  have hrt_pos : 0 < Real.sqrt (3 / η) := Real.sqrt_pos.mpr (div_pos (by norm_num) hη_mem.1)
  have haeval : Polynomial.aeval η (huberStepPolys σ).1 = 0 := by
    have := mul_eq_zero.mp (hx_eq.symm.trans hx_zero)
    exact this.resolve_left hrt_pos.ne'
  refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
  exact (Polynomial.mem_rootSet_of_injective (RingHom.injective (algebraMap ℚ ℝ))
    (huberStepPolys_ne_zero σ)).mpr haeval

/-- Joint intended-domain witness for `singleNeuron_eos` and `singleNeuron_eos_top` on
`huberLoss` (`β = ⊤`). -/
theorem huberLoss_eos_witness :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ y_inf > 0,
      let x₀ := Real.sqrt ((2 + 1) / η) * (3 / 4)
      let y₀ := Real.sqrt ((2 + 1) / η) * (5 / 4)
      (∀ t : ℕ, gdX huberLoss η x₀ y₀ t ≠ 0) ∧
      Tendsto (gdX huberLoss η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY huberLoss η x₀ y₀) atTop (𝓝 y_inf) ∧
      ((isSymmetric_hessian_singleNeuronObj (ℓ := huberLoss) (z := !₂[0, y_inf])
        (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := huberLoss))).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
      2 / η - C * η ^ eosRateExponent ⊤ ≤ y_inf ^ 2 ∧
      y_inf ^ 2 ≤ 2 / η :=
  eos_witness_of_non_hitting
    (singleNeuron_eos_top (ℓ := huberLoss) hasOriginRate_huberLoss
      (xTil := 3 / 4) (yTil := 5 / 4) (δ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun hη₀ ↦ huberLoss_non_hitting_exists hη₀)

end HuberWitness

/-! ### Generic Analytic Non-Hitting Theorem and Smooth Loss Witnesses -/

section AnalyticLosses

private def rescaledUV (ℓ : ℝ → ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (3 / 4, 5 / 4)
  | t + 1, η =>
    let p := rescaledUV ℓ t η
    let g := η * deriv ℓ ((3 / η) * p.1 * p.2)
    (p.1 - g * p.2, p.2 - g * p.1)

private lemma rescaledUV_zero (ℓ : ℝ → ℝ) (η : ℝ) : rescaledUV ℓ 0 η = (3 / 4, 5 / 4) := rfl

private lemma rescaledUV_succ (ℓ : ℝ → ℝ) (t : ℕ) (η : ℝ) :
    rescaledUV ℓ (t + 1) η =
      ((rescaledUV ℓ t η).1 -
          η * deriv ℓ ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) *
            (rescaledUV ℓ t η).2,
       (rescaledUV ℓ t η).2 -
          η * deriv ℓ ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) *
            (rescaledUV ℓ t η).1) := rfl

private lemma gd_eq_rescaledUV (ℓ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (t : ℕ) :
    let x₀ := Real.sqrt (3 / η) * (3 / 4)
    let y₀ := Real.sqrt (3 / η) * (5 / 4)
    gdX ℓ η x₀ y₀ t = Real.sqrt (3 / η) * (rescaledUV ℓ t η).1 ∧
      gdY ℓ η x₀ y₀ t = Real.sqrt (3 / η) * (rescaledUV ℓ t η).2 := by
  dsimp only
  induction t with
  | zero => simp [rescaledUV_zero, gdX_zero, gdY_zero]
  | succ t ih =>
    have hrt_sq : Real.sqrt (3 / η) ^ 2 = 3 / η := Real.sq_sqrt (by positivity)
    have hprod : gdX ℓ η (Real.sqrt (3 / η) * (3 / 4)) (Real.sqrt (3 / η) * (5 / 4)) t *
          gdY ℓ η (Real.sqrt (3 / η) * (3 / 4)) (Real.sqrt (3 / η) * (5 / 4)) t =
        (3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2 := by
      calc gdX ℓ η _ _ t * gdY ℓ η _ _ t
          = Real.sqrt (3 / η) ^ 2 * ((rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) := by
              rw [ih.1, ih.2]; ring
        _ = (3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2 := by rw [hrt_sq]; ring
    rw [gdX_succ, gdY_succ, gdStepX_def, gdStepY_def, hprod, ih.1, ih.2, rescaledUV_succ]
    constructor <;> ring

private lemma analyticOnNhd_rescaledUV {ℓ : ℝ → ℝ} (hℓ : AnalyticOnNhd ℝ (deriv ℓ) univ)
    (t : ℕ) :
    AnalyticOnNhd ℝ (fun η ↦ (rescaledUV ℓ t η).1) (Ioi 0) ∧
      AnalyticOnNhd ℝ (fun η ↦ (rescaledUV ℓ t η).2) (Ioi 0) := by
  induction t with
  | zero => exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  | succ t ih =>
    have h_arg : AnalyticOnNhd ℝ
        (fun η ↦ (3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) (Ioi 0) :=
      ((analyticOnNhd_const.div analyticOnNhd_id fun _ hη ↦ ne_of_gt hη).mul ih.1).mul ih.2
    have h_comp : AnalyticOnNhd ℝ
        (fun η ↦ deriv ℓ ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2)) (Ioi 0) :=
      hℓ.comp h_arg fun _ _ ↦ mem_univ _
    have hg : AnalyticOnNhd ℝ
        (fun η ↦ η * deriv ℓ ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2))
        (Ioi 0) :=
      analyticOnNhd_id.mul h_comp
    refine ⟨?_, ?_⟩
    · simpa [rescaledUV_succ] using ih.1.fun_sub (hg.mul ih.2)
    · simpa [rescaledUV_succ] using ih.2.fun_sub (hg.mul ih.1)

private lemma tendsto_rescaledUV_atTop {ℓ : ℝ → ℝ} (h0 : deriv ℓ 0 = 0)
    (hd : HasDerivAt (deriv ℓ) 1 0) (t : ℕ) :
    Tendsto (fun η ↦ (rescaledUV ℓ t η).1) atTop (𝓝 ((uvInf t).1 : ℝ)) ∧
      Tendsto (fun η ↦ (rescaledUV ℓ t η).2) atTop (𝓝 ((uvInf t).2 : ℝ)) := by
  let q : ℝ → ℝ := fun z ↦ if z = 0 then 1 else deriv ℓ z / z
  have hq_cont : ContinuousAt q 0 := by
    have hsl : Tendsto (slope (deriv ℓ) 0) (𝓝[≠] 0) (𝓝 1) := hasDerivAt_iff_tendsto_slope.mp hd
    have heq : slope (deriv ℓ) 0 =ᶠ[𝓝[≠] 0] q := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      simp [q, slope, hz, h0, div_eq_inv_mul]
    have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (q 0)) := by
      simpa [q] using hsl.congr' heq
    exact continuousAt_iff_punctured_nhds.mpr hlim
  have hq_mul : ∀ z : ℝ, deriv ℓ z = z * q z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz, h0]
    · simp [q, hz, mul_div_cancel₀]
  induction t with
  | zero =>
    have h34 : ((uvInf 0).1 : ℝ) = 3 / 4 := by norm_num [uvInf_zero]
    have h54 : ((uvInf 0).2 : ℝ) = 5 / 4 := by norm_num [uvInf_zero]
    rw [h34, h54]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | succ t ih =>
    have h3η : Tendsto (fun η : ℝ ↦ 3 / η) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have harg : Tendsto (fun η : ℝ ↦ (3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2)
        atTop (𝓝 0) := by
      simpa using (h3η.mul ih.1).mul ih.2
    have hq_lim : Tendsto (fun η : ℝ ↦
        q ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2)) atTop (𝓝 1) := by
      have hq0 : q 0 = 1 := by simp [q]
      rw [← hq0]
      exact hq_cont.tendsto.comp harg
    have h3p : Tendsto (fun η : ℝ ↦ 3 * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2)
        atTop (𝓝 (3 * ((uvInf t).1 : ℝ) * ((uvInf t).2 : ℝ))) :=
      (tendsto_const_nhds.mul ih.1).mul ih.2
    have hg_eq : ∀ᶠ η : ℝ in atTop,
        η * deriv ℓ ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) =
          (3 * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) *
            q ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
      rw [hq_mul]
      field_simp [hη.ne']
    have hg_lim : Tendsto (fun η : ℝ ↦
        η * deriv ℓ ((3 / η) * (rescaledUV ℓ t η).1 * (rescaledUV ℓ t η).2))
        atTop (𝓝 (3 * ((uvInf t).1 : ℝ) * ((uvInf t).2 : ℝ))) := by
      refine Tendsto.congr' (hg_eq.mono fun _ h ↦ h.symm) ?_
      simpa using h3p.mul hq_lim
    have hu_lim : ((uvInf (t + 1)).1 : ℝ) =
        ((uvInf t).1 : ℝ) - 3 * ((uvInf t).1 : ℝ) * ((uvInf t).2 : ℝ) * ((uvInf t).2 : ℝ) := by
      rw [uvInf_succ]
      push_cast
      ring
    have hv_lim : ((uvInf (t + 1)).2 : ℝ) =
        ((uvInf t).2 : ℝ) - 3 * ((uvInf t).1 : ℝ) * ((uvInf t).2 : ℝ) * ((uvInf t).1 : ℝ) := by
      rw [uvInf_succ]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · simp only [rescaledUV_succ, hu_lim]
      exact ih.1.sub (hg_lim.mul ih.2)
    · simp only [rescaledUV_succ, hv_lim]
      exact ih.2.sub (hg_lim.mul ih.1)

/-- Generic real-analytic non-hitting existence theorem: if `deriv ℓ` is real-analytic everywhere
with `ℓ'(0) = 0` and `ℓ''(0) = 1`, then for every `η₀ > 0` there exists `η ∈ (0, η₀]` for which
gradient descent initialized at `√(3 / η) * (3 / 4, 5 / 4)` never hits `x_t = 0`. -/
theorem analytic_loss_non_hitting_exists {ℓ : ℝ → ℝ} (han : AnalyticOnNhd ℝ (deriv ℓ) univ)
    (h0 : deriv ℓ 0 = 0) (hd : HasDerivAt (deriv ℓ) 1 0) :
    ∀ {η₀ : ℝ}, 0 < η₀ →
      ∃ η ∈ Ioc (0 : ℝ) η₀,
        let x₀ := Real.sqrt (3 / η) * (3 / 4)
        let y₀ := Real.sqrt (3 / η) * (5 / 4)
        ∀ t : ℕ, gdX ℓ η x₀ y₀ t ≠ 0 := by
  intro η₀ hη₀
  let bad : Set ℝ := ⋃ t : ℕ, {η ∈ Ioi (0 : ℝ) | (rescaledUV ℓ t η).1 = 0}
  have hbad : bad.Countable := Set.countable_iUnion fun t ↦ by
    have hlim := (tendsto_rescaledUV_atTop h0 hd t).1
    have hne : ((uvInf t).1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (uvInf_ne_zero t).1
    obtain ⟨c, hc_ne, hc0⟩ :=
      ((hlim.eventually (eventually_ne_nhds hne)).and (eventually_gt_atTop (0 : ℝ))).exists
    exact countable_zeros_analyticOnNhd_Ioi (analyticOnNhd_rescaledUV han t).1 hc0 hc_ne
  obtain ⟨η, hη_mem, hη_not⟩ := exists_mem_Ioc_notMem_of_countable hη₀ hbad
  refine ⟨η, hη_mem, fun t hx_zero ↦ hη_not ?_⟩
  have hgd := (gd_eq_rescaledUV ℓ hη_mem.1 t).1
  have hrt_pos : 0 < Real.sqrt (3 / η) := Real.sqrt_pos.mpr (div_pos (by norm_num) hη_mem.1)
  have hu0 : (rescaledUV ℓ t η).1 = 0 :=
    (mul_eq_zero.mp (hgd.symm.trans hx_zero)).resolve_left hrt_pos.ne'
  exact Set.mem_iUnion.mpr ⟨t, hη_mem.1, hu0⟩

private lemma analyticOnNhd_deriv_sqrtLoss : AnalyticOnNhd ℝ (deriv sqrtLoss) univ := by
  rw [funext deriv_sqrtLoss]
  have hden : AnalyticOnNhd ℝ (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) univ := by
    intro s _
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ 1 + t ^ 2) s :=
      analyticAt_const.add (analyticAt_id.pow 2)
    exact (analyticAt_real_sqrt (by positivity)).comp h1
  exact analyticOnNhd_id.div hden fun s _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma hasDerivAt_deriv_sqrtLoss_zero : HasDerivAt (deriv sqrtLoss) 1 0 := by
  rw [funext deriv_sqrtLoss]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 0 := by
    have hi : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
    simpa using hi.sqrt (by norm_num)
  exact ((hasDerivAt_id (0 : ℝ)).fun_div h1 (by norm_num)).congr_deriv (by norm_num)

/-- Existence of arbitrarily small non-hitting step sizes `η ∈ (0, η₀]` for `sqrtLoss`
initialized at `√(3 / η) * (3 / 4, 5 / 4)`. -/
theorem sqrtLoss_non_hitting_exists :
    ∀ {η₀ : ℝ}, 0 < η₀ →
      ∃ η ∈ Ioc (0 : ℝ) η₀,
        let x₀ := Real.sqrt (3 / η) * (3 / 4)
        let y₀ := Real.sqrt (3 / η) * (5 / 4)
        ∀ t : ℕ, gdX sqrtLoss η x₀ y₀ t ≠ 0 :=
  analytic_loss_non_hitting_exists analyticOnNhd_deriv_sqrtLoss
    (deriv_zero_eq_zero (ℓ := sqrtLoss)) hasDerivAt_deriv_sqrtLoss_zero

/-- Joint intended-domain witness for `singleNeuron_eos` and `singleNeuron_eos_of_lipschitz_deriv`
on `sqrtLoss` (`β = 2`, rate `O(η)`). -/
theorem sqrtLoss_eos_witness :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ y_inf > 0,
      let x₀ := Real.sqrt ((2 + 1) / η) * (3 / 4)
      let y₀ := Real.sqrt ((2 + 1) / η) * (5 / 4)
      (∀ t : ℕ, gdX sqrtLoss η x₀ y₀ t ≠ 0) ∧
      Tendsto (gdX sqrtLoss η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY sqrtLoss η x₀ y₀) atTop (𝓝 y_inf) ∧
      ((isSymmetric_hessian_singleNeuronObj (ℓ := sqrtLoss) (z := !₂[0, y_inf])
        (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := sqrtLoss))).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
      2 / η - C * η ^ eosRateExponent (2 : ℝ) ≤ y_inf ^ 2 ∧
      y_inf ^ 2 ≤ 2 / η :=
  eos_witness_of_non_hitting
    (singleNeuron_eos_of_lipschitz_deriv (ℓ := sqrtLoss)
      lipschitzWith_deriv_sqrtLoss hasOriginRate_sqrtLoss
      (xTil := 3 / 4) (yTil := 5 / 4) (δ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun hη₀ ↦ sqrtLoss_non_hitting_exists hη₀)

private lemma analyticOnNhd_deriv_rescaledSymLogisticLoss :
    AnalyticOnNhd ℝ (deriv rescaledSymLogisticLoss) univ := by
  rw [funext deriv_rescaledSymLogisticLoss_eq_exp]
  have hexp2 : AnalyticOnNhd ℝ (fun s : ℝ ↦ Real.exp (2 * s)) univ := fun s _ ↦
    analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  exact (hexp2.sub analyticOnNhd_const).div (hexp2.add analyticOnNhd_const)
    fun s _ ↦ by positivity

private lemma hasDerivAt_deriv_rescaledSymLogisticLoss_zero :
    HasDerivAt (deriv rescaledSymLogisticLoss) 1 0 := by
  rw [funext deriv_rescaledSymLogisticLoss_eq_exp]
  have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) 2 0 := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    exact hmul.exp.congr_deriv (by norm_num)
  exact ((hexp2.sub_const 1).fun_div (hexp2.add_const 1) (by norm_num)).congr_deriv (by norm_num)

/-- Existence of arbitrarily small non-hitting step sizes `η ∈ (0, η₀]` for
`rescaledSymLogisticLoss` initialized at `√(3 / η) * (3 / 4, 5 / 4)`. -/
theorem rescaledSymLogisticLoss_non_hitting_exists :
    ∀ {η₀ : ℝ}, 0 < η₀ →
      ∃ η ∈ Ioc (0 : ℝ) η₀,
        let x₀ := Real.sqrt (3 / η) * (3 / 4)
        let y₀ := Real.sqrt (3 / η) * (5 / 4)
        ∀ t : ℕ, gdX rescaledSymLogisticLoss η x₀ y₀ t ≠ 0 :=
  analytic_loss_non_hitting_exists analyticOnNhd_deriv_rescaledSymLogisticLoss
    (deriv_zero_eq_zero (ℓ := rescaledSymLogisticLoss))
    hasDerivAt_deriv_rescaledSymLogisticLoss_zero

/-- Joint intended-domain witness for `singleNeuron_eos` and `singleNeuron_eos_of_lipschitz_deriv`
on `rescaledSymLogisticLoss` (`β = 2`, rate `O(η)`). -/
theorem rescaledSymLogisticLoss_eos_witness :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ y_inf > 0,
      let x₀ := Real.sqrt ((2 + 1) / η) * (3 / 4)
      let y₀ := Real.sqrt ((2 + 1) / η) * (5 / 4)
      (∀ t : ℕ, gdX rescaledSymLogisticLoss η x₀ y₀ t ≠ 0) ∧
      Tendsto (gdX rescaledSymLogisticLoss η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY rescaledSymLogisticLoss η x₀ y₀) atTop (𝓝 y_inf) ∧
      ((isSymmetric_hessian_singleNeuronObj (ℓ := rescaledSymLogisticLoss) (z := !₂[0, y_inf])
        (by
          simpa using
            IsSingleNeuronLoss.contDiffAt_zero (ℓ := rescaledSymLogisticLoss))).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
      2 / η - C * η ^ eosRateExponent (2 : ℝ) ≤ y_inf ^ 2 ∧
      y_inf ^ 2 ≤ 2 / η :=
  eos_witness_of_non_hitting
    (singleNeuron_eos_of_lipschitz_deriv (ℓ := rescaledSymLogisticLoss)
      lipschitzWith_deriv_rescaledSymLogisticLoss hasOriginRate_rescaledSymLogisticLoss
      (xTil := 3 / 4) (yTil := 5 / 4) (δ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun hη₀ ↦ rescaledSymLogisticLoss_non_hitting_exists hη₀)

end AnalyticLosses

/-! ### Gradient Flow, Quasi-Static, Warm-up, and Bouncing-Phase Witnesses -/

section QuasiStaticAndGFWitnesses

private lemma analyticOnNhd_sqrtLoss_fixedEta (η y₀ : ℝ) (t : ℕ) :
    AnalyticOnNhd ℝ (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ t) univ ∧
      AnalyticOnNhd ℝ (fun x₀ ↦ gdY sqrtLoss η x₀ y₀ t) univ := by
  induction t with
  | zero =>
    simpa only [gdX_zero, gdY_zero] using ⟨analyticOnNhd_id, analyticOnNhd_const⟩
  | succ t ih =>
    have hprod : AnalyticOnNhd ℝ
        (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t) univ := ih.1.mul ih.2
    have hder : AnalyticOnNhd ℝ
        (fun x₀ ↦ deriv sqrtLoss (gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t)) univ :=
      analyticOnNhd_deriv_sqrtLoss.comp hprod fun _ _ ↦ mem_univ _
    have hηd : AnalyticOnNhd ℝ
        (fun x₀ ↦ η * deriv sqrtLoss (gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t)) univ :=
      analyticOnNhd_const.mul hder
    refine ⟨?_, ?_⟩
    · simpa [gdX_succ, gdStepX_def] using ih.1.fun_sub (hηd.mul ih.2)
    · simpa [gdY_succ, gdStepY_def] using ih.2.fun_sub (hηd.mul ih.1)

private lemma gd_sqrtLoss_zero_and_deriv (η y₀ : ℝ) (t : ℕ) :
    gdX sqrtLoss η 0 y₀ t = 0 ∧ gdY sqrtLoss η 0 y₀ t = y₀ ∧
      HasDerivAt (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ t) ((1 - η * y₀ ^ 2) ^ t) 0 ∧
      HasDerivAt (fun x₀ ↦ gdY sqrtLoss η x₀ y₀ t) 0 0 := by
  induction t with
  | zero =>
    simpa [gdX_zero, gdY_zero] using ⟨hasDerivAt_id (0 : ℝ), hasDerivAt_const (0 : ℝ) y₀⟩
  | succ t ih =>
    obtain ⟨hx0, hy0, hdx, hdy⟩ := ih
    have hprod : HasDerivAt (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t)
        ((1 - η * y₀ ^ 2) ^ t * y₀) 0 := by
      simpa [hx0, hy0] using hdx.fun_mul hdy
    have hder : HasDerivAt
        (fun x₀ ↦ deriv sqrtLoss (gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t))
        ((1 - η * y₀ ^ 2) ^ t * y₀) 0 := by
      have h0 : gdX sqrtLoss η 0 y₀ t * gdY sqrtLoss η 0 y₀ t = 0 := by simp [hx0]
      have hd0 : HasDerivAt (deriv sqrtLoss) 1 (gdX sqrtLoss η 0 y₀ t * gdY sqrtLoss η 0 y₀ t) := by
        rw [h0]
        exact hasDerivAt_deriv_sqrtLoss_zero
      exact (hd0.comp 0 hprod).congr_deriv (one_mul _)
    have hstepX : gdX sqrtLoss η 0 y₀ (t + 1) = 0 := by
      simp [gdX_succ, gdStepX_def, hx0, deriv_sqrtLoss]
    have hstepY : gdY sqrtLoss η 0 y₀ (t + 1) = y₀ := by
      simp [gdY_succ, gdStepY_def, hx0, hy0, deriv_sqrtLoss]
    have hdx' : HasDerivAt (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ (t + 1))
        ((1 - η * y₀ ^ 2) ^ (t + 1)) 0 := by
      have hsub := hdx.fun_sub ((hder.const_mul η).fun_mul hdy)
      have h0d : deriv sqrtLoss (gdX sqrtLoss η 0 y₀ t * gdY sqrtLoss η 0 y₀ t) = 0 := by
        simp [hx0, deriv_sqrtLoss]
      simp_rw [gdX_succ, gdStepX_def]
      refine hsub.congr_deriv ?_
      rw [h0d, hy0, pow_succ]
      ring
    have hdy' : HasDerivAt (fun x₀ ↦ gdY sqrtLoss η x₀ y₀ (t + 1)) 0 0 := by
      have hsub := hdy.fun_sub ((hder.const_mul η).fun_mul hdx)
      have h0d : deriv sqrtLoss (gdX sqrtLoss η 0 y₀ t * gdY sqrtLoss η 0 y₀ t) = 0 := by
        simp [hx0, deriv_sqrtLoss]
      simp_rw [gdY_succ, gdStepY_def]
      refine hsub.congr_deriv ?_
      rw [h0d, hx0]
      ring
    exact ⟨hstepX, hstepY, hdx', hdy'⟩

private lemma sqrtLoss_non_hitting_Icc_exists {η y₀ a b : ℝ} (hη : 0 < η) (h2 : 2 / η < y₀ ^ 2)
    (hab : a < b) : ∃ x₀ ∈ Icc a b, ∀ t : ℕ, gdX sqrtLoss η x₀ y₀ t ≠ 0 := by
  have h1 : 1 - η * y₀ ^ 2 ≠ 0 := by linarith [(div_lt_iff₀ hη).mp h2]
  let bad : Set ℝ := ⋃ t : ℕ, {x₀ : ℝ | gdX sqrtLoss η x₀ y₀ t = 0}
  have hbad : bad.Countable := Set.countable_iUnion fun t ↦ by
    obtain ⟨hx0, _, hdx, _⟩ := gd_sqrtLoss_zero_and_deriv η y₀ t
    have hderiv_ne : deriv (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ t) 0 ≠ 0 := by
      rw [hdx.deriv]
      exact pow_ne_zero t h1
    have hc_ne : ∃ c : ℝ, gdX sqrtLoss η c y₀ t ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcon : (fun x₀ ↦ gdX sqrtLoss η x₀ y₀ t) = 0 := funext hall
      rw [hcon] at hderiv_ne
      simp at hderiv_ne
    obtain ⟨c, hc⟩ := hc_ne
    exact countable_zeros_analyticOnNhd_univ (analyticOnNhd_sqrtLoss_fixedEta η y₀ t).1 hc
  obtain ⟨x₀, hx₀_mem, hx₀_not⟩ := exists_mem_Icc_notMem_of_countable hab hbad
  exact ⟨x₀, hx₀_mem, fun t ht ↦ hx₀_not (Set.mem_iUnion.mpr ⟨t, ht⟩)⟩

/-- Joint non-vacuity witness for `singleNeuron_gf_regime` and `singleNeuron_gf_convergence_rate`
on `sqrtLoss` with `(xTil, yTil, δ, ε) = (3 / 4, 5 / 4, 1, 1 / 2)`. -/
theorem sqrtLoss_gf_witness :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ y_inf > 0, ∃ t₀ : ℕ, ∃ C_rate > 0, ∃ C₂ > 0,
      let x₀ := Real.sqrt ((2 - 1) / η) * (3 / 4)
      let y₀ := Real.sqrt ((2 - 1) / η) * (5 / 4)
      Tendsto (gdX sqrtLoss η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY sqrtLoss η x₀ y₀) atTop (𝓝 y_inf) ∧
      y_inf ^ 2 ≤ (2 - 1) / η + 1 ∧
      (∀ k : ℕ, C_rate * Real.log (2 / (1 / 2)) ≤ (k : ℝ) →
        |gdX sqrtLoss η x₀ y₀ (t₀ + k)| ≤ C₂ * Real.sqrt ((1 / 2) * η / (2 - 1)) ∧
        sqrtLoss (gdX sqrtLoss η x₀ y₀ (t₀ + k) * gdY sqrtLoss η x₀ y₀ (t₀ + k)) - sqrtLoss 0 ≤
          1 / 2) := by
  obtain ⟨c₀, hc₀, _, _, _, _, C₃, _, hgf⟩ :=
    singleNeuron_gf_regime (ℓ := sqrtLoss) hasOriginRate_sqrtLoss
      (xTil := 3 / 4) (yTil := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c₁, hc₁, _, _, C₂, hC₂, C_rate, hC_rate, hrate⟩ :=
    singleNeuron_gf_convergence_rate (ℓ := sqrtLoss) hasOriginRate_sqrtLoss
      (xTil := 3 / 4) (yTil := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  set η : ℝ := min (min (1 / 2) (1 / (C₃ + 1))) (min c₀ c₁)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hmin1 : min (Real.sqrt (1 : ℝ)) (2 - 1) = 1 := by norm_num
  have hη_gf : η ≤ c₀ * min (Real.sqrt (1 : ℝ)) (2 - 1) := by
    rw [hmin1, mul_one]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη_rate : η ≤ c₁ * min (Real.sqrt (1 : ℝ)) (2 - 1) := by
    rw [hmin1, mul_one]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y_inf, hy_inf_pos, htx, hty, _, _, hy_ub⟩ :=
    hgf (δ := 1) (η := η) (by norm_num) (by norm_num) hη_pos hη_gf
  obtain ⟨t₀, _, hk⟩ := hrate (δ := 1) (η := η) (ε := 1 / 2) (by norm_num) (by norm_num)
    hη_pos hη_rate (by norm_num) (by norm_num)
  have hC₃η : C₃ * (η / (2 - 1)) ≤ 1 := by
    have h1 : η ≤ 1 / (C₃ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 0 ≤ C₃ := (le_of_lt (by positivity) : 0 ≤ C₃)
    have hC3_pos : 0 < C₃ + 1 := by positivity
    rw [show (2 - 1 : ℝ) = 1 by norm_num, div_one]
    have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hC3_pos).mp h1) hη_pos.le
    nlinarith [hη_pos, h2]
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, y_inf, hy_inf_pos, t₀, C_rate, hC_rate, C₂, hC₂, htx, hty,
    by linarith, fun k hk_ge ↦
      hk k (by simpa [show min (1 : ℝ) (2 - 1) = 1 by norm_num] using hk_ge)⟩

/-- Joint intended-domain witness for `singleNeuron_quasi_static`, `bouncing_phase_upper_bound`, and
`bouncing_phase_lower_bound` on an actual bouncing-phase trajectory of `sqrtLoss` (`β = 2`). -/
theorem sqrtLoss_quasi_static_and_bouncing_witness :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ x₀ y₀ : ℝ, ∃ N : ℕ,
      1 ≤ N ∧ |x₀| < y₀ ∧
      ∃ c C K B_lo B_up : ℝ,
        0 < c ∧ c ≤ C ∧ 0 < K ∧ 0 < B_lo ∧ 0 < B_up ∧
        (∀ t : ℕ, t < N →
          K * η ^ ((2 : ℝ) / (2 - 1)) ≤ gdDelta sqrtLoss η x₀ y₀ t ∧
          c * gdDelta sqrtLoss η x₀ y₀ t ^ ((1 : ℝ) / 2) ≤
            |gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t| ∧
          |gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t| ≤
            C * gdDelta sqrtLoss η x₀ y₀ t ^ ((1 : ℝ) / 2)) ∧
        gdDelta sqrtLoss η x₀ y₀ N < K * η ^ ((2 : ℝ) / (2 - 1)) ∧
        B_lo * bouncingPhaseScale 2 η ≤ (N : ℝ) ∧
        (N : ℝ) ≤ B_up * bouncingPhaseScale 2 η := by
  classical
  obtain ⟨δ_qs, hδ_qs, K, hK, c, hc, C_raw, hC_raw, η_qs, hη_qs, hqs⟩ :=
    singleNeuron_quasi_static hasOriginRate_sqrtLoss hasLowerOriginRate_sqrtLoss
      (c_init := 1 / 2) (C_init := 1) (by norm_num) (by norm_num)
  set C : ℝ := max c C_raw
  have hC_pos : 0 < C := lt_of_lt_of_le hc (le_max_left _ _)
  have hc_le_C : c ≤ C := le_max_left _ _
  have hCraw_le_C : C_raw ≤ C := le_max_right _ _
  obtain ⟨δ_up, hδ_up, B_up, hB_up, η_up, hη_up, hup⟩ :=
    bouncing_phase_upper_bound hasOriginRate_sqrtLoss hc hc_le_C hK
  obtain ⟨δ_lo_hi, hδ_lo_hi, hlo_gen⟩ :=
    bouncing_phase_lower_bound hasOriginRate_sqrtLoss hC_pos hK
  set δ₀ : ℝ := min 1 (min δ_qs (min δ_up δ_lo_hi))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (lt_min hδ_qs (lt_min hδ_up hδ_lo_hi))
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_qs : δ₀ ≤ δ_qs := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_up : δ₀ ≤ δ_up := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀_lo : δ₀ ≤ δ_lo_hi :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B_lo, hB_lo, η_lo, hη_lo, hlo⟩ := hlo_gen hδ₀_pos hδ₀_lo
  set η : ℝ := min η_qs (min η_up (min η_lo (Real.sqrt (δ₀ / (2 * K)))))
  have hη_pos : 0 < η := by
    have h1 := hη_qs.1; have h2 := hη_up.1; have h3 := hη_lo.1
    dsimp [η]; positivity
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt hη_qs.2
  have hη_qs_le : η ≤ η_qs := min_le_left _ _
  have hη_up_le : η ≤ η_up := (min_le_right _ _).trans (min_le_left _ _)
  have hη_lo_le : η ≤ η_lo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKη_le : K * η ^ 2 ≤ δ₀ / 2 := by
    have hrt := pow_le_pow_left₀ hη_pos.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) 2
    rw [Real.sq_sqrt (by positivity)] at hrt
    have hmul := mul_le_mul_of_nonneg_left hrt hK.le
    exact hmul.trans_eq (by field_simp [hK.ne'])
  have hexp2 : ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  have hKη_rpow : K * η ^ ((2 : ℝ) / (2 - 1)) ≤ δ₀ / 2 := by
    rwa [hexp2, Real.rpow_two]
  set y₀ : ℝ := Real.sqrt ((2 + δ₀) / η)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by positivity)
  have hy₀_sq : y₀ ^ 2 = (2 + δ₀) / η := Real.sq_sqrt (by positivity)
  have hy₀_gt2 : 2 / η < y₀ ^ 2 := by
    rw [hy₀_sq]
    exact div_lt_div_of_pos_right (by linarith) hη_pos
  have hδ_half_le1 : δ₀ ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hδ₀_pos.le hδ₀_le1 (by norm_num)
  have hδ_half_pos : 0 < δ₀ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hδ₀_pos _
  set a : ℝ := (1 / 2 : ℝ) * δ₀ ^ ((1 : ℝ) / 2) / y₀
  set b : ℝ := δ₀ ^ ((1 : ℝ) / 2) / y₀
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hy₀_pos
  obtain ⟨x₀, hx₀_mem, h_nz⟩ := sqrtLoss_non_hitting_Icc_exists hη_pos hy₀_gt2 hab
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos hx₀_mem.1
  have hxy : |x₀| < y₀ := by
    rw [abs_of_pos hx₀_pos]
    have hx₀y₀_le : x₀ * y₀ ≤ δ₀ ^ ((1 : ℝ) / 2) := (mul_le_mul_of_nonneg_right hx₀_mem.2
      hy₀_pos.le).trans_eq (div_mul_cancel₀ _ hy₀_pos.ne')
    have h1 : x₀ * y₀ < y₀ ^ 2 := hx₀y₀_le.trans_lt (hδ_half_le1.trans_lt (by
      have hgt1 : 1 < (2 : ℝ) / η := (one_lt_div hη_pos).mpr (by linarith)
      linarith))
    rw [sq] at h1
    exact lt_of_mul_lt_mul_right h1 hy₀_pos.le
  have hs₀_lb : (1 / 2 : ℝ) * gdDelta sqrtLoss η x₀ y₀ 0 ^ ((1 : ℝ) / 2) ≤
      |gdX sqrtLoss η x₀ y₀ 0 * gdY sqrtLoss η x₀ y₀ 0| := by
    rw [gdX_zero, gdY_zero, gdDelta_def, gdY_zero, hy₀_sq,
      show η * ((2 + δ₀) / η) - 2 = δ₀ by field_simp [hη_pos.ne']; ring,
      abs_of_pos (mul_pos hx₀_pos hy₀_pos)]
    exact (le_of_eq (div_mul_cancel₀ _ hy₀_pos.ne').symm).trans
      (mul_le_mul_of_nonneg_right hx₀_mem.1 hy₀_pos.le)
  have hs₀_ub : |gdX sqrtLoss η x₀ y₀ 0 * gdY sqrtLoss η x₀ y₀ 0| ≤
      (1 : ℝ) * gdDelta sqrtLoss η x₀ y₀ 0 ^ ((1 : ℝ) / 2) := by
    rw [gdX_zero, gdY_zero, gdDelta_def, gdY_zero, hy₀_sq,
      show η * ((2 + δ₀) / η) - 2 = δ₀ by field_simp [hη_pos.ne']; ring,
      one_mul, abs_of_pos (mul_pos hx₀_pos hy₀_pos)]
    exact (mul_le_mul_of_nonneg_right hx₀_mem.2 hy₀_pos.le).trans_eq
      (div_mul_cancel₀ _ hy₀_pos.ne')
  have hδ_zero : gdDelta sqrtLoss η x₀ y₀ 0 = δ₀ := by
    rw [gdDelta_def, gdY_zero, hy₀_sq]
    field_simp [hη_pos.ne']
    ring
  obtain ⟨y_inf, hy_inf_pos, _, hy_tend, hy_ub⟩ :=
    gd_crossing_dichotomy (ℓ := sqrtLoss) hη_pos hη_lt1 hxy h_nz
  have hδ_tend : Tendsto (gdDelta sqrtLoss η x₀ y₀) atTop (𝓝 (η * y_inf ^ 2 - 2)) := by
    have h1 : Tendsto (fun t ↦ η * gdY sqrtLoss η x₀ y₀ t ^ 2 - 2) atTop
        (𝓝 (η * y_inf ^ 2 - 2)) :=
      ((tendsto_const_nhds.mul (hy_tend.pow 2)).sub tendsto_const_nhds)
    rw [funext (gdDelta_def sqrtLoss η x₀ y₀)]
    exact h1
  have hlim_lt : η * y_inf ^ 2 - 2 < K * η ^ ((2 : ℝ) / (2 - 1)) := by
    have hle0 : η * y_inf ^ 2 - 2 ≤ 0 := by linarith [(le_div_iff₀ hη_pos).mp hy_ub]
    exact hle0.trans_lt (by positivity)
  have hex_cross : ∃ n : ℕ, gdDelta sqrtLoss η x₀ y₀ n < K * η ^ ((2 : ℝ) / (2 - 1)) :=
    (hδ_tend.eventually (Iio_mem_nhds hlim_lt)).exists
  set N : ℕ := Nat.find hex_cross
  have hN_spec : gdDelta sqrtLoss η x₀ y₀ N < K * η ^ ((2 : ℝ) / (2 - 1)) := Nat.find_spec hex_cross
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦ by
    have hlt := h0 ▸ hN_spec
    rw [hδ_zero, show ((2 : ℝ) / (2 - 1)) = 2 by norm_num, Real.rpow_two] at hlt
    linarith [hKη_le, hlt, hδ₀_pos]
  have hanti : Antitone (gdDelta sqrtLoss η x₀ y₀) := gdDelta_antitone hη_pos hη_lt1 hxy
  have hwin : ∀ t : ℕ, t < N →
      K * η ^ ((2 : ℝ) / (2 - 1)) ≤ gdDelta sqrtLoss η x₀ y₀ t ∧
      c * gdDelta sqrtLoss η x₀ y₀ t ^ ((1 : ℝ) / 2) ≤
        |gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t| ∧
      |gdX sqrtLoss η x₀ y₀ t * gdY sqrtLoss η x₀ y₀ t| ≤
        C * gdDelta sqrtLoss η x₀ y₀ t ^ ((1 : ℝ) / 2) := fun t ht ↦ by
    have hK_t : K * η ^ ((2 : ℝ) / (2 - 1)) ≤ gdDelta sqrtLoss η x₀ y₀ t :=
      not_lt.mp (Nat.find_min hex_cross ht)
    have hqs_t := hqs hη_pos hη_qs_le hxy (hδ_zero.le.trans hδ₀_qs) hs₀_lb hs₀_ub t
      (Nat.zero_le t) hK_t
    have hδ_pos_t : 0 ≤ gdDelta sqrtLoss η x₀ y₀ t :=
      (by positivity : 0 ≤ K * η ^ ((2 : ℝ) / (2 - 1))).trans hK_t
    refine ⟨hK_t, hqs_t.1, hqs_t.2.trans
      (mul_le_mul_of_nonneg_right hCraw_le_C (Real.rpow_nonneg hδ_pos_t _))⟩
  have h_up := hup (η := η) (x₀ := x₀) (y₀ := y₀) (t₀ := 0) (N := N) hη_pos hη_up_le hxy
    fun t _ ht ↦
      let ht' : t < N := by omega
      ⟨(hwin t ht').1, (hanti (Nat.zero_le t)).trans (hδ_zero.le.trans hδ₀_up),
        (hwin t ht').2.1, (hwin t ht').2.2⟩
  have h_lo := hlo (η := η) (x₀ := x₀) (y₀ := y₀) (t₀ := 0) (N := N) hη_pos hη_lo_le hxy
    (by linarith [hδ_zero]) (by linarith [hδ_zero, hδ₀_lo]) (by simpa using hN_spec)
    fun t _ ht _ ↦ (hwin t (by omega)).2.2
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, x₀, y₀, N, hN_pos, hxy, c, C, K, B_lo, B_up, hc, hc_le_C,
    hK, hB_lo, hB_up, hwin, hN_spec, h_lo, h_up⟩

private lemma warmup_witness_of_loss {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ))
    (hlow : HasLowerOriginRate ℓ b) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ x₀ y₀ : ℝ, ∃ c C C_w δ_lo : ℝ, ∃ t' : ℕ,
      |x₀| < y₀ ∧ 0 < δ_lo ∧ 0 < c ∧ 0 < C ∧ 0 < C_w ∧ 1 ≤ t' ∧
      (t' : ℝ) ≤ C_w * (1 + max 0 (Real.log (1 / |gdX ℓ η x₀ y₀ 0 * gdY ℓ η x₀ y₀ 0|))) ∧
      δ_lo / 2 ≤ gdDelta ℓ η x₀ y₀ t' ∧
      (∀ j < t',
        (1 + δ_lo / 8) * |gdX ℓ η x₀ y₀ j * gdY ℓ η x₀ y₀ j| ≤
          |gdX ℓ η x₀ y₀ (j + 1) * gdY ℓ η x₀ y₀ (j + 1)|) ∧
      c * gdDelta ℓ η x₀ y₀ t' ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t' * gdY ℓ η x₀ y₀ t'| := by
  have hb1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  have hb0 : 0 < b := one_pos.trans hb1
  have hb_sub : 0 < b - 1 := sub_pos.mpr hb1
  obtain ⟨δ_max, hδ_max, hwarm⟩ :=
    quasi_static_warmup_bound (ℓ := ℓ) hb hlow (C_init := 1) zero_lt_one
  set δ_lo : ℝ := min δ_max 1
  have hδ_lo_pos : 0 < δ_lo := lt_min hδ_max zero_lt_one
  obtain ⟨K, hK, c, hc, C, hC, C_w, hC_w, η₀, hη₀, hrun⟩ :=
    hwarm hδ_lo_pos (min_le_left _ _)
  have hδ_pow_pos : 0 < δ_lo ^ (1 / b) := Real.rpow_pos_of_pos hδ_lo_pos _
  set s₀ : ℝ := min (c * δ_lo ^ (1 / b) / 2) (δ_lo ^ (1 / b) / 2)
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hs₀_le_one : s₀ ≤ 1 := by
    have h1 : δ_lo ^ (1 / b) ≤ 1 :=
      Real.rpow_le_one hδ_lo_pos.le (min_le_right _ _) (div_nonneg zero_le_one hb0.le)
    exact (min_le_right _ _).trans (by linarith)
  set η_k : ℝ := (δ_lo / (2 * K)) ^ ((b - 1) / b)
  set η : ℝ := min η₀ η_k
  have hη_pos : 0 < η := lt_min hη₀.1 (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt hη₀.2
  have hKη_le : K * η ^ (b / (b - 1)) ≤ δ_lo / 2 := by
    have h1 := Real.rpow_le_rpow hη_pos.le (min_le_right _ _)
      (div_nonneg hb0.le hb_sub.le)
    have h2 : η_k ^ (b / (b - 1)) = δ_lo / (2 * K) := by
      dsimp [η_k]
      rw [← Real.rpow_mul (by positivity),
        show ((b - 1) / b) * (b / (b - 1)) = 1 by field_simp [hb0.ne', hb_sub.ne'],
        Real.rpow_one]
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_left h1 hK.le).trans_eq (by field_simp [hK.ne'])
  set y₀ : ℝ := Real.sqrt ((2 + δ_lo) / η)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by positivity)
  have hy₀_sq : y₀ ^ 2 = (2 + δ_lo) / η := Real.sq_sqrt (by positivity)
  set x₀ : ℝ := s₀ / y₀
  have hx₀_pos : 0 < x₀ := div_pos hs₀_pos hy₀_pos
  have hxy : |x₀| < y₀ := by
    rw [abs_of_pos hx₀_pos, div_lt_iff₀ hy₀_pos, ← sq, hy₀_sq]
    have hgt1 : 1 < (2 + δ_lo) / η := (one_lt_div hη_pos).mpr (by linarith)
    linarith [hs₀_le_one]
  have hs₀_eq : gdX ℓ η x₀ y₀ 0 * gdY ℓ η x₀ y₀ 0 = s₀ := by
    rw [gdX_zero, gdY_zero]; exact div_mul_cancel₀ s₀ hy₀_pos.ne'
  have hδ₀_eq : gdDelta ℓ η x₀ y₀ 0 = δ_lo := by
    rw [gdDelta_def, gdY_zero, hy₀_sq]; field_simp [hη_pos.ne']; ring
  have hs₀_lt_c : s₀ < c * δ_lo ^ (1 / b) :=
    (min_le_left _ _).trans_lt (half_lt_self (by positivity))
  have hs₀_ub : |gdX ℓ η x₀ y₀ 0 * gdY ℓ η x₀ y₀ 0| ≤
      (1 : ℝ) * gdDelta ℓ η x₀ y₀ 0 ^ (1 / b) := by
    rw [hs₀_eq, hδ₀_eq, abs_of_pos hs₀_pos, one_mul]
    exact (min_le_right _ _).trans (half_le_self hδ_pow_pos.le)
  obtain ⟨t', ht'_ub, hδ_t', hgrow, hqs⟩ := hrun (t₀ := 0) hη_pos (min_le_left _ _) hxy
    hδ₀_eq.ge (hδ₀_eq.le.trans (min_le_left _ _))
    (by rw [hs₀_eq, abs_of_pos hs₀_pos]; exact hs₀_pos) hs₀_ub
  rw [Nat.zero_add] at hδ_t' hqs
  have hqs_t' := (hqs t' le_rfl (hKη_le.trans hδ_t')).1
  have ht'_pos : 1 ≤ t' := Nat.pos_of_ne_zero fun h0 ↦ by
    have h1 := hqs_t'
    rw [h0, hδ₀_eq, hs₀_eq, abs_of_pos hs₀_pos] at h1
    linarith
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, x₀, y₀, c, C, C_w, δ_lo, t', hxy, hδ_lo_pos, hc, hC, hC_w,
    ht'_pos, ht'_ub, hδ_t', fun j hj ↦ by simpa [Nat.zero_add] using (hgrow j hj).2, hqs_t'⟩

/-- Intended-domain witness for `quasi_static_warmup_bound` on `sqrtLoss` (`β = 2`). -/
theorem sqrtLoss_warmup_witness :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ x₀ y₀ : ℝ, ∃ c C C_w δ_lo : ℝ, ∃ t' : ℕ,
      |x₀| < y₀ ∧ 0 < δ_lo ∧ 0 < c ∧ 0 < C ∧ 0 < C_w ∧ 1 ≤ t' ∧
      (t' : ℝ) ≤ C_w * (1 + max 0 (Real.log (1 / |gdX sqrtLoss η x₀ y₀ 0 *
        gdY sqrtLoss η x₀ y₀ 0|))) ∧
      δ_lo / 2 ≤ gdDelta sqrtLoss η x₀ y₀ t' ∧
      (∀ j < t',
        (1 + δ_lo / 8) * |gdX sqrtLoss η x₀ y₀ j * gdY sqrtLoss η x₀ y₀ j| ≤
          |gdX sqrtLoss η x₀ y₀ (j + 1) * gdY sqrtLoss η x₀ y₀ (j + 1)|) ∧
      c * gdDelta sqrtLoss η x₀ y₀ t' ^ ((1 : ℝ) / 2) ≤
        |gdX sqrtLoss η x₀ y₀ t' * gdY sqrtLoss η x₀ y₀ t'| :=
  warmup_witness_of_loss hasOriginRate_sqrtLoss hasLowerOriginRate_sqrtLoss

/-- Intended-domain witness for `quasi_static_warmup_bound` in the `1 < β < 2` regime using
`higherOrderLoss (3 / 2)`. -/
theorem higherOrderLoss_three_halves_warmup_witness :
    let ℓ := higherOrderLoss (3 / 2)
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ x₀ y₀ : ℝ, ∃ c C C_w δ_lo : ℝ, ∃ t' : ℕ,
      |x₀| < y₀ ∧ 0 < δ_lo ∧ 0 < c ∧ 0 < C ∧ 0 < C_w ∧ 1 ≤ t' ∧
      (t' : ℝ) ≤ C_w * (1 + max 0 (Real.log (1 / |gdX ℓ η x₀ y₀ 0 * gdY ℓ η x₀ y₀ 0|))) ∧
      δ_lo / 2 ≤ gdDelta ℓ η x₀ y₀ t' ∧
      (∀ j < t',
        (1 + δ_lo / 8) * |gdX ℓ η x₀ y₀ j * gdY ℓ η x₀ y₀ j| ≤
          |gdX ℓ η x₀ y₀ (j + 1) * gdY ℓ η x₀ y₀ (j + 1)|) ∧
      c * gdDelta ℓ η x₀ y₀ t' ^ ((1 : ℝ) / (3 / 2)) ≤
        |gdX ℓ η x₀ y₀ t' * gdY ℓ η x₀ y₀ t'| := by
  intro ℓ
  have : IsSingleNeuronLoss ℓ := isSingleNeuronLoss_higherOrderLoss (by norm_num)
  exact warmup_witness_of_loss (hasOriginRate_higherOrderLoss (by norm_num))
    (hasLowerOriginRate_higherOrderLoss (by norm_num))

end QuasiStaticAndGFWitnesses

end Papers.arxiv_2212_07469

end
end
