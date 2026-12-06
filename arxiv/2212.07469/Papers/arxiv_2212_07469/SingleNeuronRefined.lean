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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2212_07469.LossExamples
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.SingleNeuronBasic
public import Papers.arxiv_2212_07469.SingleNeuronPhase3

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2212_07469.SingleNeuronCrossing

/-!
# Single-Neuron Linear Network: Refined Phase 3 Convergence and Crossing-Term Notes

Formalization under standard Lean axioms of Proposition 2 (`main_neurips.tex`,
`arXiv:2212.07469v1`, Section C.2, lines 1260–1316) for $b > 1$ and Formalization Note 4:
`counterexample_phase3_without_prejump`, `counterexample_phase3_refined_lt_two_without_prejump`,
`counterexample_phase3_refined_beta2_log_neg`, `singleNeuron_phase3_refined`, and
`singleNeuron_phase3_refined_of_lipschitz_deriv`.
-/

public section
noncomputable section
open Filter Real Set
open scoped Topology Papers.arxiv_2212_07469
namespace Papers.arxiv_2212_07469

private lemma gdX_eq_zero_from {ℓ : ℝ → ℝ} {η x₀ y₀ : ℝ} {t₀ : ℕ}
    (h0 : deriv ℓ 0 = 0) (hx₀ : gdX ℓ η x₀ y₀ t₀ = 0) :
    Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 (gdY ℓ η x₀ y₀ t₀)) := by
  have hrec : ∀ k, gdX ℓ η x₀ y₀ (t₀ + k) = 0 ∧ gdY ℓ η x₀ y₀ (t₀ + k) = gdY ℓ η x₀ y₀ t₀ :=
    fun k ↦ by induction k with | zero => exact ⟨hx₀, rfl⟩ | succ k ih =>
      rw [← Nat.add_assoc, gdX_succ, gdY_succ, gdStepX_def, gdStepY_def, ih.1, ih.2]; simp [h0]
  refine ⟨?_, ?_⟩ <;> exact tendsto_const_nhds.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; simp [hrec k])

/-- Counterexample to Proposition 1 and $\beta = 2$ Proposition 2
without $-2\eta s_{t_{\mathrm{cr}}-1}^2$: `sqrtLoss` with $\eta = 1/10$, $x_0 = \sqrt{3\eta/2}$,
$y_0 = \sqrt{2/\eta}$ hits $x_1 = 0, s_1 = 0$ and $y_1^2 < 2/\eta$. -/
theorem counterexample_phase3_without_prejump :
    let η : ℝ := 1 / 10
    let x₀ : ℝ := Real.sqrt (3 * η / 2)
    let y₀ : ℝ := Real.sqrt (2 / η)
    let x := gdX sqrtLoss η x₀ y₀
    let y := gdY sqrtLoss η x₀ y₀
    let s := fun t : ℕ ↦ x t * y t
    0 < η ∧ η < 1 ∧ |x₀| < y₀ ∧
    2 / η ≤ y 0 ^ 2 ∧ y 1 ^ 2 < 2 / η ∧
    |s 0| ≤ 2 ∧ s 1 = 0 ∧
    0 < y 1 ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 (y 1)) ∧
    y 1 = Real.sqrt (2 / η) * (1 - 3 * η ^ 2 / 4) ∧
    (¬ ∃ C : ℝ, 2 / η - C * |s 1| ≤ y 1 ^ 2) ∧
    (¬ ∃ C₁ C₂ : ℝ,
      2 / η - C₁ * (η * |s 1| ^ 2) - C₂ * (η * Real.log (|s 1| / η)) ≤ y 1 ^ 2) ∧
    (¬ ∃ C₁ C₂ : ℝ,
      2 / η - C₁ * (η * |s 1| ^ 2) - C₂ * (η * max 0 (Real.log (|s 1| / η))) ≤ y 1 ^ 2) := by
  dsimp only; set η : ℝ := 1 / 10; set x₀ : ℝ := Real.sqrt (3 * η / 2)
  set y₀ : ℝ := Real.sqrt (2 / η); set x := gdX sqrtLoss η x₀ y₀
  set y := gdY sqrtLoss η x₀ y₀; set s := fun t ↦ x t * y t
  have hx₀_sq : x₀ ^ 2 = 3 * η / 2 := Real.sq_sqrt (by norm_num [η])
  have hy₀_sq : y₀ ^ 2 = 2 / η := Real.sq_sqrt (by norm_num [η])
  have hs₀_sq : (x₀ * y₀) ^ 2 = 3 := by rw [mul_pow, hx₀_sq, hy₀_sq]; norm_num [η]
  have hder : deriv sqrtLoss (x₀ * y₀) = (x₀ * y₀) / 2 := by
    rw [deriv_sqrtLoss, show 1 + (x₀ * y₀) ^ 2 = 2 ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
  have hx₁ : x 1 = 0 := by
    dsimp [x]; rw [gdX_succ, gdX_zero, gdY_zero, gdStepX_def, hder,
      show x₀ - η * (x₀ * y₀ / 2) * y₀ = x₀ * (1 - η * y₀ ^ 2 / 2) by ring, hy₀_sq]; norm_num [η]
  have hy₁_eq : y 1 = Real.sqrt (2 / η) * (1 - 3 * η ^ 2 / 4) := by
    dsimp [y]; rw [gdY_succ, gdX_zero, gdY_zero, gdStepY_def, hder,
      show y₀ - η * (x₀ * y₀ / 2) * x₀ = y₀ * (1 - η * x₀ ^ 2 / 2) by ring, hx₀_sq]
    dsimp [y₀]; ring
  have hy₁_sq : y 1 ^ 2 < 2 / η := by
    rw [hy₁_eq, mul_pow, Real.sq_sqrt (by norm_num [η])]; norm_num [η]
  have hs₁ : s 1 = 0 := by dsimp [s]; rw [hx₁, zero_mul]
  obtain ⟨hx_tend, hy_tend⟩ := gdX_eq_zero_from deriv_zero_eq_zero hx₁
  refine ⟨by norm_num [η], by norm_num [η], lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [sq_abs, hx₀_sq, hy₀_sq]; norm_num [η]),
    by simp [y, gdY_zero, hy₀_sq], hy₁_sq,
    by simp only [x, y, gdX_zero, gdY_zero]; rw [abs_le]; constructor <;>
      nlinarith [hs₀_sq], hs₁, by rw [hy₁_eq]; positivity, hx_tend, hy_tend, hy₁_eq, ?_, ?_, ?_⟩
  · rintro ⟨C, hC⟩; simp [show x 1 * y 1 = 0 from hs₁] at hC; linarith
  all_goals rintro ⟨C₁, C₂, hC⟩; simp [show x 1 * y 1 = 0 from hs₁] at hC; linarith

/-- Counterexample to $1 < \beta < 2$ Proposition 2 without
$-2\eta s_{t_{\mathrm{cr}}-1}^2$: `higherOrderLoss (3 / 2)` with $\eta = 1/10$,
$x_0 = 2 / \sqrt{2/\eta}$, $y_0 = \sqrt{2/\eta}$ hits $x_1 = 0, s_1 = 0$. -/
theorem counterexample_phase3_refined_lt_two_without_prejump :
    let β : ℝ := 3 / 2
    let ℓ := higherOrderLoss β
    let η : ℝ := 1 / 10
    let x₀ : ℝ := 2 / Real.sqrt (2 / η)
    let y₀ : ℝ := Real.sqrt (2 / η)
    let x := gdX ℓ η x₀ y₀
    let y := gdY ℓ η x₀ y₀
    let s := fun t : ℕ ↦ x t * y t
    IsSingleNeuronLoss ℓ ∧ HasOriginRate ℓ (β : WithTop ℝ) ∧
    (∀ u ≠ 0, deriv ℓ u / u < 1) ∧
    0 < η ∧ η < 1 ∧ |x₀| < y₀ ∧
    2 / η ≤ y 0 ^ 2 ∧ y 1 ^ 2 < 2 / η ∧
    |s 0| = 2 ∧ s 1 = 0 ∧
    0 < y 1 ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 (y 1)) ∧
    y 1 = Real.sqrt (2 / η) * (1 - η ^ 2) ∧
    (¬ ∃ C₁ C₂ : ℝ,
      2 / η - C₁ * (η * |s 1| ^ 2) - C₂ * (η * |s 1| ^ (2 - β)) ≤ y 1 ^ 2) := by
  dsimp only; set β : ℝ := 3 / 2; set ℓ := higherOrderLoss β; set η : ℝ := 1 / 10
  set x₀ : ℝ := 2 / Real.sqrt (2 / η); set y₀ : ℝ := Real.sqrt (2 / η)
  set x := gdX ℓ η x₀ y₀; set y := gdY ℓ η x₀ y₀; set s := fun t ↦ x t * y t
  have hβ : 1 < β := by norm_num [β]
  have hℓ : IsSingleNeuronLoss ℓ := isSingleNeuronLoss_higherOrderLoss hβ
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by norm_num [η])
  have hy₀_sq : y₀ ^ 2 = 2 / η := Real.sq_sqrt (by norm_num [η])
  have hs₀ : s 0 = 2 := by simpa [s, x, y, gdX_zero, gdY_zero] using div_mul_cancel₀ 2 hy₀_pos.ne'
  have hder : deriv ℓ (x₀ * y₀) = 1 := by
    rw [show x₀ * y₀ = 2 by simpa [s, x, y] using hs₀,
      deriv_higherOrderLoss hβ, higherOrderDeriv_def, higherOrderRadius_def]; norm_num [β]
  have hx₀_eq : x₀ = η * y₀ := by
    dsimp [x₀]; rw [div_eq_iff hy₀_pos.ne', mul_assoc, ← sq, hy₀_sq]; norm_num [η]
  have hx₁ : x 1 = 0 := by
    dsimp [x]; rw [gdX_succ, gdX_zero, gdY_zero, gdStepX_def, hder, mul_one, hx₀_eq, sub_self]
  have hy₁_eq : y 1 = Real.sqrt (2 / η) * (1 - η ^ 2) := by
    dsimp [y]; rw [gdY_succ, gdX_zero, gdY_zero, gdStepY_def, hder, mul_one, hx₀_eq]
    dsimp [y₀]; ring
  have hy₁_sq : y 1 ^ 2 < 2 / η := by
    rw [hy₁_eq, mul_pow, Real.sq_sqrt (by norm_num [η])]; norm_num [η]
  have hs₁ : s 1 = 0 := by dsimp [s]; rw [hx₁, zero_mul]
  obtain ⟨hx_tend, hy_tend⟩ := gdX_eq_zero_from (@deriv_zero_eq_zero ℓ hℓ) hx₁
  refine ⟨hℓ, hasOriginRate_higherOrderLoss hβ, fun _ hu ↦ deriv_higherOrderLoss_div_lt_one hβ hu,
    by norm_num [η], by norm_num [η], lt_of_pow_lt_pow_left₀ 2 hy₀_pos.le (by
      rw [sq_abs, div_pow, hy₀_sq]; norm_num [η]), by simp [y, gdY_zero, hy₀_sq], hy₁_sq,
    by change |s 0| = 2; rw [hs₀, abs_of_pos (by norm_num)], hs₁, by rw [hy₁_eq]; positivity,
    hx_tend, hy_tend, hy₁_eq, fun ⟨C₁, C₂, hC⟩ ↦ ?_⟩
  rw [show x 1 * y 1 = 0 from hs₁] at hC; norm_num [β] at hC; linarith

/-- For $\beta = 2$, $\log(|s|/\eta) < 0$ when $0 < |s| < \eta$ (and $< 1$ when $|s| < e\eta$),
so guarding with $\log(\max(e, |s|/\eta))$ is required and matches $\log(|s|/\eta)$ for
$e\eta \le |s|$. Along `sqrtLoss`, small $x_0 > 0$ falsifies the unguarded $\beta = 2$ bound. -/
theorem counterexample_phase3_refined_beta2_log_neg :
    (∀ {η s : ℝ}, 0 < η → 0 < |s| → |s| < η → Real.log (|s| / η) < 0) ∧
    (∀ {η s : ℝ}, 0 < η → 0 < |s| → |s| < Real.exp 1 * η → Real.log (|s| / η) < 1) ∧
    (∀ {η s : ℝ}, 0 < η → Real.exp 1 * η ≤ |s| →
      Real.log (max (Real.exp 1) (|s| / η)) = Real.log (|s| / η)) ∧
    (∀ {η₀ : ℝ}, η₀ ∈ Ioo (0 : ℝ) 1 → ∀ {C₁ C₂ : ℝ}, 0 < C₂ →
      ∃ η x₀ : ℝ, 0 < η ∧ η ≤ η₀ ∧ |x₀| < Real.sqrt (2 / η) ∧
        let y₀ := Real.sqrt (2 / η)
        let s₀ := gdX sqrtLoss η x₀ y₀ 0 * gdY sqrtLoss η x₀ y₀ 0
        let s₁ := gdX sqrtLoss η x₀ y₀ 1 * gdY sqrtLoss η x₀ y₀ 1
        2 / η ≤ gdY sqrtLoss η x₀ y₀ 0 ^ 2 ∧
        gdY sqrtLoss η x₀ y₀ 1 ^ 2 < 2 / η ∧
        |s₀| ≤ 1 ∧ |s₁| ≤ 1 ∧ 0 < |s₁| ∧ |s₁| < η ∧
        ∃ y_inf > 0,
          Tendsto (gdX sqrtLoss η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY sqrtLoss η x₀ y₀) atTop (𝓝 y_inf) ∧
          y_inf ^ 2 < 2 / η - 2 * η * s₀ ^ 2 - C₁ * (η * s₁ ^ 2) -
            C₂ * (η * Real.log (|s₁| / η))) := by
  refine ⟨fun hη hs hlt ↦ Real.log_neg (div_pos hs hη) ((div_lt_one hη).mpr hlt),
    fun hη hs hlt ↦ (Real.log_lt_iff_lt_exp (div_pos hs hη)).mpr ((div_lt_iff₀ hη).mpr hlt),
    fun hη hge ↦ by rw [max_eq_right ((le_div_iff₀ hη).mpr hge)],
    fun {η₀} hη₀ {C₁ C₂} hC₂ ↦ ?_⟩
  set η : ℝ := min η₀ (1 / 10); set y₀ : ℝ := Real.sqrt (2 / η)
  have hη_pos : 0 < η := lt_min hη₀.1 (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hy₀_sq : y₀ ^ 2 = 2 / η := Real.sq_sqrt (by positivity)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by positivity)
  set u : ℝ := min (η / 10) (min (1 / (4 * (2 + |C₁|))) (η * Real.exp (-2 / (C₂ * η))))
  have hu_pos : 0 < u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hu_le_η : u ≤ η / 10 := min_le_left _ _
  set x₀ : ℝ := u / y₀; set x := gdX sqrtLoss η x₀ y₀; set y := gdY sqrtLoss η x₀ y₀
  have hx₀_pos := div_pos hu_pos hy₀_pos; have hx₀y₀ := div_mul_cancel₀ u hy₀_pos.ne'
  have hxy : |x₀| < y₀ := by
    rw [abs_of_pos hx₀_pos, div_lt_iff₀ hy₀_pos, ← sq, hy₀_sq]
    nlinarith [div_mul_cancel₀ 2 hη_pos.ne']
  set rt : ℝ := Real.sqrt (1 + u ^ 2)
  have hrt_gt1 : 1 < rt := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    (by rw [one_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos hu_pos])
  have hrt_lt32 : rt < 3 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg u, min_le_right η₀ (1 / 10)])
  have hy2 : η * y₀ ^ 2 = 2 := by rw [hy₀_sq]; field_simp [hη_pos.ne']
  have hx₁_eq : x 1 = x₀ * (1 - 2 / rt) := by
    dsimp [x]; rw [gdX_succ, gdX_zero, gdY_zero, gdStepX_def, hx₀y₀, deriv_sqrtLoss,
      show η * (u / rt) * y₀ = x₀ * (2 / rt) by dsimp [x₀]; rw [← hy2]; field_simp [hy₀_pos.ne']]
    ring
  have hdiv_rt : 4 / 3 < 2 / rt ∧ 2 / rt < 2 := ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have hx₁_neg : x 1 < 0 := by rw [hx₁_eq]; exact mul_neg_of_pos_of_neg hx₀_pos (by linarith)
  have hx₁_abs_lt : |x 1| < x₀ := by rw [abs_of_neg hx₁_neg, hx₁_eq]; nlinarith
  have hy₁_eq : y 1 = y₀ * (1 - η * x₀ ^ 2 / rt) := by
    dsimp [y]; rw [gdY_succ, gdX_zero, gdY_zero, gdStepY_def, hx₀y₀, deriv_sqrtLoss]
    dsimp [x₀]; field_simp [hy₀_pos.ne']; ring
  have hy₁_pos : 0 < y 1 := by
    have hηu2 : (η * u) ^ 2 < 1 := pow_lt_one₀ (mul_nonneg hη_pos.le hu_pos.le)
      (by nlinarith only [hη_pos, hη_lt1, hu_pos, hu_le_η]) (by norm_num)
    have hlt : η * x₀ ^ 2 / rt < 1 := (div_lt_one (by positivity)).mpr <| by
      nlinarith only [hηu2, hrt_gt1,
        show 2 * (η * x₀ ^ 2) = (η * u) ^ 2 by rw [← hx₀y₀, ← hy2]; ring]
    rw [hy₁_eq]; nlinarith only [hy₀_pos, hlt]
  have hy₁_lt : y 1 < y₀ := by
    rw [hy₁_eq]; nlinarith only [hy₀_pos, show 0 < η * x₀ ^ 2 / rt by positivity]
  set s₀ := x 0 * y 0; set s₁ := x 1 * y 1
  have hs₀_eq : s₀ = u := by simpa [s₀, x, y, gdX_zero, gdY_zero] using hx₀y₀
  have hs₁_pos : 0 < |s₁| := abs_pos.mpr (mul_ne_zero hx₁_neg.ne hy₁_pos.ne')
  have hs₁_lt_u : |s₁| < u := by
    rw [abs_mul, abs_of_pos hy₁_pos, ← hx₀y₀]
    exact mul_lt_mul' hx₁_abs_lt.le hy₁_lt hy₁_pos.le hx₀_pos
  obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend⟩ := gd_converges (ℓ := sqrtLoss) hη_pos hη_lt1 hxy
  have hy₁_sq_lt : y 1 ^ 2 < 2 / η :=
    (pow_lt_pow_left₀ hy₁_lt hy₁_pos.le (by norm_num)).trans_eq hy₀_sq
  have hy_inf_sq : y_inf ^ 2 < 2 / η := (pow_le_pow_left₀ hy_inf_pos.le (le_of_tendsto hy_tend
    ((eventually_ge_atTop 1).mono fun _ ht ↦ gdY_antitone (ℓ := sqrtLoss) hη_pos hη_lt1 hxy ht))
    2).trans_lt hy₁_sq_lt
  have hlog_lt : Real.log (|s₁| / η) < -2 / (C₂ * η) :=
    (Real.log_lt_iff_lt_exp (div_pos hs₁_pos hη_pos)).mpr ((div_lt_iff₀ hη_pos).mpr
      (hs₁_lt_u.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans_eq (mul_comm _ _))))
  have hC₂_term : 2 < -(C₂ * (η * Real.log (|s₁| / η))) := by
    have := mul_lt_mul_of_pos_left hlog_lt (mul_pos hC₂ hη_pos)
    linarith only [this, show C₂ * η * (-2 / (C₂ * η)) = -2 by field_simp [hC₂.ne', hη_pos.ne']]
  have hquad_le : 2 * η * s₀ ^ 2 + C₁ * (η * s₁ ^ 2) ≤ 1 / 8 := by
    have hs₁_sq : s₁ ^ 2 ≤ u ^ 2 := (sq_abs s₁) ▸ pow_le_pow_left₀ (abs_nonneg _) hs₁_lt_u.le 2
    have h1 : 2 * η * s₀ ^ 2 + C₁ * (η * s₁ ^ 2) ≤ (2 + |C₁|) * u * (u * η) := by
      rw [hs₀_eq]; nlinarith only [le_abs_self C₁, abs_nonneg C₁,
        mul_le_mul_of_nonneg_left hs₁_sq hη_pos.le, mul_nonneg hη_pos.le (sq_nonneg s₁)]
    have hu_c1 : u * (4 * (2 + |C₁|)) ≤ 1 := (le_div_iff₀ (show 0 < 4 * (2 + |C₁|) by
      positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
    exact h1.trans ((mul_le_mul (show (2 + |C₁|) * u ≤ 1 / 4 by linarith only [hu_c1])
      (show u * η ≤ 1 / 2 by nlinarith only [hη_pos, hη_lt1, hu_pos, hu_le_η])
      (by positivity) (by norm_num)).trans_eq (by norm_num))
  refine ⟨η, x₀, hη_pos, min_le_left _ _, hxy, by rw [gdY_zero]; exact hy₀_sq.symm.le, hy₁_sq_lt,
    by change |s₀| ≤ 1; rw [hs₀_eq, abs_of_pos hu_pos]; linarith only [hu_le_η, hη_lt1],
    hs₁_lt_u.le.trans (by linarith only [hu_le_η, hη_lt1]), hs₁_pos,
    hs₁_lt_u.trans_le (by linarith only [hu_le_η, hη_pos]),
    y_inf, hy_inf_pos, hx_tend, hy_tend, by linarith only [hy_inf_sq, hC₂_term, hquad_le]⟩

private abbrev Phase3Inv (ℓ : ℝ → ℝ) (η x₀ y₀ M : ℝ) (t : ℕ) : Prop :=
  1 / η ≤ gdY ℓ η x₀ y₀ t ^ 2 ∧ gdY ℓ η x₀ y₀ t ^ 2 ≤ 2 / η ∧ 0 < gdY ℓ η x₀ y₀ t ∧
    |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ M ∧ |gdX ℓ η x₀ y₀ (t + 1)| ≤ |gdX ℓ η x₀ y₀ t|

private lemma abs_gdStepX_eq_abs {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (η x y : ℝ) :
    |gdStepX ℓ η x y| = abs (|x| - η * deriv ℓ (|x| * y) * y) := by
  rw [gdStepX_def]; rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, show x * y = -(-x * y) by ring, even_deriv_odd,
      show x - η * -deriv ℓ (-x * y) * y = -(-x - η * deriv ℓ (-x * y) * y) by ring, abs_neg]

private lemma zpow_neg_succ (i : ℤ) : (2 : ℝ) ^ (-(i + 1)) = (2 : ℝ) ^ (-i) / 2 := by
  rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring

private lemma zpow_half_lt_imp_le {i j : ℤ}
    (h : (2 : ℝ) ^ (-i) / 2 < (2 : ℝ) ^ (-j)) : j ≤ i := by
  rw [← zpow_neg_succ] at h
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h; omega

private lemma exists_dyadic_zpow_bracket {a : ℝ} (ha : 0 < a) :
    ∃ i : ℤ, (2 : ℝ) ^ (-i) / 2 < a ∧ a ≤ (2 : ℝ) ^ (-i) := by
  set i : ℤ := ⌊Real.log (1 / a) / Real.log 2⌋
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ i ≤ 1 / a := by
    rw [← Real.rpow_intCast 2 i, Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact (Real.exp_le_exp.mpr ((le_div_iff₀ hl2).mp (Int.floor_le _))).trans_eq
      (Real.exp_log (one_div_pos.mpr ha))
  have hpow_gt : 1 / a < (2 : ℝ) ^ (i + 1) := by
    rw [← Real.rpow_intCast 2 (i + 1), Real.rpow_def_of_pos (by norm_num), mul_comm, Int.cast_add,
      Int.cast_one, ← Real.exp_log (one_div_pos.mpr ha)]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hl2).mp (Int.lt_floor_add_one _))
  refine ⟨i, ?_, ?_⟩
  · rw [← zpow_neg_succ, zpow_neg, ← one_div]; rwa [one_div_lt (zpow_pos (by norm_num) _) ha]
  · rw [zpow_neg, inv_eq_one_div, le_div_iff₀ (zpow_pos (by norm_num) _)]
    linarith [(le_div_iff₀ ha).mp hpow_le]

private lemma phase3_zpow_lo_lt {η x y : ℝ} {i : ℤ} (hη : 0 < η) (hy0 : 0 < y)
    (hy : 1 / η ≤ y ^ 2) (hlo : (2 : ℝ) ^ (-i) / 2 < |x| / Real.sqrt η) :
    (2 : ℝ) ^ (-i) < 2 * |x * y| := by
  have hrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hinv : 1 / Real.sqrt η ≤ y := ((Real.sqrt_le_sqrt hy).trans_eq'
    (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])).trans_eq (Real.sqrt_sq hy0.le)
  have h2 := (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right ((lt_div_iff₀ hrt).mp hlo) hy0)
  rw [mul_assoc, mul_one_div_cancel hrt.ne', mul_one, ← abs_of_pos hy0, ← abs_mul] at h2; linarith

private lemma phase3_stop_prod_le {η x y θ : ℝ} {i : ℤ} (hη : 0 < η) (hy : 0 < y)
    (hy_ub : y ^ 2 ≤ 2 / η) (hi : (2 : ℝ) ^ (-i) / 2 < θ)
    (hx : |x| ≤ (2 : ℝ) ^ (-i) / 2 * Real.sqrt η) : |x * y| ≤ θ * Real.sqrt 2 := by
  have hrt : y * Real.sqrt η ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le
    (by rw [mul_pow, Real.sq_sqrt hη.le]; linarith [(le_div_iff₀ hη).mp hy_ub])
  rw [abs_mul, abs_of_pos hy]
  exact ((mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_right hi.le
    (Real.sqrt_nonneg _))) hy.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hrt ((half_pos (zpow_pos (by norm_num) (-i))).trans hi).le)

private noncomputable def phase3CStep (ℓ : ℝ → ℝ) (b M c_M ε₀ : ℝ) : ℝ :=
  min (c_M * (1 / 2 : ℝ) ^ b) (min (1 / 2 : ℝ) (deriv ℓ ε₀ / M) / (2 * M) ^ b)

private lemma phase3CStep_pos {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b M c_M ε₀ : ℝ}
    (hc_M : 0 < c_M) (hε₀ : 0 < ε₀) (hM : 0 < M) : 0 < phase3CStep ℓ b M c_M ε₀ := by
  have : 0 < deriv ℓ ε₀ := deriv_pos_of_pos hε₀; dsimp [phase3CStep]; positivity

private lemma phase3_rho_tele {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x₀ y₀ : ℝ} (hη : 0 < η) {a b : ℕ} (hab : a ≤ b)
    (hy_ub : ∀ t ∈ Finset.Ico a b, gdY ℓ η x₀ y₀ t ^ 2 ≤ 2 / η) :
    2 - η * gdY ℓ η x₀ y₀ b ^ 2 ≤
      (2 - η * gdY ℓ η x₀ y₀ a ^ 2) + ∑ t ∈ Finset.Ico a b, 4 * η * gdX ℓ η x₀ y₀ t ^ 2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hηy2 : η * gdY ℓ η x₀ y₀ b ^ 2 ≤ 2 := (mul_comm _ _).trans_le
      ((le_div_iff₀ hη).mp (hy_ub b (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩)))
    have h4 : 2 * η ^ 2 * (gdX ℓ η x₀ y₀ b * gdY ℓ η x₀ y₀ b) ^ 2 ≤ 4 * η * gdX ℓ η x₀ y₀ b ^ 2 :=
      by rw [mul_pow]; nlinarith [mul_nonneg hη.le (sq_nonneg (gdX ℓ η x₀ y₀ b))]
    rw [Finset.sum_Ico_succ_top hab]
    linarith [mul_le_mul_of_nonneg_left (gdY_sq_succ_ge hβ hη.le (x₀ := x₀) (y₀ := y₀) b) hη.le,
      ih fun s hs ↦ hy_ub s (Finset.Ico_subset_Ico_right (Nat.le_succ _) hs)]

private lemma abs_gdX_antitone_Ico {x : ℕ → ℝ} {a b_end : ℕ}
    (hstep : ∀ t ∈ Finset.Ico a b_end, |x (t + 1)| ≤ |x t|)
    {t u : ℕ} (hat : a ≤ t) (htu : t ≤ u) (hub : u < b_end) : |x u| ≤ |x t| := by
  revert hub; induction u, htu using Nat.le_induction with
  | base => exact fun _ ↦ le_rfl
  | succ u htu ih => exact fun hub ↦
    (hstep u (Finset.mem_Ico.mpr ⟨hat.trans htu, by omega⟩)).trans (ih (by omega))

private lemma phase3_epoch_card_sum_bound {ℓ : ℝ → ℝ} {b c_step : ℝ}
    (hc_step : 0 < c_step) {η x₀ y₀ : ℝ} (hη : 0 < η) {a b_end : ℕ} {i : ℤ}
    (h_ant : ∀ t u, a ≤ t → t ≤ u → u < b_end → |gdX ℓ η x₀ y₀ u| ≤ |gdX ℓ η x₀ y₀ t|)
    (h_contr : ∀ t ∈ Finset.Ico a b_end, (2 : ℝ) ^ (-i) / 2 * Real.sqrt η < |gdX ℓ η x₀ y₀ t| →
      c_step * ((2 : ℝ) ^ (-i)) ^ b ≤ 1 / 2 ∧
        |gdX ℓ η x₀ y₀ (t + 1)| ≤ (1 - c_step * ((2 : ℝ) ^ (-i)) ^ b) * |gdX ℓ η x₀ y₀ t|) :
    ∑ t ∈ (Finset.Ico a b_end).filter (fun t ↦
      (2 : ℝ) ^ (-i) / 2 * Real.sqrt η < |gdX ℓ η x₀ y₀ t| ∧
      |gdX ℓ η x₀ y₀ t| ≤ (2 : ℝ) ^ (-i) * Real.sqrt η), 4 * η * gdX ℓ η x₀ y₀ t ^ 2 ≤
      (8 / c_step) * η ^ 2 * ((2 : ℝ) ^ (-i)) ^ (2 - b) := by
  set u_i : ℝ := (2 : ℝ) ^ (-i); set α : ℝ := c_step * u_i ^ b
  set S := (Finset.Ico a b_end).filter fun t ↦
    u_i / 2 * Real.sqrt η < |gdX ℓ η x₀ y₀ t| ∧ |gdX ℓ η x₀ y₀ t| ≤ u_i * Real.sqrt η
  have hu_i_pos : 0 < u_i := zpow_pos (by norm_num) (-i)
  have hα_pos : 0 < α := mul_pos hc_step (Real.rpow_pos_of_pos hu_i_pos b)
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · rw [h_empty, Finset.sum_empty]; positivity
  · set t₁ := S.min' h_ne; set t₂ := S.max' h_ne
    have ht₁ := Finset.mem_filter.mp (S.min'_mem h_ne)
    have ht₂ := Finset.mem_filter.mp (S.max'_mem h_ne)
    have hI₁ : a ≤ t₁ := (Finset.mem_Ico.mp ht₁.1).1
    have hI₂ : a ≤ t₂ ∧ t₂ < b_end := Finset.mem_Ico.mp ht₂.1
    have ht₁₂ : t₁ ≤ t₂ := S.min'_le t₂ (S.max'_mem h_ne)
    have hα_le' : α ≤ 1 / 2 := (h_contr t₁ ht₁.1 ht₁.2.1).1
    have h_decay : ∀ k ≤ t₂ - t₁, |gdX ℓ η x₀ y₀ (t₁ + k)| ≤ (1 - α) ^ k * |gdX ℓ η x₀ y₀ t₁| :=
      fun k hk ↦ by induction k with | zero => simp | succ k ih =>
        have hst := (h_contr (t₁ + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (ht₂.2.1.trans_le (h_ant (t₁ + k) t₂ (by omega) (by omega) hI₂.2))).2
        rw [← Nat.add_assoc, pow_succ', mul_assoc]
        exact hst.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
    have hmul_lt1 : ((t₂ - t₁ : ℕ) : ℝ) * α < 1 := by
      have hlast := (h_decay (t₂ - t₁) le_rfl).trans
        (mul_le_mul_of_nonneg_left ht₁.2.2 (pow_nonneg (by linarith) _))
      rw [Nat.add_sub_cancel' ht₁₂] at hlast
      have hpow_gt : 1 / 2 < (1 - α) ^ (t₂ - t₁) := lt_of_mul_lt_mul_right
        (by linarith [ht₂.2.1] : (1 / 2 : ℝ) * _ < _ * (u_i * Real.sqrt η)) (by positivity)
      by_contra hge; push Not at hge
      have h1 : (1 - α) ^ (t₂ - t₁) ≤ Real.exp (-((t₂ - t₁ : ℕ) : ℝ) * α) := by
        rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-α)]) _
      linarith [Real.exp_le_exp.mpr (by linarith : -((t₂ - t₁ : ℕ) : ℝ) * α ≤ -1),
        (by rw [Real.exp_neg, ← one_div, one_div_lt (Real.exp_pos 1) (by norm_num)]
            linarith [Real.exp_one_gt_d9] : Real.exp (-1) < 1 / 2)]
    have hcard_lt : (S.card : ℝ) < 2 / α := by
      have h3 : (S.card : ℝ) ≤ ((t₂ - t₁ : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card (t := Finset.Icc t₁ t₂) fun t ht ↦
          Finset.mem_Icc.mpr ⟨S.min'_le t ht, S.le_max' t ht⟩).trans
          (by rw [Nat.card_Icc]; omega)
      have h1α : 1 ≤ 1 / α := (one_le_div hα_pos).mpr (hα_le'.trans (by norm_num))
      linarith [(lt_div_iff₀ hα_pos).mpr hmul_lt1, show (2 : ℝ) / α = 1 / α + 1 / α by ring]
    have hterm : ∀ t ∈ S, 4 * η * gdX ℓ η x₀ y₀ t ^ 2 ≤ 4 * η ^ 2 * u_i ^ 2 := fun t ht ↦ by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp ht).2.2 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hη.le] at hsq; nlinarith [sq_nonneg u_i]
    have heq : (2 / α) * (4 * η ^ 2 * u_i ^ 2) = (8 / c_step) * η ^ 2 * u_i ^ (2 - b) := by
      rw [Real.rpow_sub hu_i_pos, Real.rpow_two]; dsimp [α]
      field_simp [hc_step.ne', (Real.rpow_pos_of_pos hu_i_pos b).ne']; ring
    exact ((Finset.sum_le_sum hterm).trans (by simp [nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard_lt.le (by positivity)).trans_eq heq)

private lemma phase3_epoch_partition_bound {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b M c_M ε₀ : ℝ}
    (hb : 1 < b) (hc_M : 0 < c_M)
    (hstrong : ∀ s, 0 < |s| → |s| ≤ M → deriv ℓ s / s ≤ 1 - c_M * |s| ^ b)
    (hε₀ : 0 < ε₀) (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|) (hM : 0 < M)
    {η x₀ y₀ : ℝ} (hη : 0 < η) {a b_end : ℕ} {i_lo i_hi : ℤ}
    (h_inv : ∀ t ∈ Finset.Ico a b_end, Phase3Inv ℓ η x₀ y₀ M t)
    (hi_lo : |gdX ℓ η x₀ y₀ a| ≤ (2 : ℝ) ^ (-i_lo) * Real.sqrt η)
    (hi_hi : ∀ t ∈ Finset.Ico a b_end, gdX ℓ η x₀ y₀ t ≠ 0 →
      (2 : ℝ) ^ (-i_hi) / 2 * Real.sqrt η < |gdX ℓ η x₀ y₀ t|) :
    ∑ t ∈ Finset.Ico a b_end, 4 * η * gdX ℓ η x₀ y₀ t ^ 2 ≤ (8 / phase3CStep ℓ b M c_M ε₀) *
      η ^ 2 * ∑ i ∈ Finset.Icc i_lo i_hi, ((2 : ℝ) ^ (-i)) ^ (2 - b) := by
  set S : ℤ → Finset ℕ := fun i ↦ (Finset.Ico a b_end).filter fun t ↦
    (2 : ℝ) ^ (-i) / 2 * Real.sqrt η < |gdX ℓ η x₀ y₀ t| ∧
    |gdX ℓ η x₀ y₀ t| ≤ (2 : ℝ) ^ (-i) * Real.sqrt η
  set S_nz : Finset ℕ := (Finset.Ico a b_end).filter (fun t ↦ gdX ℓ η x₀ y₀ t ≠ 0)
  have hsum_nz : ∑ t ∈ Finset.Ico a b_end, 4 * η * gdX ℓ η x₀ y₀ t ^ 2 =
      ∑ t ∈ S_nz, 4 * η * gdX ℓ η x₀ y₀ t ^ 2 :=
    (Finset.sum_filter_of_ne fun _ _ h ↦ mt (fun h0 ↦ by simp [h0]) h).symm
  have h_ant : ∀ t u, a ≤ t → t ≤ u → u < b_end → |gdX ℓ η x₀ y₀ u| ≤ |gdX ℓ η x₀ y₀ t| :=
    fun t u hat htu hub ↦ abs_gdX_antitone_Ico (fun v hv ↦ (h_inv v hv).2.2.2.2) hat htu hub
  have hsub : S_nz ⊆ (Finset.Icc i_lo i_hi).biUnion S := fun t ht ↦ by
    obtain ⟨ht_ico, hne⟩ := Finset.mem_filter.mp ht; have hrt := Real.sqrt_pos.mpr hη
    obtain ⟨i, hi1, hi2⟩ := exists_dyadic_zpow_bracket (div_pos (abs_pos.mpr hne) hrt)
    have hlo_t := (lt_div_iff₀ hrt).mp hi1; have hhi_t := (div_le_iff₀ hrt).mp hi2
    have hti := Finset.mem_Ico.mp ht_ico
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨zpow_half_lt_imp_le <|
      lt_of_mul_lt_mul_right (hlo_t.trans_le ((h_ant a t le_rfl hti.1 hti.2).trans hi_lo)) hrt.le,
      zpow_half_lt_imp_le <| lt_of_mul_lt_mul_right ((hi_hi t ht_ico hne).trans_le hhi_t) hrt.le⟩,
      Finset.mem_filter.mpr ⟨ht_ico, hlo_t, hhi_t⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc i_lo i_hi : Set ℤ) S := fun i _ j _ hij ↦ by
    have hcmp : ∀ {p q : ℤ}, p < q → Disjoint (S p) (S q) := fun {p q} hpq ↦
      Finset.disjoint_left.mpr fun t htp htq ↦ by
        have h1 := (Finset.mem_filter.mp htp).2.1; have h2 := (Finset.mem_filter.mp htq).2.2
        have hle : (2 : ℝ) ^ (-q) ≤ (2 : ℝ) ^ (-p) / 2 :=
          (zpow_neg_succ p) ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)
        nlinarith [Real.sqrt_nonneg η]
    exact (lt_or_gt_of_ne hij).elim hcmp fun h ↦ (hcmp h).symm
  rw [hsum_nz, Finset.mul_sum]
  refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (Finset.sum_biUnion hdisj)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine phase3_epoch_card_sum_bound (phase3CStep_pos hc_M hε₀ hM) hη h_ant fun t ht hlo ↦ ?_
  have hi := h_inv t ht; set u_i : ℝ := (2 : ℝ) ^ (-i); set x := gdX ℓ η x₀ y₀ t
  set α : ℝ := phase3CStep ℓ b M c_M ε₀ * u_i ^ b; set y := gdY ℓ η x₀ y₀ t
  set s := |x| * y; set r := deriv ℓ s / s; set m₀ : ℝ := min (1 / 2 : ℝ) (deriv ℓ ε₀ / M)
  have hu_i_pos := zpow_pos (by norm_num : (0 : ℝ) < 2) (-i)
  have hα_pos : 0 < α := mul_pos (phase3CStep_pos hc_M hε₀ hM) (by positivity)
  have hx_pos : 0 < |x| := (mul_pos (half_pos hu_i_pos) (Real.sqrt_pos.mpr hη)).trans hlo
  have hs_pos := mul_pos hx_pos hi.2.2.1
  have hs_M : s ≤ M := by have h := hi.2.2.2.1; rwa [abs_mul, abs_of_pos hi.2.2.1] at h
  have hui_half_lt : u_i / 2 < s := by
    have h := phase3_zpow_lo_lt hη hi.2.2.1 hi.1 ((lt_div_iff₀ (Real.sqrt_pos.mpr hη)).mpr hlo)
    rw [abs_mul, abs_of_pos hi.2.2.1] at h; linarith
  have hm₀_nn : 0 ≤ m₀ := le_min (by norm_num) (div_nonneg (deriv_pos_of_pos hε₀).le hM.le)
  have hα_le_m₀ : α ≤ m₀ := (mul_le_mul (min_le_right _ (m₀ / (2 * M) ^ b))
    (Real.rpow_le_rpow hu_i_pos.le (by linarith) (by linarith)) (by positivity)
    (div_nonneg hm₀_nn (by positivity))).trans_eq
      (div_mul_cancel₀ m₀ (Real.rpow_pos_of_pos (by positivity) b).ne')
  refine ⟨hα_le_m₀.trans (min_le_left _ _), ?_⟩
  have hr_ub : r ≤ 1 - α := by
    have h1 := hstrong s (by rwa [abs_of_pos hs_pos]) (by rwa [abs_of_pos hs_pos])
    have h2 := Real.rpow_le_rpow (by positivity) (show (1 / 2 : ℝ) * u_i ≤ s by linarith)
      (zero_le_one.trans hb.le)
    rw [Real.mul_rpow (by norm_num) hu_i_pos.le] at h2; rw [abs_of_pos hs_pos] at h1
    have h4 : α ≤ c_M * s ^ b := (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc_M.le)
    linarith
  have hm₀_le_r : m₀ ≤ r := by
    by_cases hsε : s < ε₀
    · have h1 := hlin s (by rwa [abs_of_pos hs_pos])
      rw [abs_of_pos hs_pos, abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le)] at h1
      exact (min_le_left _ _).trans ((le_div_iff₀ hs_pos).mpr (by linarith))
    · exact (min_le_right _ _).trans ((div_le_div_of_nonneg_left (deriv_pos_of_pos hε₀).le hs_pos
        hs_M).trans (div_le_div_of_nonneg_right (monotone_deriv (not_lt.mp hsε)) hs_pos.le))
  have hprod_lb : α ≤ (η * y ^ 2) * r := by
    simpa using mul_le_mul (by rw [mul_comm]; exact (div_le_iff₀ hη).mp hi.1 : 1 ≤ η * y ^ 2)
      (hα_le_m₀.trans hm₀_le_r) hα_pos.le (by positivity)
  have hprod_ub : (η * y ^ 2) * r ≤ 2 * (1 - α) := mul_le_mul
    (by rw [mul_comm]; exact (le_div_iff₀ hη).mp hi.2.1) hr_ub (deriv_div_nonneg s) (by norm_num)
  have heq : |x| - η * deriv ℓ s * y = (1 - (η * y ^ 2) * r) * |x| := by
    rw [← div_mul_cancel₀ (deriv ℓ s) hs_pos.ne']; dsimp [r, s]; ring
  rw [gdX_succ, abs_gdStepX_eq_abs, heq, abs_mul, abs_of_pos hx_pos]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hx_pos.le

private lemma sum_Icc_geom_up {f : ℤ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf0 : ∀ i, 0 ≤ f i) (hstep : ∀ i, f (i + 1) = r * f i) {a b : ℤ} (hle : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, f i ≤ f a / (1 - r) := by
  suffices h : ∀ n : ℕ, ∀ a : ℤ, ∑ i ∈ Finset.Icc a (a + n), f i ≤ f a / (1 - r) by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    rw [show b = a + n by omega]; exact h n a
  intro n; induction n with
  | zero => intro a; simpa using
      (le_div_iff₀ (sub_pos.mpr hr1)).mpr (mul_le_of_le_one_right (hf0 a) (by linarith))
  | succ n ih =>
    intro a
    rw [show Finset.Icc a (a + ↑(n + 1)) = insert a (Finset.Icc (a + 1) (a + 1 + ↑n)) by
        ext x; simp; omega, Finset.sum_insert (by simp)]
    exact (add_le_add le_rfl (ih (a + 1))).trans_eq
      (by rw [hstep]; field_simp [(sub_pos.mpr hr1).ne']; ring)

private lemma exists_first_le_threshold {x : ℕ → ℝ} (hx_tend : Tendsto x atTop (𝓝 0))
    (t_cr : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ t_star ≥ t_cr, |x t_star| ≤ θ ∧ ∀ t ∈ Finset.Ico t_cr t_star, θ < |x t| := by
  classical
  have hex : ∃ t ≥ t_cr, |x t| ≤ θ :=
    let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_tend θ hθ
    ⟨max t_cr N, le_max_left _ _, by simpa [Real.dist_eq] using (hN _ (le_max_right _ _)).le⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun t ht ↦ ?_⟩
  rw [Finset.mem_Ico] at ht; by_contra hle; exact Nat.find_min hex ht.2 ⟨ht.1, not_lt.mp hle⟩

private lemma phase3_stop_finish {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b M c_M ε₀ : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (hc_M : 0 < c_M)
    (hstrong : ∀ s, 0 < |s| → |s| ≤ M → deriv ℓ s / s ≤ 1 - c_M * |s| ^ b) (hε₀ : 0 < ε₀)
    (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|) (hM : 0 < M)
    {η x₀ y₀ y_inf C_p3 K C_star θ err s_prev s_cr : ℝ} {t_cr : ℕ} (hη : 0 < η) (hθ : 0 < θ)
    (hx_tend : Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0))
    (hρ_cr : 2 - η * gdY ℓ η x₀ y₀ t_cr ^ 2 ≤ 1 / 4)
    (h_gap : 2 / η - 2 * η * s_prev ^ 2 ≤ gdY ℓ η x₀ y₀ t_cr ^ 2)
    (h_lb : ∀ t ≥ t_cr, 2 - η * gdY ℓ η x₀ y₀ t ^ 2 ≤ 1 / 2 → gdY ℓ η x₀ y₀ t ^ 2
      - C_p3 * |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ y_inf ^ 2)
    (hinv : ∀ t ≥ t_cr, Phase3Inv ℓ η x₀ y₀ M t) (h_nn : 0 ≤ η * (K * err))
    (h_quarter : η * (K * err) ≤ 1 / 4) (hC_p3 : 0 ≤ C_p3)
    (hC_star : C_p3 * (θ * Real.sqrt 2) ≤ C_star * err)
    (hgeom : ∀ {i_lo i_hi : ℤ}, i_lo ≤ i_hi → (2 : ℝ) ^ (-i_lo) / 2 < |gdX ℓ η x₀ y₀ t_cr| /
      Real.sqrt η → θ ≤ (2 : ℝ) ^ (-i_hi) → (8 / phase3CStep ℓ b M c_M ε₀) * η ^ 2 *
        ∑ i ∈ Finset.Icc i_lo i_hi, ((2 : ℝ) ^ (-i)) ^ (2 - b) ≤ η * (K * err)) :
    2 / η - 2 * η * s_prev ^ 2 - 1 * (η * s_cr ^ 2) - (K + C_star) * err ≤ y_inf ^ 2 := by
  have hb_gt1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  have hrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  obtain ⟨i_hi, hi_hi_gt, hi_hi_le⟩ := exists_dyadic_zpow_bracket hθ
  obtain ⟨t_star, ht_star_ge, ht_star_le, ht_star_gt⟩ := exists_first_le_threshold hx_tend t_cr
    (θ := (2 : ℝ) ^ (-i_hi) / 2 * Real.sqrt η)
    (mul_pos (half_pos (zpow_pos (by norm_num) _)) hrt)
  have hsum : ∑ t ∈ Finset.Ico t_cr t_star, 4 * η * gdX ℓ η x₀ y₀ t ^ 2 ≤ η * (K * err) := by
    rcases eq_or_lt_of_le ht_star_ge with rfl | h_lt_star
    · simp [h_nn]
    · have hx_ne : gdX ℓ η x₀ y₀ t_cr ≠ 0 := fun h0 ↦ by
        have h1 := ht_star_gt t_cr (Finset.mem_Ico.mpr ⟨le_rfl, h_lt_star⟩)
        rw [h0, abs_zero] at h1
        exact (mul_pos (half_pos (zpow_pos (by norm_num) _)) hrt).not_ge h1.le
      obtain ⟨i_lo, hi_lo_gt, hi_lo_le⟩ :=
        exists_dyadic_zpow_bracket (div_pos (abs_pos.mpr hx_ne) hrt)
      have hi_le : i_lo ≤ i_hi := zpow_half_lt_imp_le <| lt_of_mul_lt_mul_right ((ht_star_gt t_cr
        (Finset.mem_Ico.mpr ⟨le_rfl, h_lt_star⟩)).trans_le ((div_le_iff₀ hrt).mp hi_lo_le)) hrt.le
      exact (phase3_epoch_partition_bound hb_gt1 hc_M hstrong hε₀ hlin hM hη (fun t ht ↦ hinv t
        (Finset.mem_Ico.mp ht).1) ((div_le_iff₀ hrt).mp hi_lo_le)
        (fun t ht _ ↦ ht_star_gt t ht)).trans (hgeom hi_le hi_lo_gt hi_hi_le)
  have htele := phase3_rho_tele hb hη ht_star_ge fun t ht ↦ (hinv t (Finset.mem_Ico.mp ht).1).2.1
  have hstar_lb := le_of_mul_le_mul_left (by linarith :
    η * (gdY ℓ η x₀ y₀ t_cr ^ 2 - K * err) ≤ η * gdY ℓ η x₀ y₀ t_star ^ 2) hη
  have hprod_le := mul_le_mul_of_nonneg_left (phase3_stop_prod_le hη
    (hinv t_star ht_star_ge).2.2.1 (hinv t_star ht_star_ge).2.1 hi_hi_gt ht_star_le) hC_p3
  linarith [h_lb t_star ht_star_ge (by linarith : 2 - η * gdY ℓ η x₀ y₀ t_star ^ 2 ≤ 1 / 2),
    show 0 ≤ 1 * (η * s_cr ^ 2) by positivity]

/-- Refined Phase 3 convergence bound for all finite origin-rate
exponents $b > 1$, retaining $-2\eta s_{t_{\mathrm{cr}}-1}^2$ and guarding $\beta = 2$. -/
theorem singleNeuron_phase3_refined {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {η x₀ y₀ : ℝ} {t_cr : ℕ},
        0 < η → η ≤ η₀ → |x₀| < y₀ → 1 ≤ t_cr →
        gdY ℓ η x₀ y₀ t_cr ^ 2 < 2 / η →
        2 / η ≤ gdY ℓ η x₀ y₀ (t_cr - 1) ^ 2 →
        |gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)| ≤ M →
        |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤ M →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          y_inf ^ 2 ≤ 2 / η ∧
          2 / η - 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 -
            C₁ * (η * (gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr) ^ 2) -
            C₂ * (if 2 < b then η ^ (1 / (b - 1))
              else if b = 2 then
                η * Real.log (max (Real.exp 1)
                  (|gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| / η))
              else η * |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ^ (2 - b)) ≤ y_inf ^ 2 := by
  have hb_gt1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  obtain ⟨η_p3, hη_p3, C_p3, hC_p3, hpost⟩ := singleNeuron_phase3_from_post (ℓ := ℓ) hb hM
  obtain ⟨c_M, hc_M, hstrong⟩ := hasOriginRate_strong hb h_lt M
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_pos_linear_lower_bound_deriv (ℓ := ℓ)
  set A : ℝ := 8 / phase3CStep ℓ b M c_M ε₀
  have hA : 0 < A := div_pos (by norm_num) (phase3CStep_pos hc_M hε₀ hM)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_eq : ℝ := A * (2 + 1 / Real.log 2); set G_lt : ℝ := 1 - (1 / 2 : ℝ) ^ (2 - b)
  set G_gt : ℝ := 1 - (2 : ℝ) ^ (2 - b); set K_gt : ℝ := A / G_gt
  have hG_lt : b < 2 → 0 < G_lt := fun h ↦
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have hG_gt : 2 < b → 0 < G_gt := fun h ↦ sub_pos.mpr <| (Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1 : ℝ) < 2) (by linarith)).trans_eq (Real.rpow_zero 2)
  set η_ex : ℝ := if 2 < b then 1 / (4 * K_gt) else if b = 2 then 1 / (4 * (K_eq * M)) else 1
  set C₂ : ℝ := if 2 < b then K_gt + 2 * C_p3
    else if b = 2 then K_eq + C_p3 * Real.exp 1 else A / G_lt * (2 : ℝ) ^ (2 - b)
  have h_ex_pos : 0 < η_ex ∧ 0 < C₂ := by
    dsimp only [η_ex, C₂]; split_ifs with h1 h2
    · have := hG_gt h1; exact ⟨by positivity, by positivity⟩
    · exact ⟨by positivity, by positivity⟩
    · have := hG_lt (lt_of_le_of_ne (not_lt.mp h1) h2); exact ⟨by positivity, by positivity⟩
  refine ⟨min η_p3 (min (1 / (4 * M)) η_ex),
    ⟨lt_min hη_p3.1 (lt_min (by positivity) h_ex_pos.1), (min_le_left _ _).trans_lt hη_p3.2⟩,
    1, one_pos, C₂, h_ex_pos.2,
    fun {η x₀ y₀ t_cr} hη hη_le hxy ht_cr hy_lt hy_prev hs_prev hs_cr ↦ ?_⟩
  have hη_p3_le := hη_le.trans (min_le_left _ _); have hη_lt1 := hη_p3_le.trans_lt hη_p3.2
  have hη_4M := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_ex_le := hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set x := gdX ℓ η x₀ y₀; set y := gdY ℓ η x₀ y₀
  set s_prev := x (t_cr - 1) * y (t_cr - 1); set s_cr := x t_cr * y t_cr
  have h_gap : 2 / η - 2 * η * s_prev ^ 2 ≤ y t_cr ^ 2 := by
    simpa [Nat.sub_add_cancel ht_cr] using singleNeuron_initial_gap hb hη.le hy_prev
  have hρ_cr : 2 - η * y t_cr ^ 2 ≤ 1 / 4 := by
    have hηs : η * |s_prev| ≤ 1 / 4 := (mul_le_mul hη_4M hs_prev (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp [hM.ne'])
    have hmul := mul_le_mul_of_nonneg_left h_gap hη.le
    rw [mul_sub, mul_div_cancel₀ _ hη.ne'] at hmul
    nlinarith [pow_le_pow_left₀ (mul_nonneg hη.le (abs_nonneg s_prev)) hηs 2, sq_abs s_prev]
  obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, _, hy_ub, htraj⟩ :=
    hpost hη hη_p3_le hxy hy_lt (by rw [div_le_iff₀ hη]; linarith) hs_cr
  have hs_le_t : ∀ t ≥ t_cr, |x t * y t| ≤ M := fun t ht ↦ by induction t, ht using
    Nat.le_induction with | base => exact hs_cr | succ k hk ih => exact (htraj k hk).2.2.trans ih
  have h_lb_rho : ∀ t_star ≥ t_cr, 2 - η * y t_star ^ 2 ≤ 1 / 2 →
      y t_star ^ 2 - C_p3 * |x t_star * y t_star| ≤ y_inf ^ 2 := fun t_star ht _ ↦ by
    obtain ⟨y_inf', _, _, hy', hlb, _, _⟩ := hpost hη hη_p3_le hxy ((pow_le_pow_left₀
      (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη hη_lt1 hxy t_star).1.le
      (gdY_antitone (ℓ := ℓ) hη hη_lt1 hxy ht) 2).trans_lt hy_lt)
      (by rw [div_le_iff₀ hη]; linarith) (hs_le_t t_star ht)
    exact (tendsto_nhds_unique hy' hy_tend) ▸ hlb
  have hinv : ∀ t ≥ t_cr, Phase3Inv ℓ η x₀ y₀ M t := fun t ht ↦ by
    have hy_pos := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη hη_lt1 hxy t).1
    exact ⟨(htraj t ht).1, (pow_le_pow_left₀ hy_pos.le (gdY_antitone (ℓ := ℓ) hη hη_lt1 hxy ht)
      2).trans hy_lt.le, hy_pos, hs_le_t t ht, (htraj t ht).2.1⟩
  refine ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_ub, ?_⟩
  have hC₂ : 0 < C₂ := h_ex_pos.2
  rcases lt_trichotomy b 2 with hb_lt | rfl | hb_gt
  · simp only [not_lt.mpr hb_lt.le, ↓reduceIte, hb_lt.ne]
    by_cases hx_cr0 : x t_cr = 0
    · rw [tendsto_nhds_unique hy_tend (gdX_eq_zero_from deriv_zero_eq_zero hx_cr0).2]
      linarith [show 0 ≤ 1 * (η * s_cr ^ 2) + C₂ * (η * |s_cr| ^ (2 - b)) by positivity]
    · have hrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      obtain ⟨i_lo, hi_lo_gt, hi_lo_le⟩ :=
        exists_dyadic_zpow_bracket (div_pos (abs_pos.mpr hx_cr0) hrt)
      have hpow_lo : ((2 : ℝ) ^ (-i_lo)) ^ (2 - b) ≤ (2 : ℝ) ^ (2 - b) * |s_cr| ^ (2 - b) :=
        (Real.rpow_le_rpow (zpow_pos (by norm_num) _).le (phase3_zpow_lo_lt hη
          (hinv t_cr le_rfl).2.2.1 (hinv t_cr le_rfl).1 hi_lo_gt).le (by linarith)).trans_eq
          (Real.mul_rpow (by norm_num) (abs_nonneg _))
      have hy_T_lb : ∀ T ≥ t_cr,
          2 / η - 2 * η * s_prev ^ 2 - C₂ * (η * |s_cr| ^ (2 - b)) ≤ y T ^ 2 := fun T hT ↦ by
        have htele := phase3_rho_tele hb hη hT fun t ht ↦ (hinv t (Finset.mem_Ico.mp ht).1).2.1
        set S_nz := (Finset.Ico t_cr T).filter (fun t ↦ x t ≠ 0)
        have hsum_le : ∑ t ∈ Finset.Ico t_cr T, 4 * η * x t ^ 2 ≤
            C₂ * η ^ 2 * |s_cr| ^ (2 - b) := by
          rcases S_nz.eq_empty_or_nonempty with hemp | hne
          · rw [Finset.sum_eq_zero fun t ht ↦ by
              simp [not_not.mp (Finset.filter_eq_empty_iff.mp hemp ht)]]; positivity
          · set t_last := S_nz.max' hne
            have ht_last := Finset.mem_filter.mp (S_nz.max'_mem hne)
            have htI := Finset.mem_Ico.mp ht_last.1
            obtain ⟨i_hi, hi_hi_gt, _⟩ :=
              exists_dyadic_zpow_bracket (div_pos (abs_pos.mpr ht_last.2) hrt)
            have h_ant : ∀ u v, t_cr ≤ u → u ≤ v → v < T → |x v| ≤ |x u| := fun _ _ ↦
              abs_gdX_antitone_Ico (fun t ht ↦ (hinv t (Finset.mem_Ico.mp ht).1).2.2.2.2)
            have hi_le : i_lo ≤ i_hi := zpow_half_lt_imp_le <| (hi_hi_gt.trans_le
              (div_le_div_of_nonneg_right (h_ant t_cr t_last le_rfl htI.1 htI.2)
                hrt.le)).trans_le hi_lo_le
            have hpart := phase3_epoch_partition_bound hb_gt1 hc_M hstrong hε₀ hlin hM hη
              (fun t ht ↦ hinv t (Finset.mem_Ico.mp ht).1) ((div_le_iff₀ hrt).mp hi_lo_le)
              fun t ht hne ↦ ((lt_div_iff₀ hrt).mp hi_hi_gt).trans_le (h_ant t t_last
                (Finset.mem_Ico.mp ht).1 (S_nz.le_max' t (Finset.mem_filter.mpr ⟨ht, hne⟩)) htI.2)
            have hgeom := sum_Icc_geom_up (f := fun i : ℤ ↦ ((2 : ℝ) ^ (-i)) ^ (2 - b))
              (r := (1 / 2 : ℝ) ^ (2 - b)) (by positivity) (by linarith [hG_lt hb_lt])
              (fun _ ↦ by positivity) (fun i ↦ by rw [zpow_neg_succ, div_eq_mul_inv, one_div,
                mul_comm, Real.mul_rpow (by norm_num) (zpow_pos (by norm_num) _).le]) hi_le
            exact ((hpart.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))).trans
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_lo (hG_lt hb_lt).le)
              (by positivity))).trans_eq
                (by simp [C₂, not_lt.mpr hb_lt.le, hb_lt.ne, A, G_lt]; ring)
        linarith [le_of_mul_le_mul_left (by linarith :
          η * (y t_cr ^ 2 - C₂ * (η * |s_cr| ^ (2 - b))) ≤ η * y T ^ 2) hη]
      linarith [ge_of_tendsto (hy_tend.pow 2) ((eventually_ge_atTop t_cr).mono hy_T_lb),
        show 0 ≤ 1 * (η * s_cr ^ 2) by positivity]
  · have hK : 0 < K_eq := mul_pos hA (by positivity); simp only [lt_irrefl, ↓reduceIte]
    have hlog_ge1 : 1 ≤ Real.log (max (Real.exp 1) (|s_cr| / η)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_max_left _ _)
    by_cases hsmall : |s_cr| < Real.exp 1 * η
    · have h1 : C_p3 * |s_cr| ≤ C₂ * (η * Real.log (max (Real.exp 1) (|s_cr| / η))) :=
        ((mul_le_mul_of_nonneg_left hsmall.le hC_p3.le).trans_eq (mul_assoc _ _ _).symm).trans
          (mul_le_mul (by simp [C₂]; linarith)
            (by simpa using mul_le_mul_of_nonneg_left hlog_ge1 hη.le) hη.le hC₂.le)
      linarith [h_lb_rho t_cr le_rfl (hρ_cr.trans (by norm_num)),
        show 0 ≤ 1 * (η * s_cr ^ 2) by positivity]
    · push Not at hsmall
      have hs_pos : 0 < |s_cr| := (mul_pos (Real.exp_pos 1) hη).trans_le hsmall
      have hlog_ge : 1 ≤ Real.log (|s_cr| / η) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hη).mpr hsmall)
      have hlog_M : η * (K_eq * (η * Real.log (|s_cr| / η))) ≤ 1 / 4 := by
        have h1 : η * Real.log (|s_cr| / η) ≤ M := (mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (div_pos hs_pos hη)).trans
            (show |s_cr| / η - 1 ≤ M / η by linarith [div_le_div_of_nonneg_right hs_cr hη.le]))
          hη.le).trans_eq (mul_div_cancel₀ M hη.ne')
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK.le) hη.le).trans
          ((mul_le_mul_of_nonneg_right (hη_ex_le.trans_eq (show η_ex = 1 / (4 * (K_eq * M)) by
            simp [η_ex])) (by positivity)).trans_eq (by field_simp [hK.ne', hM.ne']))
      have hC_star : C_p3 * (η * Real.sqrt 2) ≤ C_p3 * Real.exp 1 * (η * Real.log (|s_cr| / η)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left (((Real.sqrt_lt' (by norm_num)).mpr
          (by norm_num : (2 : ℝ) < 2 ^ 2)).trans (by linarith [Real.exp_one_gt_d9])).le hC_p3.le)
          (le_mul_of_one_le_right hη.le hlog_ge) hη.le (by positivity)).trans_eq' (by ring)
      rw [max_eq_right ((le_div_iff₀ hη).mpr hsmall)]; simp only [C₂, lt_irrefl, ↓reduceIte]
      refine phase3_stop_finish hb hc_M hstrong hε₀ hlin hM hη hη hx_tend hρ_cr h_gap h_lb_rho
        hinv (by positivity) hlog_M hC_p3.le hC_star fun {i_lo i_hi} _ hi_lo_gt hi_hi_le ↦ ?_
      have hsum_one : ∑ i ∈ Finset.Icc i_lo i_hi, ((2 : ℝ) ^ (-i)) ^ ((2 : ℝ) - 2) =
          ((i_hi - i_lo : ℤ) : ℝ) + 1 := by
        simp only [sub_self, Real.rpow_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        rw [mul_one]
        exact_mod_cast (by omega : ((i_hi + 1 - i_lo).toNat : ℤ) = i_hi - i_lo + 1)
      have hpow_lt : (2 : ℝ) ^ (i_hi - i_lo) < 2 * (|s_cr| / η) := by
        rw [show i_hi - i_lo = -i_lo - (-i_hi) by ring, zpow_sub₀ (by norm_num)]
        exact ((div_lt_div_of_pos_right (phase3_zpow_lo_lt hη (hinv t_cr le_rfl).2.2.1
          (hinv t_cr le_rfl).1 hi_lo_gt) (zpow_pos (by norm_num) _)).trans_le
            (div_le_div_of_nonneg_left (by positivity) hη hi_hi_le)).trans_eq (by ring)
      have hdiv : ((i_hi - i_lo : ℤ) : ℝ) < 1 + Real.log (|s_cr| / η) / Real.log 2 := by
        have h1 := div_lt_div_of_pos_right
          (Real.log_lt_log (zpow_pos (by norm_num) _) hpow_lt) hlog2
        rwa [← Real.rpow_intCast, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ hlog2.ne',
          Real.log_mul (by norm_num) (div_pos hs_pos hη).ne', add_div, div_self hlog2.ne'] at h1
      have hsum_ub : ((i_hi - i_lo : ℤ) : ℝ) + 1 ≤
          (2 + 1 / Real.log 2) * Real.log (|s_cr| / η) := by
        linarith [hlog_ge, hdiv, show (2 + 1 / Real.log 2) * Real.log (|s_cr| / η) =
          2 * Real.log (|s_cr| / η) + Real.log (|s_cr| / η) / Real.log 2 by ring]
      rw [hsum_one]
      exact (mul_le_mul_of_nonneg_left hsum_ub (by positivity)).trans_eq
        (by dsimp [K_eq, A]; ring)
  · have hK : 0 < K_gt := div_pos hA (hG_gt hb_gt); simp only [C₂, hb_gt, ↓reduceIte]
    have hKη_le : η * (K_gt * η ^ (1 / (b - 1))) ≤ 1 / 4 := by
      have h2 : K_gt * η ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (hη_ex_le.trans_eq (show η_ex =
        1 / (4 * K_gt) by simp [η_ex, hb_gt])) hK.le).trans_eq (by field_simp [hK.ne'])
      rw [← mul_assoc, mul_comm η K_gt]
      exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hη.le hη_lt1.le
        (one_div_pos.mpr (by linarith)).le) (mul_pos hK hη).le).trans_eq (mul_one _)).trans h2
    have hC_star : C_p3 * (η ^ (1 / (b - 1)) * Real.sqrt 2) ≤ (2 * C_p3) * η ^ (1 / (b - 1)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show Real.sqrt 2 ≤ 2 by
        rw [Real.sqrt_le_iff]; norm_num) (by positivity)) hC_p3.le).trans_eq (by ring)
    refine phase3_stop_finish hb hc_M hstrong hε₀ hlin hM hη (Real.rpow_pos_of_pos hη _)
      hx_tend hρ_cr h_gap h_lb_rho hinv (by positivity) hKη_le hC_p3.le hC_star
      fun {i_lo i_hi} hi_le _ hi_hi_le ↦ ?_
    have hbij : ∑ i ∈ Finset.Icc i_lo i_hi, ((2 : ℝ) ^ (-i)) ^ (2 - b) =
        ∑ j ∈ Finset.Icc (-i_hi) (-i_lo), ((2 : ℝ) ^ j) ^ (2 - b) :=
      Finset.sum_equiv (Equiv.neg ℤ) (fun _ ↦ by simp [Finset.mem_Icc]; omega) fun _ _ ↦ rfl
    have hgeom := hbij.trans_le (sum_Icc_geom_up (f := fun j : ℤ ↦ ((2 : ℝ) ^ j) ^ (2 - b))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le (by linarith [hG_gt hb_gt])
      (fun _ ↦ by positivity) (fun j ↦ by rw [zpow_add₀ (by norm_num), zpow_one, mul_comm,
        Real.mul_rpow (by norm_num) (zpow_pos (by norm_num) _).le]) (by omega))
    have hpow_hi : ((2 : ℝ) ^ (-i_hi)) ^ (2 - b) ≤ η ^ ((2 - b) / (b - 1)) := by
      simpa [← Real.rpow_mul hη.le, ← div_eq_inv_mul] using Real.rpow_le_rpow_of_nonpos
        (z := 2 - b) (Real.rpow_pos_of_pos hη _) hi_hi_le (by linarith)
    have hη_exp : η ^ 2 * η ^ ((2 - b) / (b - 1)) = η * η ^ (1 / (b - 1)) := by
      rw [← Real.rpow_two η, ← Real.rpow_add hη, mul_comm η, ← Real.rpow_add_one hη.ne']
      congr 1; field_simp [(by linarith : b - 1 ≠ 0)]; ring
    exact (((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq
      (by dsimp [K_gt, A]; ring)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_hi (sq_nonneg η)) hK.le)).trans_eq (by rw [hη_exp]; ring)

/-- Corollary of `singleNeuron_phase3_refined` replacing $\ell'(s)/s < 1$ with
$1$-Lipschitzness of $\ell'$. -/
theorem singleNeuron_phase3_refined_of_lipschitz_deriv {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {b : ℝ} (hb : HasOriginRate ℓ (b : WithTop ℝ)) (hlip' : LipschitzWith 1 (deriv ℓ))
    {M : ℝ} (hM : 0 < M) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {η x₀ y₀ : ℝ} {t_cr : ℕ},
        0 < η → η ≤ η₀ → |x₀| < y₀ → 1 ≤ t_cr →
        gdY ℓ η x₀ y₀ t_cr ^ 2 < 2 / η →
        2 / η ≤ gdY ℓ η x₀ y₀ (t_cr - 1) ^ 2 →
        |gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)| ≤ M →
        |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤ M →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          y_inf ^ 2 ≤ 2 / η ∧
          2 / η - 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 -
            C₁ * (η * (gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr) ^ 2) -
            C₂ * (if 2 < b then η ^ (1 / (b - 1))
              else if b = 2 then
                η * Real.log (max (Real.exp 1)
                  (|gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| / η))
              else η * |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ^ (2 - b)) ≤ y_inf ^ 2 :=
  singleNeuron_phase3_refined hb ((hasOriginRate_strong_iff hb).mp fun r _ ↦
    hasOriginRate_strong_of_lipschitz_deriv hlip' hb r) hM

end Papers.arxiv_2212_07469
end
end
