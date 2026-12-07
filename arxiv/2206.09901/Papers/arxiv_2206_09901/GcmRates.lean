module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v2, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.WeightedL2Bounds
public import Papers.arxiv_2206_09901.EdgeConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# GCM Average-Case Convergence Rates and Asymptotic Optimality

Formalization of the average-case convergence rates of the Generalized Chebyshev Method (GCM) and
asymptotic average-case optimality across edge-concentrated spectral distributions from Cunha,
Gidel, Pedregosa, Scieur, and Paquette, *Only Tails Matter: Average-Case Universality and
Robustness in the Convex Regime* (`arXiv:2206.09901v2`), under standard Lean axioms inside
`Papers.arxiv_2206_09901`.

## Main declarations

* `Optimization.gcmAverageRate`, `Optimization.gcmAverageRate_def`,
  `Optimization.gcmAverageRate_of_subcritical`, `Optimization.gcmAverageRate_of_critical`,
  `Optimization.gcmAverageRate_of_double_critical`,
  `Optimization.gcmAverageRate_of_double_critical_one`,
  `Optimization.gcmAverageRate_of_double_critical_two`,
  `Optimization.gcmAverageRate_of_supercritical`,
  `Optimization.gcmAverageRate_of_supercritical_one`,
  `Optimization.gcmAverageRate_of_supercritical_two`, `Optimization.gcmAverageRate_pos`,
  `Optimization.gcmAverageRate_isTheta_mul_weightedL2Rate`.
* `Optimization.integral_Icc_shiftedResidualJacobiPoly_sq_isTheta`,
  `Optimization.integral_Icc_shiftedResidualJacobiPoly_sq_isBigO`,
  `Optimization.integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta`,
  `Optimization.integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta`,
  `Optimization.expected_gcmIter_averageCase_rates`.
* `gcm_critical_paper_exp_typo_counterexample`, `gcm_semicritical_missing_log_counterexample`,
  `gcm_not_asymptotically_equiv_counterexample`,
  `gcm_not_asymptotically_equiv_isEquivalent_counterexample`.
* `Polynomial.shiftedResidualJacobiPoly_eq_optimalResidualPoly_betaSpectralDist`,
  `Optimization.gcmAverageRate_optimal`, `Optimization.optimal_averageCase_rate_isTheta`,
  `Optimization.expected_optimal_averageCase_rates`.

## Source correspondence

* `main.tex` (Section 4, lines 465–515; Appendix C, lines 831–931):
  - Theorem 4.1 (`main.tex:465–484`, repaired): `gcmAverageRate`,
    `integral_Icc_shiftedResidualJacobiPoly_sq_isBigO`,
    `integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta`,
    `integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta`, `expected_gcmIter_averageCase_rates`,
    `gcm_critical_paper_exp_typo_counterexample`, `gcm_semicritical_missing_log_counterexample`,
    `gcm_not_asymptotically_equiv_counterexample`,
    `gcm_not_asymptotically_equiv_isEquivalent_counterexample`.
  - Theorem 4.2 (`main.tex:500–509`):
    `shiftedResidualJacobiPoly_eq_optimalResidualPoly_betaSpectralDist`,
    `optimal_averageCase_rate_isTheta`, `expected_optimal_averageCase_rates`.

## Formalization notes

* Theorem 4.1 (`main.tex:465–484, 831–845` of `arXiv:2206.09901v2`):
  1. Double-critical branch (`α = τ + 1 / 2 ∧ β = ξ + l + 1 / 2`): lines 471 and 478 write
     `e_1 = -2(ξ + 2)\log t`, `e_2 = -2(ξ + 3)\log t` inside the exponent instead of
     `t ^ (-2(ξ + 2)) * \log t` (`gcm_critical_paper_exp_typo_counterexample`).
  2. Semi-critical boundary (`(α = τ + 1 / 2 ∧ β < ξ + l + 1 / 2) ∨ (β = ξ + l + 1 / 2 ∧
     α < τ + 1 / 2)`): falls into `otherwise` and omits `\log t`
     (`gcm_semicritical_missing_log_counterexample`).
  3. Under Standing Assumption 4.1 (`HasEdgeConcentration L τ ξ ν`), expected metrics satisfy
     `=Θ[Filter.atTop]`, not `∼` to a constant (`gcm_not_asymptotically_equiv_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Polynomial ProbabilityTheory Topology

namespace Papers.arxiv_2206_09901

/-! ### 1. Three-Regime GCM Average-Case Rate Function -/

namespace Optimization

/-- Three-regime average-case convergence rate for GCM(`α, β`) on an edge-concentrated spectral
distribution with parameters `(τ, ξ)` and moment exponent `l`: subcritical `t ^ (-1 - 2 * β)`,
critical/semi-critical `t ^ (-1 - 2 * β) * Real.log t`, and supercritical
`t ^ (2 * (max (α - β - τ) (-ξ - l) - 1))`. -/
def gcmAverageRate (α β τ ξ : ℝ) (l t : ℕ) : ℝ :=
  if α < τ + 1 / 2 ∧ β < ξ + (l : ℝ) + 1 / 2 then (t : ℝ) ^ (-1 - 2 * β)
  else if (α = τ + 1 / 2 ∧ β ≤ ξ + (l : ℝ) + 1 / 2) ∨
      (β = ξ + (l : ℝ) + 1 / 2 ∧ α ≤ τ + 1 / 2) then (t : ℝ) ^ (-1 - 2 * β) * Real.log t
  else (t : ℝ) ^ (2 * (max (α - β - τ) (-ξ - (l : ℝ)) - 1))

theorem gcmAverageRate_def (α β τ ξ : ℝ) (l t : ℕ) :
    gcmAverageRate α β τ ξ l t =
      if α < τ + 1 / 2 ∧ β < ξ + (l : ℝ) + 1 / 2 then (t : ℝ) ^ (-1 - 2 * β)
      else if (α = τ + 1 / 2 ∧ β ≤ ξ + (l : ℝ) + 1 / 2) ∨
          (β = ξ + (l : ℝ) + 1 / 2 ∧ α ≤ τ + 1 / 2) then (t : ℝ) ^ (-1 - 2 * β) * Real.log t
      else (t : ℝ) ^ (2 * (max (α - β - τ) (-ξ - (l : ℝ)) - 1)) := by rfl

/-- Subcritical branch of `gcmAverageRate`. -/
theorem gcmAverageRate_of_subcritical {α β τ ξ : ℝ} {l : ℕ}
    (hα : α < τ + 1 / 2) (hβ : β < ξ + (l : ℝ) + 1 / 2) (t : ℕ) :
    gcmAverageRate α β τ ξ l t = (t : ℝ) ^ (-1 - 2 * β) := by
  rw [gcmAverageRate_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, hβ⟩ h]

/-- Critical and semi-critical branch of `gcmAverageRate`. -/
theorem gcmAverageRate_of_critical {α β τ ξ : ℝ} {l : ℕ}
    (hcrit : (α = τ + 1 / 2 ∧ β ≤ ξ + (l : ℝ) + 1 / 2) ∨
      (β = ξ + (l : ℝ) + 1 / 2 ∧ α ≤ τ + 1 / 2)) (t : ℕ) :
    gcmAverageRate α β τ ξ l t = (t : ℝ) ^ (-1 - 2 * β) * Real.log t := by
  rw [gcmAverageRate_def,
    ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ by rcases hcrit with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith,
    ite_eq_left_iff.mpr fun h ↦ absurd hcrit h]

/-- Double-critical specialization of `gcmAverageRate`. -/
theorem gcmAverageRate_of_double_critical {α β τ ξ : ℝ} {l : ℕ}
    (hα : α = τ + 1 / 2) (hβ : β = ξ + (l : ℝ) + 1 / 2) (t : ℕ) :
    gcmAverageRate α β τ ξ l t = (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) * Real.log t := by
  rw [gcmAverageRate_of_critical (Or.inl ⟨hα, hβ.le⟩) t,
    show -1 - 2 * β = -2 * (ξ + (l : ℝ) + 1) by linarith]

/-- Objective-gap (`l = 1`) double-critical specialization of `gcmAverageRate`. -/
theorem gcmAverageRate_of_double_critical_one {α β τ ξ : ℝ}
    (hα : α = τ + 1 / 2) (hβ : β = ξ + 3 / 2) (t : ℕ) :
    gcmAverageRate α β τ ξ 1 t = (t : ℝ) ^ (-2 * (ξ + 2)) * Real.log t := by
  rw [gcmAverageRate_of_double_critical hα (by push_cast; linarith) t]; congr 2; push_cast; ring

/-- Squared-gradient (`l = 2`) double-critical specialization of `gcmAverageRate`. -/
theorem gcmAverageRate_of_double_critical_two {α β τ ξ : ℝ}
    (hα : α = τ + 1 / 2) (hβ : β = ξ + 5 / 2) (t : ℕ) :
    gcmAverageRate α β τ ξ 2 t = (t : ℝ) ^ (-2 * (ξ + 3)) * Real.log t := by
  rw [gcmAverageRate_of_double_critical hα (by push_cast; linarith) t]; congr 2; push_cast; ring

/-- Supercritical branch of `gcmAverageRate`. -/
theorem gcmAverageRate_of_supercritical {α β τ ξ : ℝ} {l : ℕ}
    (hsup : τ + 1 / 2 < α ∨ ξ + (l : ℝ) + 1 / 2 < β) (t : ℕ) :
    gcmAverageRate α β τ ξ l t = (t : ℝ) ^ (2 * (max (α - β - τ) (-ξ - (l : ℝ)) - 1)) := by
  have hnc : ¬ ((α = τ + 1 / 2 ∧ β ≤ ξ + (l : ℝ) + 1 / 2) ∨
      (β = ξ + (l : ℝ) + 1 / 2 ∧ α ≤ τ + 1 / 2)) := fun h ↦ by
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsup with _ | _ <;> linarith
  rw [gcmAverageRate_def,
    ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ by rcases hsup with h | h <;> linarith,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnc]

/-- Objective-gap (`l = 1`) supercritical specialization of `gcmAverageRate`. -/
theorem gcmAverageRate_of_supercritical_one {α β τ ξ : ℝ}
    (hsup : τ + 1 / 2 < α ∨ ξ + 3 / 2 < β) (t : ℕ) :
    gcmAverageRate α β τ ξ 1 t = (t : ℝ) ^ (2 * (max (α - β - τ) (-ξ - 1) - 1)) := by
  simpa only [Nat.cast_one] using gcmAverageRate_of_supercritical
    (l := 1) (hsup.imp id fun h ↦ by push_cast; linarith) t

/-- Squared-gradient (`l = 2`) supercritical specialization of `gcmAverageRate`. -/
theorem gcmAverageRate_of_supercritical_two {α β τ ξ : ℝ}
    (hsup : τ + 1 / 2 < α ∨ ξ + 5 / 2 < β) (t : ℕ) :
    gcmAverageRate α β τ ξ 2 t = (t : ℝ) ^ (2 * (max (α - β - τ) (-ξ - 2) - 1)) := by
  simpa only [Nat.cast_ofNat] using gcmAverageRate_of_supercritical
    (l := 2) (hsup.imp id fun h ↦ by push_cast; linarith) t

/-- Strict positivity of `gcmAverageRate α β τ ξ l t` for all `2 ≤ t`. -/
theorem gcmAverageRate_pos (α β τ ξ : ℝ) (l : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    0 < gcmAverageRate α β τ ξ l t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht_gt1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  rw [gcmAverageRate_def]; split_ifs
  · exact Real.rpow_pos_of_pos ht_pos _
  · exact mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.log_pos ht_gt1)
  · exact Real.rpow_pos_of_pos ht_pos _

private lemma isTheta_add_of_isBigO_right {f g : ℕ → ℝ}
    (hf : ∀ᶠ t : ℕ in atTop, 0 ≤ f t) (hg : ∀ᶠ t : ℕ in atTop, 0 ≤ g t) (hfg : g =O[atTop] f) :
    (fun t ↦ f t + g t) =Θ[atTop] f := by
  refine ⟨(Asymptotics.isBigO_refl f atTop).add hfg, Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [hf, hg] with t hft hgt
  rw [one_mul, Real.norm_of_nonneg hft, Real.norm_of_nonneg (add_nonneg hft hgt)]; linarith

private lemma isBigO_one_log_nat : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun t : ℕ ↦ Real.log t) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with t ht
  have hlog : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast ht))
  rwa [one_mul, Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (zero_le_one.trans hlog)]

private lemma isBigO_rpow_rpow_nat {a b : ℝ} (hab : a ≤ b) :
    (fun t : ℕ ↦ (t : ℝ) ^ a) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ b) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht1) _)]
  exact Real.rpow_le_rpow_of_exponent_le ht1 hab

private lemma isBigO_mul_log_rpow_nat {a b : ℝ} (hab : a < b) :
    (fun t : ℕ ↦ (t : ℝ) ^ a * Real.log t) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ b) := by
  have hlog : (fun t : ℕ ↦ Real.log t) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (b - a)) :=
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hab)).comp_tendsto tendsto_natCast_atTop_atTop).isBigO
  refine ((Asymptotics.isBigO_refl (fun t : ℕ ↦ (t : ℝ) ^ a) atTop).mul hlog).trans
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  rw [one_mul, ← Real.rpow_add (Nat.cast_pos.mpr (by omega)), add_sub_cancel]

private lemma jacobiWeightedL2Rate_isBigO_rpow_of_lt {α τ b : ℝ}
    (h1 : -1 < b) (h2 : 2 * (α - τ - 1) ≤ b) :
    _root_.Polynomial.jacobiWeightedL2Rate α τ =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ b) := by
  rcases lt_trichotomy α (τ + 1 / 2) with hlt | heq | hgt
  · rw [show _root_.Polynomial.jacobiWeightedL2Rate α τ = fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) from
      funext fun t ↦ by rw [_root_.Polynomial.jacobiWeightedL2Rate_of_lt hlt, Real.rpow_neg_one]]
    exact isBigO_rpow_rpow_nat h1.le
  · rw [show _root_.Polynomial.jacobiWeightedL2Rate α τ =
        fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t from funext fun t ↦ by
      rw [_root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half heq, Real.rpow_neg_one]]
    exact isBigO_mul_log_rpow_nat h1
  · rw [show _root_.Polynomial.jacobiWeightedL2Rate α τ =
        fun t : ℕ ↦ (t : ℝ) ^ (2 * (α - τ - 1)) from
      funext (_root_.Polynomial.jacobiWeightedL2Rate_of_lt_add_half hgt)]
    exact isBigO_rpow_rpow_nat h2

private lemma isTheta_weightedL2Rate_add (a₁ b₁ a₂ b₂ : ℝ) :
    (fun t : ℕ ↦ _root_.Polynomial.jacobiWeightedL2Rate a₁ b₁ t +
        _root_.Polynomial.jacobiWeightedL2Rate a₂ b₂ t) =Θ[atTop]
      fun t : ℕ ↦
        if a₁ < b₁ + 1 / 2 ∧ a₂ < b₂ + 1 / 2 then (t : ℝ) ^ (-1 : ℝ)
        else if (a₁ = b₁ + 1 / 2 ∧ a₂ ≤ b₂ + 1 / 2) ∨ (a₂ = b₂ + 1 / 2 ∧ a₁ ≤ b₁ + 1 / 2) then
          (t : ℝ) ^ (-1 : ℝ) * Real.log t
        else (t : ℝ) ^ (max (2 * (a₁ - b₁ - 1)) (2 * (a₂ - b₂ - 1))) := by
  let R := _root_.Polynomial.jacobiWeightedL2Rate
  change (fun t : ℕ ↦ R a₁ b₁ t + R a₂ b₂ t) =Θ[atTop] _
  have hnn_rpow : ∀ e : ℝ, ∀ᶠ t : ℕ in atTop, 0 ≤ (t : ℝ) ^ e := fun e ↦
    Eventually.of_forall fun t ↦ Real.rpow_nonneg (Nat.cast_nonneg t) e
  have hnn_rate : ∀ a b : ℝ, ∀ᶠ t : ℕ in atTop, 0 ≤ R a b t := fun a b ↦
    (eventually_ge_atTop (2 : ℕ)).mono fun _ ht ↦
      (_root_.Polynomial.jacobiWeightedL2Rate_pos a b ht).le
  have hnn_log : ∀ᶠ t : ℕ in atTop, 0 ≤ (t : ℝ) ^ (-1 : ℝ) * Real.log t :=
    (eventually_ge_atTop (2 : ℕ)).mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) _)
        (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
  have h1_log : (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ)) =O[atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ)) atTop).mul isBigO_one_log_nat
  have hcrit_one : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ = y₁ + 1 / 2 → x₂ ≤ y₂ + 1 / 2 →
      (fun t : ℕ ↦ R x₁ y₁ t + R x₂ y₂ t) =Θ[atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t := fun hx₁ hx₂ ↦ by
    rcases hx₂.lt_or_eq with hlt | heq
    · rw [show (fun t : ℕ ↦ R _ _ t + R _ _ t) =
          fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t + (t : ℝ) ^ (-1 : ℝ) from funext fun t ↦ by
        dsimp [R]; rw [_root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half hx₁,
          _root_.Polynomial.jacobiWeightedL2Rate_of_lt hlt, Real.rpow_neg_one]]
      exact isTheta_add_of_isBigO_right hnn_log (hnn_rpow _) h1_log
    · rw [show (fun t : ℕ ↦ R _ _ t + R _ _ t) =
          fun t : ℕ ↦ (2 : ℝ) * ((t : ℝ) ^ (-1 : ℝ) * Real.log t) from funext fun t ↦ by
        dsimp [R]; rw [_root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half hx₁,
          _root_.Polynomial.jacobiWeightedL2Rate_of_eq_add_half heq, Real.rpow_neg_one]; ring]
      exact (Asymptotics.isTheta_refl _ _).const_mul_left two_ne_zero
  have hdom : ∀ {x₁ y₁ x₂ y₂ : ℝ}, y₁ + 1 / 2 < x₁ → x₂ - y₂ ≤ x₁ - y₁ →
      (fun t : ℕ ↦ R x₁ y₁ t + R x₂ y₂ t) =Θ[atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (2 * (x₁ - y₁ - 1)) := fun {x₁ y₁ x₂ y₂} hx₁ hle ↦ by
    rw [show (fun t : ℕ ↦ R x₁ y₁ t + R x₂ y₂ t) =
        fun t : ℕ ↦ (t : ℝ) ^ (2 * (x₁ - y₁ - 1)) + R x₂ y₂ t from funext fun t ↦ by
      dsimp [R]; rw [_root_.Polynomial.jacobiWeightedL2Rate_of_lt_add_half hx₁]]
    exact isTheta_add_of_isBigO_right (hnn_rpow _) (hnn_rate x₂ y₂)
      (jacobiWeightedL2Rate_isBigO_rpow_of_lt (by linarith) (by linarith))
  have hcomm : (fun t : ℕ ↦ R a₁ b₁ t + R a₂ b₂ t) = fun t : ℕ ↦ R a₂ b₂ t + R a₁ b₁ t :=
    funext fun _ ↦ add_comm _ _
  by_cases hsub : a₁ < b₁ + 1 / 2 ∧ a₂ < b₂ + 1 / 2
  · simp only [hsub]
    rw [show (fun t : ℕ ↦ R a₁ b₁ t + R a₂ b₂ t) =
        fun t : ℕ ↦ (2 : ℝ) * (t : ℝ) ^ (-1 : ℝ) from funext fun t ↦ by
      dsimp [R]; rw [_root_.Polynomial.jacobiWeightedL2Rate_of_lt hsub.1,
        _root_.Polynomial.jacobiWeightedL2Rate_of_lt hsub.2, Real.rpow_neg_one]; ring]
    exact (Asymptotics.isTheta_refl _ _).const_mul_left two_ne_zero
  · by_cases hcrit : (a₁ = b₁ + 1 / 2 ∧ a₂ ≤ b₂ + 1 / 2) ∨ (a₂ = b₂ + 1 / 2 ∧ a₁ ≤ b₁ + 1 / 2)
    · simp only [hsub, hcrit, ↓reduceIte]
      rcases hcrit with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact hcrit_one h1 h2
      · rw [hcomm]; exact hcrit_one h2 h1
    · simp only [hsub, hcrit, ↓reduceIte]
      have hsup : b₁ + 1 / 2 < a₁ ∨ b₂ + 1 / 2 < a₂ := by
        by_contra h; push Not at h
        rcases h.1.lt_or_eq with h1 | h1 <;> rcases h.2.lt_or_eq with h2 | h2
        · exact hsub ⟨h1, h2⟩
        · exact hcrit (Or.inr ⟨h2, h1.le⟩)
        · exact hcrit (Or.inl ⟨h1, h2.le⟩)
        · exact hcrit (Or.inl ⟨h1, h2.le⟩)
      rcases le_total (a₁ - b₁) (a₂ - b₂) with hle | hge
      · rw [max_eq_right (by linarith), hcomm]
        exact hdom (by rcases hsup with _ | _ <;> linarith) hle
      · rw [max_eq_left (by linarith)]
        exact hdom (by rcases hsup with _ | _ <;> linarith) hge

/-- Equivalence of `gcmAverageRate α β τ ξ l` with the rescaled two-edge Jacobi weighted `L²` rate
`t ^ (-2 * β) * (jacobiWeightedL2Rate α τ t + jacobiWeightedL2Rate β (ξ + l) t)`. -/
theorem gcmAverageRate_isTheta_mul_weightedL2Rate (α β τ ξ : ℝ) (l : ℕ) :
    gcmAverageRate α β τ ξ l =Θ[Filter.atTop] fun t : ℕ ↦
      (t : ℝ) ^ (-2 * β) *
        (_root_.Polynomial.jacobiWeightedL2Rate α τ t +
          _root_.Polynomial.jacobiWeightedL2Rate β (ξ + (l : ℝ)) t) := by
  have hsum := isTheta_weightedL2Rate_add α τ β (ξ + (l : ℝ))
  refine Asymptotics.IsTheta.trans (Filter.EventuallyEq.isTheta ?_)
    ((Asymptotics.isTheta_refl (fun t : ℕ ↦ (t : ℝ) ^ (-2 * β)) atTop).mul hsum.symm)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  rw [gcmAverageRate_def]; split_ifs
  · rw [← Real.rpow_add ht_pos]; congr 1; ring
  · rw [← mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring
  · rw [← Real.rpow_add ht_pos]; congr 1
    rcases le_total (α - β - τ) (-ξ - (l : ℝ)) with hle | hge
    · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_left (by linarith)]; ring

/-! ### 2. Interior Localization and Edge-Concentrated GCM Asymptotics -/

private lemma isTheta_inv_eval_neg_one_jacobiPoly_sq {α β : ℝ} (hβ : -1 < β) :
    (fun t : ℕ ↦ (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2) =Θ[atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-2 * β)) := by
  obtain ⟨c, C, hc, hC, hch⟩ := _root_.Polynomial.isTheta_ringChoose_add_nat_of_one_le hβ
  have hsq : ∀ t : ℕ, (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2 =
      ((Ring.choose ((t : ℝ) + β) t) ^ 2)⁻¹ := fun t ↦ by
    rw [_root_.Polynomial.eval_neg_one_jacobiPoly, inv_pow, mul_pow,
      show ((-1 : ℝ) ^ t) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
      one_mul, add_comm β (t : ℝ)]
  refine ⟨Asymptotics.IsBigO.of_bound (c ^ 2)⁻¹ ?_, Asymptotics.IsBigO.of_bound (C ^ 2) ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hcr : 0 < c * (t : ℝ) ^ β := mul_pos hc (Real.rpow_pos_of_pos ht_pos β)
    rw [hsq, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    refine (inv_anti₀ (pow_pos hcr 2) (pow_le_pow_left₀ hcr.le (hch t ht).1 2)).trans_eq ?_
    rw [mul_pow, mul_inv, ← Real.rpow_natCast ((t : ℝ) ^ β) 2, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_neg ht_pos.le]; congr 2; push_cast; ring
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hch_pos : 0 < Ring.choose ((t : ℝ) + β) t :=
      lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos ht_pos β)) (hch t ht).1
    rw [hsq, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      Real.norm_of_nonneg (by positivity)]
    have hinv := inv_anti₀ (pow_pos hch_pos 2) (pow_le_pow_left₀ hch_pos.le (hch t ht).2 2)
    have hpow : (t : ℝ) ^ (-2 * β) = C ^ 2 * ((C * (t : ℝ) ^ β) ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hC.ne'), one_mul,
        ← Real.rpow_natCast ((t : ℝ) ^ β) 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
      congr 1; push_cast; ring
    rw [hpow]; exact mul_le_mul_of_nonneg_left hinv (sq_nonneg C)

private lemma setIntegral_betaSpectralDist_shiftedResidual_eq {L τ ξ α β : ℝ}
    (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (l t : ℕ) :
    ∫ x in Set.Ioo ((L / 2) * (1 + a)) ((L / 2) * (1 + b)),
        ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ) =
      ((L / 2) ^ (ξ + (l : ℝ) + τ + 1) /
          (L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1))) *
        (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2 *
        ∫ u in a..b, (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) *
          ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2 := by
  set cL : ℝ := L / 2; have hcL : 0 < cL := by positivity
  set Z : ℝ := L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1)
  let P : ℝ[X] := Polynomial.shiftedResidualJacobiPoly L α β t
  let J : ℝ[X] := _root_.Polynomial.jacobiPoly ℝ α β t
  let s : Set ℝ := Set.Ioo (cL * (1 + a)) (cL * (1 + b))
  change ∫ x in s, (P.eval x) ^ 2 * x ^ l ∂(ProbabilityTheory.betaSpectralDist L τ ξ) =
    (cL ^ (ξ + (l : ℝ) + τ + 1) / Z) * ((J.eval (-1))⁻¹) ^ 2 *
      ∫ u in a..b, (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) * (J.eval u) ^ 2
  have hsub : s ⊆ Set.Ioo 0 L := fun x hx ↦
    ⟨lt_of_le_of_lt (mul_nonneg hcL.le (by linarith)) hx.1,
     lt_of_lt_of_le hx.2 (by dsimp [cL]; nlinarith)⟩
  have hB : ∫ x in s, (P.eval x) ^ 2 * x ^ l ∂(ProbabilityTheory.betaSpectralDist L τ ξ) =
      Z⁻¹ * ∫ x in s, (x ^ ξ * (L - x) ^ τ) * ((P.eval x) ^ 2 * x ^ l) := by
    rw [← integral_indicator measurableSet_Ioo,
      ProbabilityTheory.integral_betaSpectralDist_eq hL hτ hξ, smul_eq_mul]; congr 1
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        smul_eq_mul]
    · by_cases hx' : x ∈ Set.Ioo 0 L
      · rw [Set.indicator_of_mem hx', Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
          smul_zero]
      · rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hB]
  let φ : ℝ → ℝ := fun u ↦ cL * (1 + u)
  have hφ_img : φ '' Set.Ioo a b = s := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, φ, s]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦ hux ▸ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨x / cL - 1, ⟨?_, ?_⟩, by field_simp [hcL.ne']; ring⟩⟩
    · have h := (div_lt_div_iff_of_pos_right hcL).mpr hx1
      rw [mul_div_cancel_left₀ _ hcL.ne'] at h; linarith
    · have h := (div_lt_div_iff_of_pos_right hcL).mpr hx2
      rw [mul_div_cancel_left₀ _ hcL.ne'] at h; linarith
  have hφ_deriv : ∀ u ∈ Set.Ioo a b, HasDerivWithinAt φ cL (Set.Ioo a b) u := fun u _ ↦
    (((hasDerivAt_id u).const_add 1).const_mul cL).hasDerivWithinAt.congr_deriv (by ring)
  have hφ_inj : Set.InjOn φ (Set.Ioo a b) := fun _ _ _ _ h ↦ by
    linarith [mul_left_cancel₀ hcL.ne' h]
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have h1u : 0 < 1 + u := by linarith [ha, hu.1]
  have hu1 : 0 < 1 - u := by linarith [hb, hu.2]
  have hφ_pow : φ u ^ ξ * φ u ^ l = cL ^ (ξ + (l : ℝ)) * (1 + u) ^ (ξ + (l : ℝ)) := by
    rw [← Real.rpow_natCast (φ u) l, ← Real.rpow_add (mul_pos hcL h1u),
      Real.mul_rpow hcL.le h1u.le]
  have hLφ : (L - φ u) ^ τ = cL ^ τ * (1 - u) ^ τ := by
    rw [show L - φ u = cL * (1 - u) by dsimp [φ, cL]; ring, Real.mul_rpow hcL.le hu1.le]
  have hP : P.eval (φ u) = (J.eval (-1))⁻¹ * J.eval u := by
    dsimp [P, J]; rw [Polynomial.shiftedResidualJacobiPoly_def, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_comp]; congr 2
    simp only [φ, cL, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, _root_.Polynomial.eval_one]
    field_simp [hL.ne']; ring
  have hcL_pow : cL * (cL ^ (ξ + (l : ℝ)) * cL ^ τ) = cL ^ (ξ + (l : ℝ) + τ + 1) := by
    nth_rw 1 [← Real.rpow_one cL]; rw [← mul_assoc, ← Real.rpow_add hcL, ← Real.rpow_add hcL]
    congr 1; ring
  rw [smul_eq_mul, abs_of_pos hcL, hLφ, hP, mul_pow,
    show Z⁻¹ * (cL * (φ u ^ ξ * (cL ^ τ * (1 - u) ^ τ) *
        (((J.eval (-1))⁻¹) ^ 2 * (J.eval u) ^ 2 * φ u ^ l))) =
      Z⁻¹ * ((cL * ((φ u ^ ξ * φ u ^ l) * cL ^ τ)) * ((J.eval (-1))⁻¹) ^ 2 *
        ((1 - u) ^ τ * (J.eval u) ^ 2)) by ring,
    hφ_pow, show cL * ((cL ^ (ξ + (l : ℝ)) * (1 + u) ^ (ξ + (l : ℝ))) * cL ^ τ) =
      (cL * (cL ^ (ξ + (l : ℝ)) * cL ^ τ)) * (1 + u) ^ (ξ + (l : ℝ)) by ring,
    hcL_pow, div_eq_mul_inv]; ring

/-- Interior Nevai localization (`=Θ[Filter.atTop]`): for any `ν` satisfying
`HasEdgeConcentration L τ ξ ν`, `-1 < α`, `-1 < β`, `l : ℕ`, and `ε ∈ (0, L / 2)`, the interior
spectral integral over `[ε, L - ε]` satisfies `=Θ[atTop] (fun t ↦ t ^ (-1 - 2 * β))`. -/
theorem integral_Icc_shiftedResidualJacobiPoly_sq_isTheta {L τ ξ α β : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (hα : -1 < α) (hβ : -1 < β)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (L / 2)) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x in Set.Icc ε (L - ε),
        ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l ∂ν) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β)) := by
  have hL := hν.L_pos; have hτ := hν.τ_gt; have hξ := hν.ξ_gt
  let f : ℕ → ℝ → ℝ := fun t x ↦
    ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l
  let B : Measure ℝ := ProbabilityTheory.betaSpectralDist L τ ξ
  let J : ℕ → ℝ[X] := _root_.Polynomial.jacobiPoly ℝ α β
  change (fun t : ℕ ↦ ∫ x in Set.Icc ε (L - ε), f t x ∂ν) =Θ[atTop] _
  set a : ℝ := -1 + 2 * ε / L; set b : ℝ := 1 - 2 * ε / L
  have ha_gt : -1 < a := by dsimp [a]; linarith [div_pos (mul_pos two_pos hε.1) hL]
  have hb_lt : b < 1 := by dsimp [b]; linarith [div_pos (mul_pos two_pos hε.1) hL]
  have hab : a < b := by
    have hlt : 2 * ε / L < 1 := (div_lt_one hL).mpr (by linarith [hε.2])
    dsimp [a, b]; linarith
  have hLa : (L / 2) * (1 + a) = ε := by dsimp [a]; field_simp [hL.ne']; ring
  have hLb : (L / 2) * (1 + b) = L - ε := by dsimp [b]; field_simp [hL.ne']; ring
  obtain ⟨c₁, C₁, hc₁, _, hsand⟩ :=
    ProbabilityTheory.exists_setIntegral_betaSpectralDist_sandwich hν
  have hν_theta_B : (fun t : ℕ ↦ ∫ x in Set.Icc ε (L - ε), f t x ∂ν) =Θ[atTop]
      (fun t : ℕ ↦ ∫ x in Set.Icc ε (L - ε), f t x ∂B) := by
    have hcont : ∀ t, Continuous (f t) := fun t ↦
      ((Polynomial.shiftedResidualJacobiPoly L α β t).continuous.pow 2).mul (continuous_pow l)
    have hB_nn : ∀ t, 0 ≤ ∫ x in Set.Icc ε (L - ε), f t x ∂B := fun _ ↦
      integral_nonneg_of_ae <| (ae_restrict_iff' measurableSet_Icc).mpr <|
        (ProbabilityTheory.ae_mem_Ioo_betaSpectralDist hL).mono fun _ hx _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg hx.1.le l)
    have hν_nn : ∀ t, 0 ≤ ∫ x in Set.Icc ε (L - ε), f t x ∂ν := fun _ ↦
      integral_nonneg_of_ae <| (ae_restrict_iff' measurableSet_Icc).mpr <|
        (ProbabilityTheory.ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun _ hx _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg hx.1.le l)
    refine ⟨Asymptotics.IsBigO.of_bound C₁ (Eventually.of_forall fun t ↦ ?_),
      Asymptotics.IsBigO.of_bound c₁⁻¹ (Eventually.of_forall fun t ↦ ?_)⟩
    · rw [Real.norm_of_nonneg (hν_nn t), Real.norm_of_nonneg (hB_nn t)]
      exact (hsand _ measurableSet_Icc _ (hcont t) fun _ hx ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg hx.2.1.le l)).2
    · rw [Real.norm_of_nonneg (hB_nn t), Real.norm_of_nonneg (hν_nn t)]
      exact (le_inv_mul_iff₀ hc₁).mpr (hsand _ measurableSet_Icc _ (hcont t) fun _ hx ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg hx.2.1.le l)).1
  have hIcc_eq_Ioo : ∀ t, ∫ x in Set.Icc ε (L - ε), f t x ∂B =
      ∫ x in Set.Ioo ((L / 2) * (1 + a)) ((L / 2) * (1 + b)), f t x ∂B := fun _ ↦ by
    rw [hLa, hLb]; refine setIntegral_congr_set ?_
    have habs : B ≪ volume := by
      dsimp [B]; rw [ProbabilityTheory.betaSpectralDist_eq_withDensity hL]
      exact withDensity_absolutelyContinuous _ _
    have hε0 : ∀ᵐ x ∂B, x ≠ ε := ae_iff.mpr <| by
      rw [show {x : ℝ | ¬ x ≠ ε} = {ε} by ext x; simp]
      exact habs (measure_singleton ε)
    have hLε0 : ∀ᵐ x ∂B, x ≠ L - ε := ae_iff.mpr <| by
      rw [show {x : ℝ | ¬ x ≠ L - ε} = {L - ε} by ext x; simp]
      exact habs (measure_singleton (L - ε))
    filter_upwards [hε0, hLε0] with x hx1 hx2
    exact ⟨fun hx ↦ ⟨lt_of_le_of_ne hx.1 hx1.symm, lt_of_le_of_ne hx.2 hx2⟩,
      fun hx ↦ ⟨hx.1.le, hx.2.le⟩⟩
  let ratio : ℝ → ℝ := fun u ↦ (1 - u) ^ (τ - α) * (1 + u) ^ (ξ + (l : ℝ) - β)
  have hcont_w : ∀ r₁ r₂ : ℝ, ContinuousOn (fun u : ℝ ↦ (1 - u) ^ r₁ * (1 + u) ^ r₂)
      (Set.Icc a b) := fun r₁ r₂ u hu ↦
    (((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (show (1 : ℝ) - u ≠ 0 by linarith [hb_lt, hu.2]))).mul
      ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (show (1 : ℝ) + u ≠ 0 by linarith [ha_gt, hu.1])))).continuousWithinAt
  obtain ⟨umin, humin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ (hcont_w _ _)
  obtain ⟨umax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ (hcont_w _ _)
  have hm_pos : 0 < ratio umin := mul_pos (Real.rpow_pos_of_pos (by linarith [hb_lt, humin.2]) _)
    (Real.rpow_pos_of_pos (by linarith [ha_gt, humin.1]) _)
  have hint_w : ∀ r₁ r₂ : ℝ, ∀ t, IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ r₁ * (1 + u) ^ r₂ * ((J t).eval u) ^ 2) volume a b := fun r₁ r₂ t ↦
    (((hcont_w r₁ r₂).mul ((J t).continuous.pow 2).continuousOn).mono
      (Set.uIcc_of_le hab.le).le).intervalIntegrable
  have hw_nn : ∀ r₁ r₂ : ℝ, ∀ t, ∀ u ∈ Set.Icc a b,
      0 ≤ (1 - u) ^ r₁ * (1 + u) ^ r₂ * ((J t).eval u) ^ 2 := fun _ _ _ u hu ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hb_lt, hu.2]) _)
      (Real.rpow_nonneg (by linarith [ha_gt, hu.1]) _)) (sq_nonneg _)
  have hweight_eq : ∀ t, ∀ u ∈ Set.Icc a b,
      (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) * ((J t).eval u) ^ 2 =
      ratio u * ((1 - u) ^ α * (1 + u) ^ β * ((J t).eval u) ^ 2) := fun _ u hu ↦ by
    have h1 : (1 - u) ^ (τ - α) * (1 - u) ^ α = (1 - u) ^ τ := by
      rw [← Real.rpow_add (by linarith [hb_lt, hu.2]), sub_add_cancel]
    have h2 : (1 + u) ^ (ξ + (l : ℝ) - β) * (1 + u) ^ β = (1 + u) ^ (ξ + (l : ℝ)) := by
      rw [← Real.rpow_add (by linarith [ha_gt, hu.1]), sub_add_cancel]
    dsimp [ratio]; rw [← h1, ← h2]; ring
  have hnn_int : ∀ r₁ r₂ : ℝ, ∀ t, 0 ≤ ∫ u in a..b,
      (1 - u) ^ r₁ * (1 + u) ^ r₂ * ((J t).eval u) ^ 2 := fun r₁ r₂ t ↦
    intervalIntegral.integral_nonneg hab.le (hw_nn r₁ r₂ t)
  have hJ_theta : (fun t : ℕ ↦ ∫ u in a..b,
      (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) * ((J t).eval u) ^ 2) =Θ[atTop]
      (fun t : ℕ ↦ ((t : ℝ))⁻¹) := by
    refine Asymptotics.IsTheta.trans ⟨Asymptotics.IsBigO.of_bound (ratio umax)
        (Eventually.of_forall fun t ↦ ?_),
      Asymptotics.IsBigO.of_bound (ratio umin)⁻¹ (Eventually.of_forall fun t ↦ ?_)⟩
      (_root_.Polynomial.integral_jacobiWeight_mul_Icc_isTheta hα hβ ha_gt hab hb_lt).1
    · rw [Real.norm_of_nonneg (hnn_int _ _ t), Real.norm_of_nonneg (hnn_int _ _ t),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le (hint_w _ _ t) ((hint_w _ _ t).const_mul _)
        fun u hu ↦ (hweight_eq t u hu) ▸ mul_le_mul_of_nonneg_right (hmax hu) (hw_nn _ _ t u hu)
    · rw [Real.norm_of_nonneg (hnn_int _ _ t), Real.norm_of_nonneg (hnn_int _ _ t),
        le_inv_mul_iff₀ hm_pos, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le ((hint_w _ _ t).const_mul _) (hint_w _ _ t)
        fun u hu ↦ (hweight_eq t u hu) ▸ mul_le_mul_of_nonneg_right (hmin hu) (hw_nn _ _ t u hu)
  let K : ℝ := (L / 2) ^ (ξ + (l : ℝ) + τ + 1) /
      (L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1))
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos (Real.rpow_pos_of_pos hL _)
      (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith)))
  have hB_eq : (fun t : ℕ ↦ ∫ x in Set.Icc ε (L - ε), f t x ∂B) =
      fun t : ℕ ↦ K * (((J t).eval (-1))⁻¹) ^ 2 *
        ∫ u in a..b, (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) * ((J t).eval u) ^ 2 :=
    funext fun t ↦ (hIcc_eq_Ioo t).trans
      (setIntegral_betaSpectralDist_shiftedResidual_eq hL hτ hξ ha_gt.le hab.le hb_lt.le l t)
  have hprod : (fun t : ℕ ↦ (t : ℝ) ^ (-2 * β) * ((t : ℝ))⁻¹) =ᶠ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    rw [← Real.rpow_neg_one (t : ℝ), ← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; congr 1; ring
  refine hν_theta_B.trans ?_; rw [hB_eq]
  exact (((isTheta_inv_eval_neg_one_jacobiPoly_sq (α := α) hβ).const_mul_left hK.ne').mul
    hJ_theta).trans hprod.isTheta

/-- Interior Nevai localization (`=O[Filter.atTop]`): the interior spectral integral over
`[ε, L - ε]` (`ε ∈ (0, L / 2)`) is `O(t ^ (-1 - 2 * β))`. -/
theorem integral_Icc_shiftedResidualJacobiPoly_sq_isBigO {L τ ξ α β : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (hα : -1 < α) (hβ : -1 < β)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (L / 2)) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x in Set.Icc ε (L - ε),
        ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l ∂ν) =O[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-1 - 2 * β)) :=
  (integral_Icc_shiftedResidualJacobiPoly_sq_isTheta hν hα hβ hε l).isBigO

/-- Two-sided `Θ`-asymptotics on `betaSpectralDist`: for `0 < L`, `-1 < τ`, `-1 < ξ`, `-1 < α`,
`-1 < β`, and `l : ℕ`, the spectral moment integral of `shiftedResidualJacobiPoly L α β t` against
`x ^ l d(betaSpectralDist L τ ξ)` is `Θ(gcmAverageRate α β τ ξ l t)`. -/
theorem integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
    {L τ ξ α β : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ) (hα : -1 < α) (hβ : -1 < β)
    (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) =Θ[Filter.atTop]
      gcmAverageRate α β τ ξ l := by
  let f : ℕ → ℝ → ℝ := fun t x ↦
    ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l
  let B : Measure ℝ := ProbabilityTheory.betaSpectralDist L τ ξ
  let K : ℝ := (L / 2) ^ (ξ + (l : ℝ) + τ + 1) /
      (L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1))
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos (Real.rpow_pos_of_pos hL _)
      (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith)))
  have hB_eq : (fun t : ℕ ↦ ∫ x, f t x ∂B) =
      fun t : ℕ ↦ K * (((_root_.Polynomial.jacobiPoly ℝ α β t).eval (-1))⁻¹) ^ 2 *
        ∫ u in (-1 : ℝ)..1, (1 - u) ^ τ * (1 + u) ^ (ξ + (l : ℝ)) *
          ((_root_.Polynomial.jacobiPoly ℝ α β t).eval u) ^ 2 := funext fun t ↦ by
    have hset : ∫ x, f t x ∂B =
        ∫ x in Set.Ioo ((L / 2) * (1 + (-1))) ((L / 2) * (1 + 1)), f t x ∂B := by
      rw [show (L / 2) * (1 + (-1 : ℝ)) = 0 by ring, show (L / 2) * (1 + (1 : ℝ)) = L by ring,
        ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae <|
        (ProbabilityTheory.ae_mem_Ioo_betaSpectralDist hL).mono fun _ hx ↦ by
          rw [Set.indicator_of_mem hx]
    exact hset.trans <|
      setIntegral_betaSpectralDist_shiftedResidual_eq hL hτ hξ le_rfl (by norm_num) le_rfl l t
  have hξl : -1 < ξ + (l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hJ := (_root_.Polynomial.integral_jacobiWeight_mul_jacobiPoly_sq_isTheta hα hβ hτ hξl).1
  have hN := (isTheta_inv_eval_neg_one_jacobiPoly_sq (α := α) hβ).const_mul_left hK.ne'
  change (fun t : ℕ ↦ ∫ x, f t x ∂B) =Θ[atTop] _; rw [hB_eq]
  exact (hN.mul hJ).trans (gcmAverageRate_isTheta_mul_weightedL2Rate α β τ ξ l).symm

/-- Two-sided `Θ`-asymptotics on general edge-concentrated spectral measures. -/
theorem integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta {L τ ξ α β : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (hα : -1 < α) (hβ : -1 < β) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly L α β t).eval x) ^ 2 * x ^ l ∂ν)
      =Θ[Filter.atTop] gcmAverageRate α β τ ξ l :=
  ProbabilityTheory.isTheta_of_betaSpectralDist hν
    (fun t ↦ ((Polynomial.shiftedResidualJacobiPoly L α β t).continuous.pow 2).mul
      (continuous_pow l))
    (fun _ _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 l))
    (integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
      hν.L_pos hν.τ_gt hν.ξ_gt hα hβ l)

/-- End-to-end random SPD quadratic convergence rates for GCM: expected objective gap (`l = 1`),
squared gradient norm (`l = 2`), and squared iterate distance (`l = 0`). -/
theorem expected_gcmIter_averageCase_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ} (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ} (hR : R ≠ 0)
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L τ ξ α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ gcmIter (H ω) (xStar ω) L α β (x₀ ω) t
    ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
        =Θ[Filter.atTop] gcmAverageRate α β τ ξ 1) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] gcmAverageRate α β τ ξ 2) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] gcmAverageRate α β τ ξ 0) := by
  intro x
  let P : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly L α β
  let ν := ProbabilityTheory.expectedSpectralDist hd H hH
  have hdR_ne : (d : ℝ) * R ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero 2 hR)
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  have hx_poly : ∀ t ω, x t ω - xStar ω =
      _root_.Polynomial.aeval (H ω).toEuclideanLin (P t) (x₀ ω - xStar ω) := fun t ω ↦
    gcmIter_eq_aeval_shiftedResidualJacobiPoly (H ω) (xStar ω) hν.L_pos hα hβ (x₀ ω) t
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2 / 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 1 ∂ν from
      funext fun t ↦ by
        simp only [quadObj_at_xStar, sub_zero, pow_one]
        exact ProbabilityTheory.expected_quadObj_eq hd hH hH_meas x t (P t) (hx_poly t) hv_meas
          hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta hν hα hβ 1).const_mul_left
      (div_ne_zero hdR_ne two_ne_zero)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 2 ∂ν from
      funext fun t ↦ ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas x t (P t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta hν hα hβ 2).const_mul_left hdR_ne
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((P t).eval lam) ^ 2 * lam ^ 0 ∂ν from
      funext fun t ↦ by
        simp only [pow_zero, mul_one]
        exact ProbabilityTheory.expected_sq_norm_sub_eq hd hH hH_meas x t (P t) (hx_poly t)
          hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta hν hα hβ 0).const_mul_left hdR_ne

end Optimization

/-! ### 3. Counterexamples for Critical, Semi-Critical, and Oscillatory Regimes -/

section GcmRateCounterexamples

open Optimization

private lemma integral_betaSpectralDist_one_zero_zero (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.betaSpectralDist 1 0 0) = ∫ x in (0 : ℝ)..1, f x := by
  have hbeta11 : _root_.ProbabilityTheory.beta 1 1 = 1 := by
    rw [_root_.ProbabilityTheory.beta, Real.Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.Gamma_two]; norm_num
  rw [ProbabilityTheory.integral_betaSpectralDist_eq zero_lt_one (by norm_num) (by norm_num),
    show (0 : ℝ) + 1 = 1 by ring, hbeta11, Real.one_rpow, mul_one, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [Real.rpow_zero]

private lemma not_rpow_mul_log_isBigO_rpow (e : ℝ) :
    ¬ ((fun t : ℕ ↦ (t : ℝ) ^ e * Real.log t) =O[atTop] fun t : ℕ ↦ (t : ℝ) ^ e) := fun hO ↦ by
  have hlogO : (fun t : ℕ ↦ Real.log t) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ((Asymptotics.isBigO_refl (fun t : ℕ ↦ (t : ℝ) ^ (-e)) atTop).mul hO).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      rw [← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (by omega)), neg_add_cancel,
        Real.rpow_zero, one_mul]
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), neg_add_cancel, Real.rpow_zero]
  obtain ⟨C, hC⟩ := hlogO.bound
  have hgt : ∀ᶠ t : ℕ in atTop, C < Real.log t :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C
  obtain ⟨t, ht1, ht2, ht3⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hC.and hgt)).exists
  rw [Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr ht1)),
    Real.norm_of_nonneg zero_le_one, mul_one] at ht2
  linarith

/-- Double-critical counterexample: at `L = 1`, `τ = -1 / 2`, `ξ = -1 / 2`, `α = 0`, `β = 1`
(`α = τ + 1 / 2 ∧ β = ξ + 3 / 2`), the GCM objective-gap spectral integral is
`Θ(t ^ (-3) * Real.log t)` rather than `O(t ^ (-2 * (ξ + 2) * Real.log t))`. -/
theorem gcm_critical_paper_exp_typo_counterexample :
    let τ : ℝ := -(1 / 2 : ℝ); let ξ : ℝ := -(1 / 2 : ℝ);
    let α : ℝ := 0; let β : ℝ := 1;
    ProbabilityTheory.HasEdgeConcentration 1 τ ξ (ProbabilityTheory.betaSpectralDist 1 τ ξ) ∧
      α = τ + 1 / 2 ∧ β = ξ + 3 / 2 ∧
      ((fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 α β t).eval x) ^ 2 * x
          ∂(ProbabilityTheory.betaSpectralDist 1 τ ξ)) =Θ[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-3 : ℝ) * Real.log t) ∧
      ¬ ((fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 α β t).eval x) ^ 2 * x
          ∂(ProbabilityTheory.betaSpectralDist 1 τ ξ)) =O[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2) * Real.log t)) := by
  intro τ ξ α β
  have hB := ProbabilityTheory.betaSpectralDist_hasEdgeConcentration (L := 1) (τ := τ) (ξ := ξ)
    zero_lt_one (by norm_num [τ]) (by norm_num [ξ])
  have hth : (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 α β t).eval x) ^ 2 * x
      ∂(ProbabilityTheory.betaSpectralDist 1 τ ξ)) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-3 : ℝ) * Real.log t := by
    have h1 := integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
      (L := 1) (τ := τ) (ξ := ξ) (α := α) (β := β) zero_lt_one (by norm_num [τ])
      (by norm_num [ξ]) (by norm_num [α]) (by norm_num [β]) 1
    simp only [pow_one] at h1
    rwa [show gcmAverageRate α β τ ξ 1 = fun t : ℕ ↦ (t : ℝ) ^ (-3 : ℝ) * Real.log t from
      funext fun t ↦ by
        rw [gcmAverageRate_of_double_critical_one (by norm_num [α, τ]) (by norm_num [β, ξ])]
        norm_num [ξ]] at h1
  refine ⟨hB, by norm_num [α, τ], by norm_num [β, ξ], hth, fun hO ↦ ?_⟩
  have hpowO : (fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2) * Real.log t)) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-3 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have hlog : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast ht))
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht1) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht1) _)]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [ξ]; linarith)
  exact not_rpow_mul_log_isBigO_rpow (-3) (hth.2.trans (hO.trans hpowO))

/-- Semi-critical counterexample: at `L = 1`, `τ = -1 / 2`, `ξ = 0`, `α = 0`, `β = 0`
(`α = τ + 1 / 2` and `β < ξ + 3 / 2`), neither strict subcriticality nor double criticality holds,
`2 * (max (α - β - τ) (-ξ - 1) - 1) = -1`, yet the GCM objective-gap spectral integral is
`Θ(t⁻¹ * Real.log t)` and not `O(t⁻¹)`. -/
theorem gcm_semicritical_missing_log_counterexample :
    let τ : ℝ := -(1 / 2 : ℝ); let ξ : ℝ := 0;
    let α : ℝ := 0; let β : ℝ := 0;
    ProbabilityTheory.HasEdgeConcentration 1 τ ξ (ProbabilityTheory.betaSpectralDist 1 τ ξ) ∧
      ¬ (α < τ + 1 / 2 ∧ β < ξ + 3 / 2) ∧
      ¬ (α = τ + 1 / 2 ∧ β = ξ + 3 / 2) ∧
      2 * (max (α - β - τ) (-ξ - 1) - 1) = -1 ∧
      ((fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 α β t).eval x) ^ 2 * x
          ∂(ProbabilityTheory.betaSpectralDist 1 τ ξ)) =Θ[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t) ∧
      ¬ ((fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 α β t).eval x) ^ 2 * x
          ∂(ProbabilityTheory.betaSpectralDist 1 τ ξ)) =O[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ)) := by
  intro τ ξ α β
  have hB := ProbabilityTheory.betaSpectralDist_hasEdgeConcentration (L := 1) (τ := τ) (ξ := ξ)
    zero_lt_one (by norm_num [τ]) (by norm_num [ξ])
  have hth : (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 α β t).eval x) ^ 2 * x
      ∂(ProbabilityTheory.betaSpectralDist 1 τ ξ)) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t := by
    have h1 := integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
      (L := 1) (τ := τ) (ξ := ξ) (α := α) (β := β) zero_lt_one (by norm_num [τ])
      (by norm_num [ξ]) (by norm_num [α]) (by norm_num [β]) 1
    simp only [pow_one] at h1
    rwa [show gcmAverageRate α β τ ξ 1 = fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ) * Real.log t from
      funext fun t ↦ by
        rw [gcmAverageRate_of_critical (Or.inl ⟨by norm_num [α, τ], by norm_num [β, ξ]⟩)]
        norm_num [β]] at h1
  exact ⟨hB, by norm_num [α, τ], by norm_num [β, ξ], by norm_num [α, β, τ, ξ], hth,
    fun hO ↦ not_rpow_mul_log_isBigO_rpow (-1) (hth.2.trans hO)⟩

private lemma shiftedResidualJacobiPoly_02_window_conc :
    ∀ ε > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t : ℕ in Filter.atTop,
      (∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-2 : ℝ)),
          ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).eval x) ^ 2 * x) +
        (∫ x in (min 1 (δ⁻¹ * (t : ℝ) ^ (-2 : ℝ)))..1,
          ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).eval x) ^ 2 * x) ≤
        ε * (t : ℝ) ^ (-4 : ℝ) := by
  let P : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly 1 0 2
  let J : ℕ → ℝ[X] := _root_.Polynomial.jacobiPoly ℝ 0 2
  obtain ⟨c_ch, _, hc_ch, _, hch⟩ :=
    _root_.Polynomial.isTheta_ringChoose_add_nat_of_one_le (β := (2 : ℝ)) (by norm_num)
  obtain ⟨C_left, hC_left, hbd_left⟩ :=
    _root_.Polynomial.abs_eval_jacobiPoly_le_of_ge_neg_half_left (α := (0 : ℝ)) (β := (2 : ℝ))
      (by norm_num) (by norm_num)
  obtain ⟨c_ext, C_ext, hc_ext, hC_ext, hbd_ext⟩ :=
    _root_.Polynomial.abs_eval_jacobiPoly_le_rpow_one_sub_of_ge_neg_half (α := (2 : ℝ))
      (β := (0 : ℝ)) (by norm_num) (by norm_num)
  have h2_bigO : (fun t : ℕ ↦ ∫ x in (0 : ℝ)..1, ((P t).eval x) ^ 2 * x ^ 2) =O[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-5 : ℝ) := by
    have h := (integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
      (L := 1) (τ := 0) (ξ := 0) (α := 0) (β := 2) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 2).1
    rwa [show (fun t : ℕ ↦ ∫ x, ((P t).eval x) ^ 2 * x ^ 2
          ∂(ProbabilityTheory.betaSpectralDist 1 0 0)) =
        fun t ↦ ∫ x in (0 : ℝ)..1, ((P t).eval x) ^ 2 * x ^ 2 from
        funext fun _ ↦ integral_betaSpectralDist_one_zero_zero _,
      show gcmAverageRate 0 2 0 0 2 = fun t : ℕ ↦ (t : ℝ) ^ (-5 : ℝ) from funext fun t ↦ by
        rw [gcmAverageRate_of_subcritical (by norm_num) (by norm_num)]; norm_num] at h
  obtain ⟨C₂, hC₂⟩ := h2_bigO.bound
  have hP_eval : ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ,
      |(P t).eval x| ≤ c_ch⁻¹ * (t : ℝ) ^ (-2 : ℝ) * |(J t).eval (2 * x - 1)| := fun t ht x ↦ by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hch_lo := (hch t ht).1
    have habs_neg1 : c_ch * (t : ℝ) ^ (2 : ℝ) ≤ |(J t).eval (-1)| := by
      dsimp [J]; rw [_root_.Polynomial.eval_neg_one_jacobiPoly, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, add_comm (2 : ℝ) (t : ℝ),
        abs_of_pos (lt_of_lt_of_le (mul_pos hc_ch (Real.rpow_pos_of_pos ht_pos 2)) hch_lo)]
      exact hch_lo
    dsimp [P, J]; rw [Polynomial.shiftedResidualJacobiPoly_def, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_comp, _root_.Polynomial.eval_sub,
      _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_one, div_one, abs_mul, abs_inv]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (inv_anti₀ (mul_pos hc_ch (Real.rpow_pos_of_pos ht_pos 2)) habs_neg1).trans_eq ?_
    rw [mul_inv, ← Real.rpow_neg ht_pos.le]
  let M₀ : ℝ := C_left / c_ch; have hM₀ : 0 < M₀ := div_pos hC_left hc_ch
  have hnear : ∀ t : ℕ, 1 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ((P t).eval x) ^ 2 ≤ M₀ ^ 2 :=
    fun t ht x hx ↦ by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have h1 := (hP_eval t ht x).trans <| mul_le_mul_of_nonneg_left
        (hbd_left t ht _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by positivity)
      have h2 : c_ch⁻¹ * (t : ℝ) ^ (-2 : ℝ) * (C_left * (t : ℝ) ^ (2 : ℝ)) = M₀ := by
        rw [show c_ch⁻¹ * (t : ℝ) ^ (-2 : ℝ) * (C_left * (t : ℝ) ^ (2 : ℝ)) =
            M₀ * ((t : ℝ) ^ (-2 : ℝ) * (t : ℝ) ^ (2 : ℝ)) by dsimp [M₀]; ring,
          ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans_eq h2) 2
  let K_ext : ℝ := (C_ext / c_ch) ^ 2 * (2 : ℝ) ^ (-(5 / 2 : ℝ))
  have hK_ext : 0 < K_ext := by positivity
  have hext_left : ∀ t : ℕ, 1 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      c_ext ^ 2 / (4 * (t : ℝ) ^ 2) ≤ x →
        ((P t).eval x) ^ 2 * x ≤ K_ext * (t : ℝ) ^ (-5 : ℝ) * x ^ (-(3 / 2 : ℝ)) :=
    fun t ht x hx hx_ge ↦ by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
      have h1y : c_ext ^ 2 / (2 * (t : ℝ) ^ 2) ≤ 1 - (1 - 2 * x) := by
        rw [show 1 - (1 - 2 * x) = 2 * x by ring]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (t : ℝ) ^ 2)).mp hx_ge
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ) ^ 2)).mpr (by linarith)
      have hsym : |(J t).eval (2 * x - 1)| =
          |(_root_.Polynomial.jacobiPoly ℝ 2 0 t).eval (1 - 2 * x)| := by
        dsimp [J]
        rw [show 2 * x - 1 = -(1 - 2 * x) by ring, _root_.Polynomial.jacobiPoly_eval_neg,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hbd := hbd_ext t ht (1 - 2 * x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ h1y
      rw [show 1 - (1 - 2 * x) = 2 * x by ring,
        show -((2 : ℝ) / 2 + 1 / 4) = -(5 / 4 : ℝ) by norm_num] at hbd
      have hP1 : |(P t).eval x| ≤
          (C_ext / c_ch) * (2 * x) ^ (-(5 / 4 : ℝ)) * (t : ℝ) ^ (-(5 / 2 : ℝ)) := by
        refine (((hP_eval t ht x).trans_eq (by rw [hsym])).trans
          (mul_le_mul_of_nonneg_left hbd (by positivity))).trans_eq ?_
        have hp : (t : ℝ) ^ (-2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ)) =
            (t : ℝ) ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; norm_num
        rw [show c_ch⁻¹ * (t : ℝ) ^ (-2 : ℝ) *
            (C_ext * (2 * x) ^ (-(5 / 4 : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ))) =
            (C_ext / c_ch) * (2 * x) ^ (-(5 / 4 : ℝ)) *
              ((t : ℝ) ^ (-2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ))) by ring, hp]
      have hP2 : ((P t).eval x) ^ 2 ≤
          ((C_ext / c_ch) * (2 * x) ^ (-(5 / 4 : ℝ)) * (t : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP1 2
      refine (mul_le_mul_of_nonneg_right hP2 hx_pos.le).trans_eq ?_
      have h2x_sq : ((2 * x) ^ (-(5 / 4 : ℝ))) ^ 2 =
          (2 : ℝ) ^ (-(5 / 2 : ℝ)) * x ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show -(5 / 4 : ℝ) * (2 : ℕ) = -(5 / 2 : ℝ) by norm_num,
          Real.mul_rpow zero_le_two hx_pos.le]
      have ht_sq : ((t : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 = (t : ℝ) ^ (-5 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; norm_num
      have hx_add : x ^ (-(5 / 2 : ℝ)) * x = x ^ (-(3 / 2 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos]; congr 1; norm_num
      rw [show ((C_ext / c_ch) * (2 * x) ^ (-(5 / 4 : ℝ)) * (t : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 * x =
          (C_ext / c_ch) ^ 2 * ((2 * x) ^ (-(5 / 4 : ℝ))) ^ 2 *
            ((t : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 * x by ring,
        h2x_sq, ht_sq, show (C_ext / c_ch) ^ 2 *
          ((2 : ℝ) ^ (-(5 / 2 : ℝ)) * x ^ (-(5 / 2 : ℝ))) * (t : ℝ) ^ (-5 : ℝ) * x =
          K_ext * (t : ℝ) ^ (-5 : ℝ) * (x ^ (-(5 / 2 : ℝ)) * x) by dsimp [K_ext]; ring, hx_add]
  intro ε hε
  let δ : ℝ := min (1 / 2)
    (min (Real.sqrt (ε / (2 * M₀ ^ 2))) (min (c_ext ^ 2 / 4)⁻¹ ((ε / (6 * K_ext)) ^ 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr (by positivity))
    (lt_min (inv_pos.mpr (by positivity : (0 : ℝ) < c_ext ^ 2 / 4))
      (by positivity : (0 : ℝ) < (ε / (6 * K_ext)) ^ 2)))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, ?_⟩
  have hδ_sq_le : δ ^ 2 * (M₀ ^ 2 / 2) ≤ ε / 4 := by
    have h2 : δ ^ 2 ≤ ε / (2 * M₀ ^ 2) :=
      (pow_le_pow_left₀ hδ_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by field_simp [hM₀.ne']; ring)
  have hδ_inv_ge : c_ext ^ 2 / 4 ≤ δ⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hδ_pos
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_sqrt_le : 2 * K_ext * δ ^ (1 / 2 : ℝ) ≤ ε / 3 := by
    have h2 : δ ^ (1 / 2 : ℝ) ≤ ε / (6 * K_ext) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq <| by
      field_simp [hK_ext.ne']; ring
  have hev_small : ∀ᶠ t : ℕ in atTop, δ⁻¹ * (t : ℝ) ^ (-2 : ℝ) < 1 / 2 := by
    have htend : Tendsto (fun t : ℕ ↦ δ⁻¹ * (t : ℝ) ^ (-2 : ℝ)) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul δ⁻¹
    exact htend.eventually (gt_mem_nhds (by norm_num))
  have hev_R : ∀ᶠ t : ℕ in atTop, 2 * max C₂ 0 * ((t : ℝ))⁻¹ ≤ ε / 3 := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * max C₂ 0)
    rw [mul_zero] at h0
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev_small, hC₂, hev_R] with t ht hsmall hC₂t hRe
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht2_pos : (0 : ℝ) < (t : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ha_le : δ * (t : ℝ) ^ (-2 : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (hδ_lt1.le.trans ((one_lt_inv₀ hδ_pos).mpr hδ_lt1).le)
      ht2_pos.le).trans hsmall.le
  rw [min_eq_right (hsmall.trans (by norm_num)).le]
  let g : ℝ → ℝ := fun x ↦ ((P t).eval x) ^ 2 * x
  have hg_cont : Continuous g := ((P t).continuous.pow 2).mul continuous_id
  have hB1 : ∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-2 : ℝ)), g x ≤ (ε / 4) * (t : ℝ) ^ (-4 : ℝ) := by
    have hmono : ∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-2 : ℝ)), g x ≤
        ∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-2 : ℝ)), M₀ ^ 2 * x :=
      intervalIntegral.integral_mono_on (by positivity) (hg_cont.intervalIntegrable _ _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (hnear t ht x ⟨hx.1, hx.2.trans ha_le⟩) hx.1
    have hval : ∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-2 : ℝ)), M₀ ^ 2 * x =
        (δ ^ 2 * (M₀ ^ 2 / 2)) * (t : ℝ) ^ (-4 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero,
        mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-2 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show (-2 : ℝ) * (2 : ℕ) = -4 by norm_num]; ring
    exact hmono.trans (hval.trans_le (mul_le_mul_of_nonneg_right hδ_sq_le (by positivity)))
  have hsplit : ∫ x in (δ⁻¹ * (t : ℝ) ^ (-2 : ℝ))..1, g x =
      (∫ x in (δ⁻¹ * (t : ℝ) ^ (-2 : ℝ))..(1 / 2 : ℝ), g x) + (∫ x in (1 / 2 : ℝ)..1, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _)).symm
  have hB2 : ∫ x in (δ⁻¹ * (t : ℝ) ^ (-2 : ℝ))..(1 / 2 : ℝ), g x ≤
      (ε / 3) * (t : ℝ) ^ (-4 : ℝ) := by
    set b0 : ℝ := δ⁻¹ * (t : ℝ) ^ (-2 : ℝ)
    have hb0_pos : 0 < b0 := by dsimp [b0]; positivity
    have h0_notin : (0 : ℝ) ∉ Set.uIcc b0 (1 / 2) := fun hmem ↦ by
      rw [Set.uIcc_of_le hsmall.le] at hmem; linarith [hmem.1]
    have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ K_ext * (t : ℝ) ^ (-5 : ℝ) *
        x ^ (-(3 / 2 : ℝ))) volume b0 (1 / 2) :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_notin)).const_mul _
    have hmono : ∫ x in b0..(1 / 2 : ℝ), g x ≤
        ∫ x in b0..(1 / 2 : ℝ), K_ext * (t : ℝ) ^ (-5 : ℝ) * x ^ (-(3 / 2 : ℝ)) :=
      intervalIntegral.integral_mono_on hsmall.le (hg_cont.intervalIntegrable _ _) hint_rpow
        fun x hx ↦ hext_left t ht x ⟨hb0_pos.le.trans hx.1, hx.2⟩ <| by
          have hc_le : c_ext ^ 2 / (4 * (t : ℝ) ^ 2) ≤ b0 := by
            rw [show c_ext ^ 2 / (4 * (t : ℝ) ^ 2) = (c_ext ^ 2 / 4) * (t : ℝ) ^ (-2 : ℝ) by
              rw [Real.rpow_neg ht_pos.le, show (t : ℝ) ^ (2 : ℝ) = (t : ℝ) ^ (2 : ℕ) from
                Real.rpow_natCast _ 2]; ring]
            exact mul_le_mul_of_nonneg_right hδ_inv_ge ht2_pos.le
          exact hc_le.trans hx.1
    have hcalc : ∫ x in b0..(1 / 2 : ℝ), K_ext * (t : ℝ) ^ (-5 : ℝ) * x ^ (-(3 / 2 : ℝ)) ≤
        (2 * K_ext * δ ^ (1 / 2 : ℝ)) * (t : ℝ) ^ (-4 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0_notin⟩),
        show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
      have hfrac : ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) - b0 ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) ≤
          2 * b0 ^ (-(1 / 2 : ℝ)) := by
        have h12_nn : 0 ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        linarith [show ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) - b0 ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) =
          2 * b0 ^ (-(1 / 2 : ℝ)) - 2 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) by ring]
      have hb0_pow : b0 ^ (-(1 / 2 : ℝ)) = δ ^ (1 / 2 : ℝ) * (t : ℝ) := by
        dsimp [b0]; rw [Real.mul_rpow (inv_pos.mpr hδ_pos).le ht2_pos.le, Real.inv_rpow hδ_pos.le,
          ← Real.rpow_neg hδ_pos.le, neg_neg, ← Real.rpow_mul ht_pos.le,
          show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hfin : K_ext * (t : ℝ) ^ (-5 : ℝ) * (2 * b0 ^ (-(1 / 2 : ℝ))) =
          (2 * K_ext * δ ^ (1 / 2 : ℝ)) * (t : ℝ) ^ (-4 : ℝ) := by
        have ht51 : (t : ℝ) ^ (-5 : ℝ) * (t : ℝ) = (t : ℝ) ^ (-4 : ℝ) := by
          nth_rw 2 [← Real.rpow_one (t : ℝ)]; rw [← Real.rpow_add ht_pos]; congr 1; norm_num
        rw [hb0_pow, show K_ext * (t : ℝ) ^ (-5 : ℝ) * (2 * (δ ^ (1 / 2 : ℝ) * (t : ℝ))) =
          (2 * K_ext * δ ^ (1 / 2 : ℝ)) * ((t : ℝ) ^ (-5 : ℝ) * (t : ℝ)) by ring, ht51]
      exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq hfin
    exact (hmono.trans hcalc).trans (mul_le_mul_of_nonneg_right hδ_sqrt_le (by positivity))
  have hB3 : ∫ x in (1 / 2 : ℝ)..1, g x ≤ (ε / 3) * (t : ℝ) ^ (-4 : ℝ) := by
    let g₂ : ℝ → ℝ := fun x ↦ ((P t).eval x) ^ 2 * x ^ 2
    have hg2_cont : Continuous g₂ := ((P t).continuous.pow 2).mul (continuous_pow 2)
    have hnn2 : 0 ≤ ∫ x in (0 : ℝ)..1, g₂ x :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
    rw [Real.norm_of_nonneg hnn2, Real.norm_of_nonneg (by positivity)] at hC₂t
    have hsub : ∫ x in (1 / 2 : ℝ)..1, g₂ x ≤ ∫ x in (0 : ℝ)..1, g₂ x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg2_cont.intervalIntegrable 0 (1 / 2)) (hg2_cont.intervalIntegrable (1 / 2) 1)]
      have h0_nn : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g₂ x :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
      linarith
    have hle1 : ∫ x in (1 / 2 : ℝ)..1, g x ≤ 2 * ∫ x in (0 : ℝ)..1, g₂ x := by
      refine (intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable _ _)
        ((hg2_cont.const_mul 2).intervalIntegrable _ _) fun x hx ↦ ?_).trans ?_
      · have hx2 : x ≤ 2 * x ^ 2 := by nlinarith [hx.1]
        dsimp [g, g₂]
        exact (mul_le_mul_of_nonneg_left hx2 (sq_nonneg ((P t).eval x))).trans_eq (by ring)
      · rw [intervalIntegral.integral_const_mul]; linarith
    have ht5 : (t : ℝ) ^ (-5 : ℝ) = ((t : ℝ))⁻¹ * (t : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_neg_one (t : ℝ), ← Real.rpow_add ht_pos]; congr 1; norm_num
    have hC₂t' : ∫ x in (0 : ℝ)..1, g₂ x ≤ max C₂ 0 * (t : ℝ) ^ (-5 : ℝ) :=
      hC₂t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hle2 : 2 * ∫ x in (0 : ℝ)..1, g₂ x ≤
        (2 * max C₂ 0 * ((t : ℝ))⁻¹) * (t : ℝ) ^ (-4 : ℝ) :=
      (mul_le_mul_of_nonneg_left hC₂t' zero_le_two).trans_eq (by rw [ht5]; ring)
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right hRe (by positivity)))
  change (∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-2 : ℝ)), g x) +
      (∫ x in (δ⁻¹ * (t : ℝ) ^ (-2 : ℝ))..1, g x) ≤ ε * (t : ℝ) ^ (-4 : ℝ)
  rw [hsplit]
  have ht4_pos : 0 < (t : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  nlinarith

/-- Non-asymptotic-equivalence counterexample: at `L = 1`, `τ = 0`, `ξ = 0`, `α = 0`, `β = 2`
(`gcmAverageRate 0 2 0 0 1 t = t ^ (-4)`), there exist `ν` satisfying `HasEdgeConcentration 1 0 0 ν`
and a `d = 2` random SPD quadratic realization with ESD `ν` such that
`𝔼[f(x_t) - f(xStar)] / t ^ (-4)` has no limit as `t → ∞`. -/
theorem gcm_not_asymptotically_equiv_counterexample :
    ∃ ν : Measure ℝ, ProbabilityTheory.HasEdgeConcentration 1 0 0 ν ∧
      (¬ ∃ L_lim : ℝ, Filter.Tendsto
        (fun t : ℕ ↦ (∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).eval x) ^ 2 * x ∂ν) /
          (t : ℝ) ^ (-4 : ℝ))
        Filter.atTop (nhds L_lim)) ∧
      ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
        (H : Ω → Matrix (Fin 2) (Fin 2) ℝ) (hH : ∀ ω, (H ω).PosDef)
        (xStar x₀ : Ω → EuclideanSpace ℝ (Fin 2)),
        Measurable H ∧ Measurable xStar ∧ Measurable x₀ ∧
        H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
        (∀ i j : Fin 2, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
        (∀ i j : Fin 2,
          ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
            (1 : ℝ) ^ 2 * (if i = j then 1 else 0)) ∧
        ProbabilityTheory.expectedSpectralDist (by decide) H hH = ν ∧
        ¬ ∃ L_lim : ℝ, Filter.Tendsto
          (fun t : ℕ ↦
            (∫ ω, (quadObj (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) 1 0 2 (x₀ ω) t) -
                quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) / (t : ℝ) ^ (-4 : ℝ))
          Filter.atTop (nhds L_lim) := by
  let g : ℕ → ℝ → ℝ := fun t x ↦
    ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).eval x) ^ 2 * x
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).continuous.pow 2).mul continuous_id
  have hg_nn : ∀ t, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t x := fun _ _ hx ↦
    mul_nonneg (sq_nonneg _) hx.1
  have hr_pos : ∀ᶠ t : ℕ in atTop, 0 < (t : ℝ) ^ (-4 : ℝ) :=
    (eventually_ge_atTop (1 : ℕ)).mono fun _ ht ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hth_B : (fun t : ℕ ↦ ∫ x in (0 : ℝ)..1, g t x) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-4 : ℝ) := by
    have h1 := integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
      (L := 1) (τ := 0) (ξ := 0) (α := 0) (β := 2) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1
    simp only [pow_one] at h1
    rwa [show (fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).eval x) ^ 2 * x
          ∂(ProbabilityTheory.betaSpectralDist 1 0 0)) = fun t ↦ ∫ x in (0 : ℝ)..1, g t x from
        funext fun t ↦ integral_betaSpectralDist_one_zero_zero (g t),
      show gcmAverageRate 0 2 0 0 1 = fun t : ℕ ↦ (t : ℝ) ^ (-4 : ℝ) from funext fun t ↦ by
        rw [gcmAverageRate_of_supercritical_one (Or.inr (by norm_num))]; norm_num] at h1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hth_B.1.exists_pos
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hth_B.2.exists_pos
  have h_sand : ∀ᶠ t : ℕ in atTop,
      C₁⁻¹ * (t : ℝ) ^ (-4 : ℝ) ≤ (∫ x in (0 : ℝ)..1, g t x) ∧
        (∫ x in (0 : ℝ)..1, g t x) ≤ C₀ * (t : ℝ) ^ (-4 : ℝ) := by
    filter_upwards [hC₀.bound, hC₁.bound, hr_pos] with t h1 h2 hrt
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, g t x :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ hg_nn t x hx
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrt.le] at h1 h2
    exact ⟨(inv_mul_le_iff₀ hC₁_pos).mpr h2, h1⟩
  obtain ⟨ν, hν, hno_lim⟩ := ProbabilityTheory.exists_oscillatoryEdgeDist_not_tendsto
    hg_cont hg_nn hr_pos (inv_pos.mpr hC₁_pos) hC₀_pos h_sand (by norm_num : (0 : ℝ) < 2)
    shiftedResidualJacobiPoly_02_window_conc
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨Ω, mΩ, hProb, H, hH, xStar, x₀, hH_meas, hxStar_meas, hx₀_meas, hIndep, _, hv_int, hcov,
      hH_int, hESD⟩ :=
    ProbabilityTheory.exists_randomQuad_of_esd (d := 2) (by decide) zero_lt_one
      (ProbabilityTheory.measure_Ioi_zero_of_hasEdgeConcentration hν)
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  refine ⟨ν, hν, hno_lim, Ω, mΩ, hProb, H, hH, xStar, x₀, hH_meas, hxStar_meas, hx₀_meas,
    hIndep, hv_int, hcov, hESD, fun ⟨L_lim, hlim⟩ ↦ hno_lim ⟨L_lim, ?_⟩⟩
  have hEq : ∀ t : ℕ,
      (∫ ω, (quadObj (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) 1 0 2 (x₀ ω) t) -
          quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) = ∫ x, g t x ∂ν := fun t ↦ by
    simp only [quadObj_at_xStar, sub_zero]
    have hq := @ProbabilityTheory.expected_quadObj_eq Ω mΩ 2 (by decide) H hH hH_meas.aemeasurable
      xStar x₀ (fun k ω ↦ gcmIter (H ω) (xStar ω) 1 0 2 (x₀ ω) k) t
      (Polynomial.shiftedResidualJacobiPoly 1 0 2 t)
      (fun ω ↦ gcmIter_eq_aeval_shiftedResidualJacobiPoly (H ω) (xStar ω) zero_lt_one
        (by norm_num) (by norm_num) (x₀ ω) t)
      (hx₀_meas.sub hxStar_meas).aemeasurable hv_int hIndep 1 hcov (fun m _ ↦ hH_int m)
    rw [hq, hESD]; norm_num [g]
  simpa only [hEq] using hlim

private lemma tendsto_div_of_isEquivalent_const_mul {u r : ℕ → ℝ}
    (hr : ∀ᶠ t : ℕ in atTop, r t ≠ 0) {C : ℝ} (heq : u ~[atTop] fun t ↦ C * r t) :
    Tendsto (fun t ↦ u t / r t) atTop (nhds C) := by
  have ho : (fun t ↦ u t - C * r t) =o[atTop] r :=
    heq.isLittleO.trans_isBigO ((Asymptotics.isBigO_refl r atTop).const_mul_left C)
  have hlim := ho.tendsto_div_nhds_zero.add_const C; rw [zero_add] at hlim
  exact hlim.congr'
    (hr.mono fun t hrt ↦ by rw [sub_div, mul_div_cancel_right₀ C hrt, sub_add_cancel])

/-- Explicit `~[atTop]` non-equivalence corollary of `gcm_not_asymptotically_equiv_counterexample`:
on the `d = 2` random SPD quadratic problem with `HasEdgeConcentration 1 0 0`, there is no
constant `C : ℝ` with `𝔼[f(x_t) - f(xStar)] ~ C * t ^ (-4)` as `t → ∞`. -/
theorem gcm_not_asymptotically_equiv_isEquivalent_counterexample :
    ∃ ν : Measure ℝ, ProbabilityTheory.HasEdgeConcentration 1 0 0 ν ∧
      (¬ ∃ C : ℝ, (fun t : ℕ ↦
        ∫ x, ((Polynomial.shiftedResidualJacobiPoly 1 0 2 t).eval x) ^ 2 * x ∂ν) ~[Filter.atTop]
          (fun t : ℕ ↦ C * (t : ℝ) ^ (-4 : ℝ))) ∧
      ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
        (H : Ω → Matrix (Fin 2) (Fin 2) ℝ) (hH : ∀ ω, (H ω).PosDef)
        (xStar x₀ : Ω → EuclideanSpace ℝ (Fin 2)),
        Measurable H ∧ Measurable xStar ∧ Measurable x₀ ∧
        H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
        (∀ i j : Fin 2, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
        (∀ i j : Fin 2,
          ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
            (1 : ℝ) ^ 2 * (if i = j then 1 else 0)) ∧
        ProbabilityTheory.expectedSpectralDist (by decide) H hH = ν ∧
        ¬ ∃ C : ℝ,
          (fun t : ℕ ↦
            ∫ ω, (quadObj (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) 1 0 2 (x₀ ω) t) -
              quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) ~[Filter.atTop]
            (fun t : ℕ ↦ C * (t : ℝ) ^ (-4 : ℝ)) := by
  obtain ⟨ν, hν, hno_lim, Ω, mΩ, hProb, H, hH, xStar, x₀, hH_meas, hxStar_meas, hx₀_meas,
    hIndep, hv_int, hcov, hESD, hno_obj_lim⟩ := gcm_not_asymptotically_equiv_counterexample
  have hr_ne : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ (-4 : ℝ) ≠ 0 :=
    (eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
  refine ⟨ν, hν, fun ⟨C, heqv⟩ ↦ hno_lim ⟨C, tendsto_div_of_isEquivalent_const_mul hr_ne heqv⟩,
    Ω, mΩ, hProb, H, hH, xStar, x₀, hH_meas, hxStar_meas, hx₀_meas, hIndep, hv_int, hcov, hESD,
    fun ⟨C, heqv⟩ ↦ hno_obj_lim ⟨C, tendsto_div_of_isEquivalent_const_mul hr_ne heqv⟩⟩

end GcmRateCounterexamples

/-! ### 4. Asymptotic Optimality Across Edge-Concentrated Spectral Distributions -/

namespace Polynomial

/-- Exact optimality of GCM(`τ, ξ + l + 1`) on `betaSpectralDist L τ ξ`. -/
theorem shiftedResidualJacobiPoly_eq_optimalResidualPoly_betaSpectralDist
    {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ) (hξ : -1 < ξ) (l t : ℕ) :
    shiftedResidualJacobiPoly L τ (ξ + (l : ℝ) + 1) t =
      optimalResidualPoly (ProbabilityTheory.betaSpectralDist L τ ξ) l t := by
  have hB := ProbabilityTheory.betaSpectralDist_hasEdgeConcentration hL hτ hξ
  have hβ : -1 < ξ + (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  refine eq_optimalResidualPoly_of_orthogonal
    (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hB)
    (ProbabilityTheory.ae_nonneg_of_hasEdgeConcentration hB)
    (fun Q hQ ↦ ProbabilityTheory.integral_sq_mul_pow_pos_of_hasEdgeConcentration hB hQ (l + 2))
    (natDegree_shiftedResidualJacobiPoly hτ hβ hL.ne' t).le
    (eval_zero_shiftedResidualJacobiPoly L τ hβ t) fun Q hQ ↦ ?_
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · have horth := integral_betaSpectralDist_pow_mul_poly_mul_shiftedResidualJacobiPoly_eq_zero
      hL hτ hξ l t ((_root_.Polynomial.natDegree_lt_iff_degree_lt hQ0).mp hQ)
    rw [show (fun x : ℝ ↦ (shiftedResidualJacobiPoly L τ (ξ + (l : ℝ) + 1) t).eval x *
        Q.eval x * x ^ (l + 1)) =
        fun x : ℝ ↦ x ^ (l + 1) * Q.eval x *
          (shiftedResidualJacobiPoly L τ (ξ + (l : ℝ) + 1) t).eval x by ext x; ring]
    exact horth

end Polynomial

namespace Optimization

/-- Optimal-parameter evaluation of `gcmAverageRate`:
`gcmAverageRate τ (ξ + l + 1) τ ξ l t = t ^ (-2 * (ξ + l + 1))`. -/
@[simp]
theorem gcmAverageRate_optimal {τ ξ : ℝ} (l t : ℕ) :
    gcmAverageRate τ (ξ + (l : ℝ) + 1) τ ξ l t = (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := by
  rw [gcmAverageRate_of_supercritical (Or.inr (by linarith))]; congr 1
  rw [max_eq_right (by linarith)]; ring

/-- Optimal residual-polynomial rate `Θ(t ^ (-2 * (ξ + l + 1)))`, attainment by
`shiftedResidualJacobiPoly L τ (ξ + l + 1) t`, and uniform polynomial lower bound on any
edge-concentrated spectral measure `ν`. -/
theorem optimal_averageCase_rate_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (l : ℕ) :
    ((fun t : ℕ ↦ ∫ x, ((Polynomial.optimalResidualPoly ν l t).eval x) ^ 2 * x ^ l ∂ν)
        =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1))) ∧
    ((fun t : ℕ ↦ ∫ x, ((Polynomial.shiftedResidualJacobiPoly L τ (ξ + (l : ℝ) + 1) t).eval x) ^ 2
        * x ^ l ∂ν) =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1))) ∧
    ∃ c > 0, ∃ N₀ : ℕ, ∀ t ≥ N₀, ∀ P : ℝ[X], P.natDegree ≤ t → P.eval 0 = 1 →
      c * (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) ≤ ∫ x, (P.eval x) ^ 2 * x ^ l ∂ν := by
  have hL := hν.L_pos; have hτ := hν.τ_gt; have hξ := hν.ξ_gt
  have hβ : -1 < ξ + (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  let P_gcm : ℕ → ℝ[X] := Polynomial.shiftedResidualJacobiPoly L τ (ξ + (l : ℝ) + 1)
  let B : Measure ℝ := ProbabilityTheory.betaSpectralDist L τ ξ
  let r : ℕ → ℝ := fun t ↦ (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1))
  have hB := ProbabilityTheory.betaSpectralDist_hasEdgeConcentration hL hτ hξ
  have hfin_ν := ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν
  have hae_ν := ProbabilityTheory.ae_nonneg_of_hasEdgeConcentration hν
  have hpos_ν : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x, (Q.eval x) ^ 2 * x ^ (l + 2) ∂ν :=
    fun Q hQ ↦ ProbabilityTheory.integral_sq_mul_pow_pos_of_hasEdgeConcentration hν hQ (l + 2)
  have hrate_eq : gcmAverageRate τ (ξ + (l : ℝ) + 1) τ ξ l = r :=
    funext (gcmAverageRate_optimal l)
  have hgcm_ν : (fun t : ℕ ↦ ∫ x, ((P_gcm t).eval x) ^ 2 * x ^ l ∂ν) =Θ[atTop] r :=
    hrate_eq ▸ integral_shiftedResidualJacobiPoly_sq_mul_pow_isTheta hν hτ hβ l
  have hgcm_B : (fun t : ℕ ↦ ∫ x, ((P_gcm t).eval x) ^ 2 * x ^ l ∂B) =Θ[atTop] r :=
    hrate_eq ▸ integral_betaSpectralDist_shiftedResidualJacobiPoly_sq_mul_pow_isTheta
      hL hτ hξ hτ hβ l
  obtain ⟨c_sand, _, hc_sand, _, hsand⟩ :=
    ProbabilityTheory.exists_integral_betaSpectralDist_sandwich hν
  obtain ⟨C_B, hC_B, hB_lo⟩ := hgcm_B.2.exists_pos
  have hlow_ev : ∀ᶠ t : ℕ in atTop, (c_sand * C_B⁻¹) * r t ≤
      c_sand * ∫ x, ((Polynomial.optimalResidualPoly B l t).eval x) ^ 2 * x ^ l ∂B := by
    filter_upwards [hB_lo.bound, eventually_ge_atTop (1 : ℕ)] with t ht _
    have hrt : 0 < r t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hnn : 0 ≤ ∫ x, ((P_gcm t).eval x) ^ 2 * x ^ l ∂B :=
      integral_nonneg_of_ae <| (ProbabilityTheory.ae_mem_Icc_betaSpectralDist hL).mono fun _ hx ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 l)
    rw [Real.norm_of_nonneg hrt.le, Real.norm_of_nonneg hnn] at ht
    have heq := Polynomial.shiftedResidualJacobiPoly_eq_optimalResidualPoly_betaSpectralDist
      hL hτ hξ l t
    rw [← heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hC_B).mpr ht) hc_sand.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlow_ev
  have huniv : ∀ t ≥ N₀, ∀ P : ℝ[X], P.natDegree ≤ t → P.eval 0 = 1 →
      (c_sand * C_B⁻¹) * r t ≤ ∫ x, (P.eval x) ^ 2 * x ^ l ∂ν := fun t ht P hdeg h0 ↦ by
    have hmin_B := Polynomial.integral_optimalResidualPoly_le
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hB)
      (ProbabilityTheory.ae_nonneg_of_hasEdgeConcentration hB)
      (fun Q hQ ↦ ProbabilityTheory.integral_sq_mul_pow_pos_of_hasEdgeConcentration hB hQ (l + 2))
      hdeg h0
    have hsand_P := (hsand (fun x ↦ (P.eval x) ^ 2 * x ^ l)
      ((P.continuous.pow 2).mul (continuous_pow l))
      fun _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 l)).1
    exact (hN₀ t ht).trans ((mul_le_mul_of_nonneg_left hmin_B hc_sand.le).trans hsand_P)
  have hopt_ν_nn : ∀ t, 0 ≤ ∫ x, ((Polynomial.optimalResidualPoly ν l t).eval x) ^ 2 * x ^ l ∂ν :=
    fun _ ↦ integral_nonneg_of_ae <|
      hae_ν.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx l)
  have hopt_theta : (fun t : ℕ ↦
      ∫ x, ((Polynomial.optimalResidualPoly ν l t).eval x) ^ 2 * x ^ l ∂ν) =Θ[atTop] r := by
    refine ⟨(Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)).trans hgcm_ν.1,
      Asymptotics.IsBigO.of_bound (c_sand * C_B⁻¹)⁻¹ ?_⟩
    · have hnn_gcm : 0 ≤ ∫ x, ((P_gcm t).eval x) ^ 2 * x ^ l ∂ν :=
        integral_nonneg_of_ae <| hae_ν.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx l)
      rw [one_mul, Real.norm_of_nonneg (hopt_ν_nn t), Real.norm_of_nonneg hnn_gcm]
      exact Polynomial.integral_optimalResidualPoly_le hfin_ν hae_ν hpos_ν
        (Polynomial.natDegree_shiftedResidualJacobiPoly hτ hβ hL.ne' t).le
        (Polynomial.eval_zero_shiftedResidualJacobiPoly L τ hβ t)
    · filter_upwards [eventually_ge_atTop (max N₀ 1)] with t ht
      have ht1 : 1 ≤ t := (le_max_right N₀ 1).trans ht
      have hrt : 0 < r t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
      have hlo := huniv t ((le_max_left N₀ 1).trans ht) (Polynomial.optimalResidualPoly ν l t)
        (Polynomial.optimalResidualPoly_natDegree_le hfin_ν hae_ν hpos_ν t)
        (Polynomial.optimalResidualPoly_eval_zero hfin_ν hae_ν hpos_ν t)
      rw [Real.norm_of_nonneg hrt.le, Real.norm_of_nonneg (hopt_ν_nn t)]
      exact (le_inv_mul_iff₀ (mul_pos hc_sand (inv_pos.mpr hC_B))).mpr hlo
  exact ⟨hopt_theta, hgcm_ν, c_sand * C_B⁻¹, mul_pos hc_sand (inv_pos.mpr hC_B), N₀, huniv⟩

/-- End-to-end optimal average-case rates over all oblivious first-order methods: GCM(`τ, ξ + 2`)
and GCM(`τ, ξ + 3`) achieve `Θ(t ^ (-2 * (ξ + 2)))` and `Θ(t ^ (-2 * (ξ + 3)))`, matching uniform
method-independent lower bounds across every `m : ObliviousFOM`. -/
theorem expected_optimal_averageCase_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ} (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ} (hR : R ≠ 0)
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L τ ξ : ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    ((fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) L τ (ξ + 2) (x₀ ω) t) -
          quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =Θ[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2))) ∧
    ((fun t : ℕ ↦
        ∫ ω, ‖quadGrad (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) L τ (ξ + 3) (x₀ ω) t)‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 3))) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ (m : ObliviousFOM), ∀ t ≥ N₀,
      c₁ * (t : ℝ) ^ (-2 * (ξ + 2)) ≤
        ∫ ω, (quadObj (H ω) (xStar ω) (obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) t) -
          quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ ∧
      c₂ * (t : ℝ) ^ (-2 * (ξ + 3)) ≤
        ∫ ω, ‖quadGrad (H ω) (xStar ω) (obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) t)‖ ^ 2 ∂ℙ := by
  have hτ := hν.τ_gt; have hξ := hν.ξ_gt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  have hobj_att : (fun t : ℕ ↦
      ∫ ω, (quadObj (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) L τ (ξ + 2) (x₀ ω) t) -
        quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =Θ[atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2)) := by
    have h1 := (expected_gcmIter_averageCase_rates hd hH hH_meas hv_meas hv_int hIndep hR hcov
      hτ (by linarith : -1 < ξ + 2) hν).1
    rwa [show gcmAverageRate τ (ξ + 2) τ ξ 1 = fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 2)) from
      funext fun t ↦ by
        simpa only [Nat.cast_one, show ξ + 1 + 1 = ξ + 2 by ring] using
          gcmAverageRate_optimal (τ := τ) (ξ := ξ) 1 t] at h1
  have hgrad_att : (fun t : ℕ ↦
      ∫ ω, ‖quadGrad (H ω) (xStar ω) (gcmIter (H ω) (xStar ω) L τ (ξ + 3) (x₀ ω) t)‖ ^ 2 ∂ℙ)
      =Θ[atTop] fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 3)) := by
    have h2 := (expected_gcmIter_averageCase_rates hd hH hH_meas hv_meas hv_int hIndep hR hcov
      hτ (by linarith : -1 < ξ + 3) hν).2.1
    rwa [show gcmAverageRate τ (ξ + 3) τ ξ 2 = fun t : ℕ ↦ (t : ℝ) ^ (-2 * (ξ + 3)) from
      funext fun t ↦ by
        simpa only [Nat.cast_ofNat, show ξ + 2 + 1 = ξ + 3 by ring] using
          gcmAverageRate_optimal (τ := τ) (ξ := ξ) 2 t] at h2
  obtain ⟨_, _, c1, hc1, N1, huniv1⟩ := optimal_averageCase_rate_isTheta hν 1
  obtain ⟨_, _, c2, hc2, N2, huniv2⟩ := optimal_averageCase_rate_isTheta hν 2
  refine ⟨hobj_att, hgrad_att, ((d : ℝ) * R ^ 2 / 2) * c1, ((d : ℝ) * R ^ 2) * c2,
    by positivity, by positivity, max N1 N2, fun m t ht ↦ ?_⟩
  have hx_fom : ∀ ω, obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) t - xStar ω =
      _root_.Polynomial.aeval (H ω).toEuclideanLin (obliviousFOMPoly m t) (x₀ ω - xStar ω) :=
    fun ω ↦ obliviousFOMIter_sub_eq_aeval m (H ω) (xStar ω) (x₀ ω) t
  have hdeg := natDegree_obliviousFOMPoly_le m t
  have h0 := eval_zero_obliviousFOMPoly m t
  constructor
  · have hq := ProbabilityTheory.expected_quadObj_eq hd hH hH_meas
      (fun k ω ↦ obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) k) t (obliviousFOMPoly m t) hx_fom
      hv_meas hv_int hIndep hcov fun k _ ↦ hH_int k
    simp only [quadObj_at_xStar, sub_zero]; rw [hq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := huniv1 t ((le_max_left N1 N2).trans ht) (obliviousFOMPoly m t) hdeg h0
    simp only [Nat.cast_one, pow_one] at h; rwa [show ξ + 1 + 1 = ξ + 2 by ring] at h
  · have hg := ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas
      (fun k ω ↦ obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) k) t (obliviousFOMPoly m t) hx_fom
      hv_meas hv_int hIndep hcov fun k _ ↦ hH_int k
    rw [hg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := huniv2 t ((le_max_right N1 N2).trans ht) (obliviousFOMPoly m t) hdeg h0
    simp only [Nat.cast_ofNat] at h; rwa [show ξ + 2 + 1 = ξ + 3 by ring] at h

end Optimization

end Papers.arxiv_2206_09901

end
