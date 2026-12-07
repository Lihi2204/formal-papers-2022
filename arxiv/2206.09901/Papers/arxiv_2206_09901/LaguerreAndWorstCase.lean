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

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2206_09901.AverageCase
public import Papers.arxiv_2206_09901.Methods

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.SoninBounds
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# GCM Worst-Case Rates and Laguerre Average-Case Optimality

Formalizes the deterministic worst-case analysis of the Generalized Chebyshev Method (GCM) on
convex `L`-smooth quadratic objectives and the average-case optimality and convergence rate of the
Laguerre method under Gamma spectral distributions from Cunha, Gidel, Pedregosa, Scieur, and
Paquette, *Only Tails Matter: Average-Case Universality and Robustness in the Convex Regime*
(`arXiv:2206.09901v2`), under standard Lean axioms inside `Papers.«arxiv-2206.09901»`.

## Main declarations

* `Optimization.gcmWorstCaseExp`, `Optimization.gcmWorstCaseExp_eq_ite`,
  `Optimization.gcmWorstCaseExp_eq_paper_ite_of_ge_neg_half`,
  `Optimization.gcmWorstCaseExp_one_of_half_le`.
* `Polynomial.sup_pow_mul_shiftedResidualJacobiPoly_sq_le`,
  `Optimization.gcmIter_worstCase_rates`,
  `Optimization.gcmIter_worstCase_rates_of_posSemidef_lipschitz`,
  `gcm_worstCase_paper_e3_counterexample`.
* `ProbabilityTheory.hasFiniteMoments_gammaMeasure`, `ProbabilityTheory.ae_nonneg_gammaMeasure`,
  `ProbabilityTheory.integral_eval_sq_mul_pow_gammaMeasure_pos`,
  `ProbabilityTheory.integral_mul_pow_gammaMeasure_eq`,
  `ProbabilityTheory.integral_mul_x_gammaMeasure_eq`.
* `Polynomial.integral_genLaguerre_mul_gammaMeasure_eq_zero`,
  `Polynomial.integral_genLaguerre_sq_gammaMeasure`,
  `Polynomial.sum_ringChoose_add_nat_range_succ`,
  `Polynomial.laguerreResidualPoly_eq_optimalResidualPoly`,
  `Polynomial.integral_laguerreResidualPoly_sq_mul_x_gammaMeasure`,
  `Polynomial.integral_laguerreResidualPoly_sq_mul_x_isTheta`,
  `ProbabilityTheory.expected_laguerreIter_rates`, `ProbabilityTheory.ex_gammaRandomQuad`.

## Source correspondence

* Section 4 & Appendix C (`main.tex` lines 552–576, 936–971, Proposition 4.3): GCM worst-case
  rates (`gcmWorstCaseExp`, `sup_pow_mul_shiftedResidualJacobiPoly_sq_le`,
  `gcmIter_worstCase_rates`, `gcmWorstCaseExp_one_of_half_le`).
* Section 4 & Appendix C (`main.tex` lines 615–621, 1060–1079, Theorem 4.6): Laguerre method
  optimality and `Θ(t^{-(α + 2)})` average-case rate on `gammaMeasure (α + 1) 1`
  (`laguerreResidualPoly_eq_optimalResidualPoly`,
  `integral_laguerreResidualPoly_sq_mul_x_gammaMeasure`,
  `integral_laguerreResidualPoly_sq_mul_x_isTheta`, `expected_laguerreIter_rates`).

## Formalization notes

* Proposition 4.3 (`main.tex` lines 552–572, 936–971): (1) the first branch `α > β - l` of `e_3`,
  `e_4`, and `v(α, β, l)` omits `-1 / 2 < α`; on `-1 < β - l < α < -1 / 2`, the sharp exponent is
  `-1 - 2 * β = gcmWorstCaseExp α β l` rather than `2 * (α - β)` (witnessed at `α = β = -3 / 4` by
  `gcm_worstCase_paper_e3_counterexample`); (2) line 553 writes `‖∇f(x_t) - f(x^\star)‖` where
  `‖∇f(x_t)‖^2` (with factor `‖x_0 - x^\star‖^2`) is intended, matching `L^2 t^{e_4}` and line 938.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal InnerProductSpace Matrix Polynomial ProbabilityTheory

namespace Papers.arxiv_2206_09901

/-! ### 1. GCM Worst-Case Exponents and Regime Characterizations -/

namespace Optimization

/-- Sharp worst-case decay exponent `max (2 * (α - β)) (max (-1 - 2 * β) (-2 * l))` for
`sup_{x ∈ [0, L]} x ^ l * P_t^{(α, β)}(x) ^ 2`. -/
@[expose] def gcmWorstCaseExp (α β : ℝ) (l : ℕ) : ℝ :=
  max (2 * (α - β)) (max (-1 - 2 * β) (-2 * (l : ℝ)))

theorem gcmWorstCaseExp_def (α β : ℝ) (l : ℕ) :
    gcmWorstCaseExp α β l = max (2 * (α - β)) (max (-1 - 2 * β) (-2 * (l : ℝ))) := rfl

/-- Right-edge regime: when `β - l ≤ α` and `-1 / 2 ≤ α`, `2 * (α - β)` dominates. -/
theorem gcmWorstCaseExp_eq_two_mul_sub {α β : ℝ} {l : ℕ}
    (hαβ : β - (l : ℝ) ≤ α) (hα : -1 / 2 ≤ α) :
    gcmWorstCaseExp α β l = 2 * (α - β) :=
  max_eq_left (max_le (by linarith) (by linarith))

/-- Bulk oscillatory regime: when `α ≤ -1 / 2` and `β ≤ l - 1 / 2`, `-1 - 2 * β` dominates. -/
theorem gcmWorstCaseExp_eq_neg_one_sub_two_mul {α β : ℝ} {l : ℕ}
    (hα : α ≤ -1 / 2) (hβ : β ≤ (l : ℝ) - 1 / 2) :
    gcmWorstCaseExp α β l = -1 - 2 * β :=
  (max_eq_right (le_trans (by linarith) (le_max_left _ _))).trans (max_eq_left (by linarith))

/-- Near-zero boundary-layer regime: when `α ≤ β - l` and `l - 1 / 2 ≤ β`, `-2 * l` dominates. -/
theorem gcmWorstCaseExp_eq_neg_two_mul {α β : ℝ} {l : ℕ}
    (hαβ : α ≤ β - (l : ℝ)) (hβ : (l : ℝ) - 1 / 2 ≤ β) :
    gcmWorstCaseExp α β l = -2 * (l : ℝ) :=
  (max_eq_right (le_trans (by linarith) (le_max_right _ _))).trans (max_eq_right (by linarith))

/-- Complete three-branch piecewise characterization of `gcmWorstCaseExp α β l`. -/
theorem gcmWorstCaseExp_eq_ite (α β : ℝ) (l : ℕ) :
    gcmWorstCaseExp α β l =
      if β - (l : ℝ) < α ∧ -1 / 2 < α then 2 * (α - β)
      else if α ≤ -1 / 2 ∧ β ≤ (l : ℝ) - 1 / 2 then -1 - 2 * β else -2 * (l : ℝ) := by
  split_ifs with h1 h2
  · exact gcmWorstCaseExp_eq_two_mul_sub h1.1.le h1.2.le
  · exact gcmWorstCaseExp_eq_neg_one_sub_two_mul h2.1 h2.2
  · push Not at h1 h2
    rcases le_or_gt α (-1 / 2) with hα | hα
    · exact gcmWorstCaseExp_eq_neg_two_mul (by linarith [h2 hα]) (h2 hα).le
    · have hαβ : α ≤ β - (l : ℝ) := by
        by_contra hlt; exact not_lt_of_ge (h1 (not_le.mp hlt)) hα
      exact gcmWorstCaseExp_eq_neg_two_mul hαβ (by linarith)

/-- On `-1 / 2 ≤ α`, `gcmWorstCaseExp α β l` simplifies to the three-branch piecewise formula
without an explicit `-1 / 2 < α` guard in the first branch. -/
theorem gcmWorstCaseExp_eq_paper_ite_of_ge_neg_half {α β : ℝ} (hα : -1 / 2 ≤ α) (l : ℕ) :
    gcmWorstCaseExp α β l =
      if β - (l : ℝ) < α then 2 * (α - β)
      else if β ≤ (l : ℝ) - 1 / 2 then -1 - 2 * β else -2 * (l : ℝ) := by
  split_ifs with h1 h2
  · exact gcmWorstCaseExp_eq_two_mul_sub h1.le hα
  · exact gcmWorstCaseExp_eq_neg_one_sub_two_mul (by linarith) h2
  · exact gcmWorstCaseExp_eq_neg_two_mul (not_lt.mp h1) (not_le.mp h2).le

/-- Optimal `t ^ (-2)` worst-case objective suboptimality exponent when `1 / 2 ≤ β` and
`α ≤ β - 1`. -/
theorem gcmWorstCaseExp_one_of_half_le {α β : ℝ} (hβ : 1 / 2 ≤ β) (hαβ : α ≤ β - 1) :
    gcmWorstCaseExp α β 1 = -2 := by
  simpa using gcmWorstCaseExp_eq_neg_two_mul (l := 1) (by simpa using hαβ) (by norm_num; linarith)

end Optimization

/-! ### 2. Uniform Supremum Bounds for Shifted Residual Jacobi Polynomials -/

namespace Polynomial

open _root_.Polynomial Optimization

private lemma one_sub_cos_le_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 := by
  have h1 := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (θ / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma right_half_jacobi_sq_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ((jacobiPoly ℝ α β t).eval y) ^ 2 ≤ C * (t : ℝ) ^ (max (2 * α) (-1)) := by
  rcases lt_or_ge α (-1 / 2) with hα_lt | hα_ge
  · obtain ⟨C₀, hC₀, hb⟩ := abs_eval_jacobiPoly_le_of_lt_neg_half hα hα_lt hβ
    refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀, fun t ht y hy ↦ ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    rw [max_eq_right (by linarith : 2 * α ≤ -1), ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb t ht y hy) 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]; norm_num
  · obtain ⟨C₀, hC₀, hb⟩ := abs_eval_jacobiPoly_le_of_ge_neg_half hα_ge hβ
    refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀, fun t ht y hy ↦ ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    rw [max_eq_left (by linarith : -1 ≤ 2 * α), ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb t ht y hy) 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ α), ← Real.rpow_mul ht_pos.le]; ring_nf

private lemma left_half_jacobi_sq_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (l : ℕ) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 - u) ^ l * ((jacobiPoly ℝ β α t).eval u) ^ 2 ≤
        C * (t : ℝ) ^ (max (-1) (2 * β - 2 * (l : ℝ))) := by
  rcases lt_or_ge β (-1 / 2) with hβ_lt | hβ_ge
  · obtain ⟨C₀, hC₀, hb⟩ := abs_eval_jacobiPoly_le_of_lt_neg_half hβ hβ_lt hα
    refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀, fun t ht u hu ↦ ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have h1u : (1 - u) ^ l ≤ 1 := pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
    rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) l]), ← sq_abs]
    refine (mul_le_mul h1u (pow_le_pow_left₀ (abs_nonneg _) (hb t ht u hu) 2)
      (sq_nonneg _) zero_le_one).trans_eq ?_
    rw [one_mul, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]; norm_num
  · obtain ⟨c, C₀, hc, hC₀, hb⟩ := abs_eval_jacobiPoly_cos_le_of_ge_neg_half hβ_ge hα
    let C_near := c ^ (2 * l) * C₀ ^ 2
    let p := 2 * (l : ℝ) - 2 * β - 1
    let C_far := C₀ ^ 2 * max ((Real.pi / 2) ^ p) (c ^ p)
    refine ⟨max C_near C_far, lt_max_of_lt_left (by positivity), fun t ht u hu ↦ ?_⟩
    let θ := Real.arccos u
    have hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arccos_nonneg u, Real.arccos_le_pi_div_two.mpr hu.1⟩
    have hcos : Real.cos θ = u := Real.cos_arccos (by linarith [hu.1]) hu.2
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_pos : (0 : ℝ) < t := by positivity
    have h1u : (1 - u) ^ l ≤ θ ^ (2 * l) := by
      rw [← hcos, pow_mul]
      exact pow_le_pow_left₀ (by linarith [Real.cos_le_one θ]) (one_sub_cos_le_sq θ) l
    rcases le_or_gt θ (c / (t : ℝ)) with hle | hgt
    · have hP := (hb t ht θ hθ).1 hle; rw [hcos] at hP
      have hdiv : (c / (t : ℝ)) ^ (2 * l) * ((t : ℝ) ^ β) ^ 2 =
          c ^ (2 * l) * (t : ℝ) ^ (2 * β - 2 * (l : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (t : ℝ) (2 * l),
          ← Real.rpow_neg ht_pos.le, ← Real.rpow_natCast ((t : ℝ) ^ β) 2,
          ← Real.rpow_mul ht_pos.le, mul_assoc, ← Real.rpow_add ht_pos]
        congr 2; push_cast; ring
      have hpt : (1 - u) ^ l * ((jacobiPoly ℝ β α t).eval u) ^ 2 ≤
          C_near * (t : ℝ) ^ (2 * β - 2 * (l : ℝ)) := by
        rw [← sq_abs]
        refine (mul_le_mul (h1u.trans (pow_le_pow_left₀ hθ.1 hle (2 * l)))
          (pow_le_pow_left₀ (abs_nonneg _) hP 2) (sq_nonneg _) (by positivity)).trans_eq ?_
        dsimp [C_near]
        rw [show (c / (t : ℝ)) ^ (2 * l) * (C₀ * (t : ℝ) ^ β) ^ 2 =
          C₀ ^ 2 * ((c / (t : ℝ)) ^ (2 * l) * ((t : ℝ) ^ β) ^ 2) by ring, hdiv]; ring
      exact hpt.trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _))
        (Real.rpow_nonneg ht_pos.le _) (by positivity))
    · have hP := (hb t ht θ hθ).2 hgt; rw [hcos] at hP
      have hθ_pos : 0 < θ := lt_trans (div_pos hc ht_pos) hgt
      have hprod : θ ^ (2 * l) * (θ ^ (-(β + 1 / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
          θ ^ p * (t : ℝ) ^ (-1 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast θ (2 * l), ← Real.rpow_natCast (θ ^ _) 2,
          ← Real.rpow_mul hθ_pos.le, ← Real.rpow_natCast ((t : ℝ) ^ _) 2,
          ← Real.rpow_mul ht_pos.le, ← mul_assoc, ← Real.rpow_add hθ_pos]
        congr 1; · (congr 1; dsimp [p]; push_cast; ring)
        · norm_num
      have hpt : (1 - u) ^ l * ((jacobiPoly ℝ β α t).eval u) ^ 2 ≤
          C₀ ^ 2 * θ ^ p * (t : ℝ) ^ (-1 : ℝ) := by
        rw [← sq_abs]
        refine (mul_le_mul h1u (pow_le_pow_left₀ (abs_nonneg _) hP 2)
          (sq_nonneg _) (pow_nonneg hθ_pos.le _)).trans_eq ?_
        rw [show θ ^ (2 * l) * (C₀ * θ ^ (-(β + 1 / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
          C₀ ^ 2 * (θ ^ (2 * l) * (θ ^ (-(β + 1 / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) by ring,
          hprod]; ring
      rcases le_or_gt 0 p with hp_nn | hp_neg
      · have hfar : C₀ ^ 2 * θ ^ p * (t : ℝ) ^ (-1 : ℝ) ≤ C_far * (t : ℝ) ^ (-1 : ℝ) := by
          dsimp [C_far]; gcongr
          exact (Real.rpow_le_rpow hθ_pos.le hθ.2 hp_nn).trans (le_max_left _ _)
        exact (hpt.trans hfar).trans (mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _))
          (Real.rpow_nonneg ht_pos.le _) (by positivity))
      · have hθp := Real.rpow_le_rpow_of_nonpos (div_pos hc ht_pos) hgt.le hp_neg.le
        have hct : (c / (t : ℝ)) ^ p * (t : ℝ) ^ (-1 : ℝ) =
            c ^ p * (t : ℝ) ^ (2 * β - 2 * (l : ℝ)) := by
          rw [Real.div_rpow hc.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
            mul_assoc, ← Real.rpow_add ht_pos]
          congr 2; dsimp [p]; ring
        have hfar : C₀ ^ 2 * θ ^ p * (t : ℝ) ^ (-1 : ℝ) ≤
            C_far * (t : ℝ) ^ (2 * β - 2 * (l : ℝ)) := by
          refine (show C₀ ^ 2 * θ ^ p * (t : ℝ) ^ (-1 : ℝ) ≤
            C₀ ^ 2 * (c / (t : ℝ)) ^ p * (t : ℝ) ^ (-1 : ℝ) by gcongr).trans ?_
          rw [mul_assoc, hct, ← mul_assoc]; dsimp [C_far]; gcongr; exact le_max_right _ _
        exact (hpt.trans hfar).trans (mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _))
          (Real.rpow_nonneg ht_pos.le _) (by positivity))

/-- **Uniform `[0, L]` supremum bound for `x ^ l * P_t^{(α, β)}(x) ^ 2`**: for `-1 < α`, `-1 < β`,
and `l : ℕ`, there exists `C > 0` (independent of `L`, `t`, and `x`) such that for all `L > 0`,
`t ≥ 1`, and `x ∈ [0, L]`,
`x ^ l * ((shiftedResidualJacobiPoly L α β t).eval x) ^ 2 ≤ C * L ^ l * t ^ gcmWorstCaseExp α β l`.
-/
theorem sup_pow_mul_shiftedResidualJacobiPoly_sq_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (l : ℕ) :
    ∃ C > 0, ∀ {L : ℝ}, 0 < L → ∀ t : ℕ, 1 ≤ t → ∀ x ∈ Set.Icc 0 L,
      x ^ l * ((shiftedResidualJacobiPoly L α β t).eval x) ^ 2 ≤
        C * L ^ l * (t : ℝ) ^ gcmWorstCaseExp α β l := by
  obtain ⟨c_ch, _, hc_ch, _, hchoose⟩ := isTheta_ringChoose_add_nat_of_one_le hβ
  obtain ⟨C_R, hC_R, hright⟩ := right_half_jacobi_sq_le hα hβ
  obtain ⟨C_L, _, hleft⟩ := left_half_jacobi_sq_le hα hβ l
  refine ⟨max C_R C_L / c_ch ^ 2, div_pos (lt_max_of_lt_left hC_R) (sq_pos_of_pos hc_ch),
    fun {L} hL t ht x hx ↦ ?_⟩
  let y := 2 / L * x - 1
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨by linarith [mul_nonneg (show 0 ≤ 2 / L by positivity) hx.1], ?_⟩
    have h2 : 2 / L * x ≤ 2 / L * L := mul_le_mul_of_nonneg_left hx.2 (by positivity)
    rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith
  have hx_eq : x = (L / 2) * (1 + y) := by dsimp [y]; field_simp [hL.ne']; ring
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by positivity
  have hch_lo : c_ch * (t : ℝ) ^ β ≤ |(jacobiPoly ℝ α β t).eval (-1)| := by
    rw [eval_neg_one_jacobiPoly, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      add_comm β (t : ℝ)]
    exact (hchoose t ht).1.trans (le_abs_self _)
  have hP_sq : ((shiftedResidualJacobiPoly L α β t).eval x) ^ 2 ≤
      ((jacobiPoly ℝ α β t).eval y) ^ 2 / (c_ch ^ 2 * (t : ℝ) ^ (2 * β)) := by
    rw [shiftedResidualJacobiPoly_def, eval_mul, eval_C, eval_comp,
      show (C (2 / L) * X - 1 : ℝ[X]).eval x = y by simp [y],
      mul_pow, inv_pow, ← div_eq_inv_mul, ← sq_abs ((jacobiPoly ℝ α β t).eval (-1))]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) hch_lo 2)
    rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ β) 2, ← Real.rpow_mul ht_pos.le]; ring_nf
  rcases le_or_gt 0 y with hy0 | hy0
  · have hx_pow : x ^ l ≤ L ^ l := pow_le_pow_left₀ hx.1 hx.2 l
    have hR := hright t ht y ⟨hy0, hy_mem.2⟩
    have hexp_eq : (t : ℝ) ^ (max (2 * α) (-1)) / (t : ℝ) ^ (2 * β) =
        (t : ℝ) ^ (max (2 * (α - β)) (-1 - 2 * β)) := by
      rw [← Real.rpow_sub ht_pos]; congr 1
      rcases le_total (-1 : ℝ) (2 * α) with hle | hle
      · rw [max_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_right hle, max_eq_right (by linarith)]
    have hexp_le : (t : ℝ) ^ (max (2 * (α - β)) (-1 - 2 * β)) ≤
        (t : ℝ) ^ gcmWorstCaseExp α β l :=
      Real.rpow_le_rpow_of_exponent_le ht1
        (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
    calc x ^ l * ((shiftedResidualJacobiPoly L α β t).eval x) ^ 2
        ≤ L ^ l * ((C_R * (t : ℝ) ^ (max (2 * α) (-1))) / (c_ch ^ 2 * (t : ℝ) ^ (2 * β))) :=
          (mul_le_mul hx_pow hP_sq (sq_nonneg _) (pow_nonneg hL.le l)).trans (by gcongr)
      _ = (C_R / c_ch ^ 2) * L ^ l * (t : ℝ) ^ (max (2 * (α - β)) (-1 - 2 * β)) := by
          rw [← hexp_eq]; ring
      _ ≤ (max C_R C_L / c_ch ^ 2) * L ^ l * (t : ℝ) ^ gcmWorstCaseExp α β l := by
          gcongr; exact le_max_left _ _
  · let u := -y
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [hy_mem.1]⟩
    have hsym : ((jacobiPoly ℝ α β t).eval y) ^ 2 = ((jacobiPoly ℝ β α t).eval u) ^ 2 := by
      have hev := jacobiPoly_eval_neg ℝ α β t u
      rw [show -u = y by dsimp [u]; ring] at hev
      rw [hev, mul_pow, ← pow_mul, mul_comm t 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have hx_pow : x ^ l ≤ L ^ l * (1 - u) ^ l := by
      rw [hx_eq, show 1 + y = 1 - u by dsimp [u]; ring, mul_pow, div_pow]
      exact mul_le_mul_of_nonneg_right
        (div_le_self (pow_nonneg hL.le l) (one_le_pow₀ (by norm_num)))
        (pow_nonneg (by linarith [hu_mem.2]) l)
    have hL_bd := hleft t ht u hu_mem
    have hexp_eq : (t : ℝ) ^ (max (-1) (2 * β - 2 * (l : ℝ))) / (t : ℝ) ^ (2 * β) =
        (t : ℝ) ^ (max (-1 - 2 * β) (-2 * (l : ℝ))) := by
      rw [← Real.rpow_sub ht_pos]; congr 1
      rcases le_total (2 * β - 2 * (l : ℝ)) (-1) with hle | hle
      · rw [max_eq_left hle, max_eq_left (by linarith)]
      · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
    have hexp_le : (t : ℝ) ^ (max (-1 - 2 * β) (-2 * (l : ℝ))) ≤
        (t : ℝ) ^ gcmWorstCaseExp α β l :=
      Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _)
    have hLu_nn : 0 ≤ L ^ l * (1 - u) ^ l :=
      mul_nonneg (pow_nonneg hL.le l) (pow_nonneg (by linarith [hu_mem.2]) l)
    calc x ^ l * ((shiftedResidualJacobiPoly L α β t).eval x) ^ 2
        ≤ L ^ l * (((1 - u) ^ l * ((jacobiPoly ℝ β α t).eval u) ^ 2) /
            (c_ch ^ 2 * (t : ℝ) ^ (2 * β))) := by
          refine (mul_le_mul hx_pow (hsym ▸ hP_sq) (sq_nonneg _) hLu_nn).trans_eq (by ring)
      _ ≤ L ^ l * ((C_L * (t : ℝ) ^ (max (-1) (2 * β - 2 * (l : ℝ)))) /
            (c_ch ^ 2 * (t : ℝ) ^ (2 * β))) := by gcongr
      _ = (C_L / c_ch ^ 2) * L ^ l * (t : ℝ) ^ (max (-1 - 2 * β) (-2 * (l : ℝ))) := by
          rw [← hexp_eq]; ring
      _ ≤ (max C_R C_L / c_ch ^ 2) * L ^ l * (t : ℝ) ^ gcmWorstCaseExp α β l := by
          gcongr; exact le_max_right _ _

end Polynomial

/-! ### 3. Deterministic Convex `L`-Smooth Quadratic Worst-Case Rates and Counterexample -/

namespace Optimization

open _root_.Polynomial _root_.Papers.arxiv_2206_09901.Polynomial

private lemma aeval_apply_of_apply_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) {u : V} {lam : ℝ} (hu : T u = lam • u) (P : ℝ[X]) :
    Polynomial.aeval T P u = (P.eval lam) • u := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (T ^ k) u = (lam ^ k) • u := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hu, smul_smul, pow_succ]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, mul_apply_eq_comp, hpow n, Module.algebraMap_end_apply, smul_smul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma inner_sum_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (f g : Fin d → ℝ) :
    ⟪∑ i : Fin d, f i • b i, ∑ j : Fin d, g j • b j⟫_ℝ = ∑ i : Fin d, f i * g i := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
  have hterm : ∀ j : Fin d, ⟪f i • b i, g j • b j⟫_ℝ = if i = j then f i * g j else 0 := fun j ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> ring
  simp_rw [hterm]; simp

private lemma spectral_quad_bounds {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hSymm : H.IsSymm)
    {L : ℝ} (hSpec : ∀ v : EuclideanSpace ℝ (Fin d),
      0 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (P : ℝ[X]) (v : EuclideanSpace ℝ (Fin d)) {M₁ M₂ : ℝ}
    (hb₁ : ∀ x ∈ Set.Icc 0 L, x * (P.eval x) ^ 2 ≤ M₁)
    (hb₂ : ∀ x ∈ Set.Icc 0 L, x ^ 2 * (P.eval x) ^ 2 ≤ M₂) :
    let w := Polynomial.aeval H.toEuclideanLin P v
    (1 / 2 : ℝ) * ⟪w, H.toEuclideanLin w⟫_ℝ ≤ (1 / 2 : ℝ) * M₁ * ‖v‖ ^ 2 ∧
      ‖H.toEuclideanLin w‖ ^ 2 ≤ M₂ * ‖v‖ ^ 2 := by
  intro w
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let b := hHerm.eigenvectorBasis; let lam := hHerm.eigenvalues
  let c : Fin d → ℝ := fun i ↦ b.repr v i
  have hbi : ∀ i : Fin d, H.toEuclideanLin (b i) = lam i • b i := fun i ↦ by
    simp [b, lam, hHerm.toEuclideanLin_eigenvectorBasis i]
  have hlam_mem : ∀ i : Fin d, lam i ∈ Set.Icc 0 L := fun i ↦ by
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hin : ⟪b i, H.toEuclideanLin (b i)⟫_ℝ = lam i := by
      rw [hbi i, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; ring
    have hs := hSpec (b i); rw [hin, hnorm, one_pow, mul_one] at hs; exact hs
  have hv_sum : v = ∑ i : Fin d, c i • b i := (b.sum_repr v).symm
  have hv_norm : ∑ i : Fin d, (c i) ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    nth_rw 1 [hv_sum, hv_sum] at h1; rw [inner_sum_orthonormalBasis] at h1
    simpa only [sq] using h1
  have hw_sum : w = ∑ i : Fin d, (c i * P.eval (lam i)) • b i := by
    dsimp [w]; nth_rw 1 [hv_sum]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.map_smul, aeval_apply_of_apply_eq_smul H.toEuclideanLin (hbi i) P, smul_smul]
  have hHw_sum : H.toEuclideanLin w = ∑ i : Fin d, (c i * P.eval (lam i) * lam i) • b i := by
    rw [hw_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, hbi i, smul_smul]
  have h1 : ⟪w, H.toEuclideanLin w⟫_ℝ ≤ M₁ * ‖v‖ ^ 2 := by
    rw [hHw_sum, hw_sum, inner_sum_orthonormalBasis, ← hv_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [show (c i * P.eval (lam i)) * (c i * P.eval (lam i) * lam i) =
        (c i) ^ 2 * (lam i * (P.eval (lam i)) ^ 2) by ring,
      mul_le_mul_of_nonneg_left (hb₁ (lam i) (hlam_mem i)) (sq_nonneg (c i))]
  have h2 : ‖H.toEuclideanLin w‖ ^ 2 ≤ M₂ * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hHw_sum, inner_sum_orthonormalBasis, ← hv_norm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [show (c i * P.eval (lam i) * lam i) * (c i * P.eval (lam i) * lam i) =
        (c i) ^ 2 * ((lam i) ^ 2 * (P.eval (lam i)) ^ 2) by ring,
      mul_le_mul_of_nonneg_left (hb₂ (lam i) (hlam_mem i)) (sq_nonneg (c i))]
  exact ⟨by linarith, h2⟩

/-- **Worst-case convergence rates of GCM on convex `L`-smooth quadratics**: for `-1 < α` and
`-1 < β`, there exist `C₁ > 0` and `C₂ > 0` (depending only on `α, β`, uniform across `d`, `L`,
`H`, `xStar`, `x₀`, and `t`) bounding the objective gap by
`C₁ * L * ‖x₀ - xStar‖ ^ 2 * t ^ gcmWorstCaseExp α β 1` and squared gradient norm by
`C₂ * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * t ^ gcmWorstCaseExp α β 2`. -/
theorem gcmIter_worstCase_rates {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {d : ℕ} {L : ℝ}, 0 < L → ∀ (H : Matrix (Fin d) (Fin d) ℝ), H.IsSymm →
        (∀ v : EuclideanSpace ℝ (Fin d),
          0 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2) →
        ∀ (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ), 1 ≤ t →
          quadObj H xStar (gcmIter H xStar L α β x₀ t) - quadObj H xStar xStar ≤
            C₁ * L * ‖x₀ - xStar‖ ^ 2 * (t : ℝ) ^ gcmWorstCaseExp α β 1 ∧
          ‖quadGrad H xStar (gcmIter H xStar L α β x₀ t)‖ ^ 2 ≤
            C₂ * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * (t : ℝ) ^ gcmWorstCaseExp α β 2 := by
  obtain ⟨K₁, hK₁, hsup₁⟩ := sup_pow_mul_shiftedResidualJacobiPoly_sq_le hα hβ 1
  obtain ⟨K₂, hK₂, hsup₂⟩ := sup_pow_mul_shiftedResidualJacobiPoly_sq_le hα hβ 2
  refine ⟨(1 / 2 : ℝ) * K₁, K₂, by positivity, hK₂,
    fun {d L} hL H hSymm hSpec xStar x₀ t ht ↦ ?_⟩
  have hbd := spectral_quad_bounds hSymm hSpec (shiftedResidualJacobiPoly L α β t) (x₀ - xStar)
    (fun x hx ↦ by simpa only [pow_one] using hsup₁ hL t ht x hx) (fun x hx ↦ hsup₂ hL t ht x hx)
  have hiter := gcmIter_eq_aeval_shiftedResidualJacobiPoly H xStar hL hα hβ x₀ t
  exact ⟨by rw [quadObj_sub_eq, hiter]; exact hbd.1.trans_eq (by ring),
    by rw [quadGrad_def, hiter]; exact hbd.2.trans_eq (by ring)⟩

/-- Corollary of `gcmIter_worstCase_rates` under `H.PosSemidef` and `L`-Lipschitz gradient
`LipschitzWith L.toNNReal (quadGrad H xStar)`. -/
theorem gcmIter_worstCase_rates_of_posSemidef_lipschitz {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {d : ℕ} {L : ℝ}, 0 < L → ∀ (H : Matrix (Fin d) (Fin d) ℝ), H.PosSemidef →
        ∀ (xStar x₀ : EuclideanSpace ℝ (Fin d)), LipschitzWith L.toNNReal (quadGrad H xStar) →
          ∀ t : ℕ, 1 ≤ t →
            quadObj H xStar (gcmIter H xStar L α β x₀ t) - quadObj H xStar xStar ≤
              C₁ * L * ‖x₀ - xStar‖ ^ 2 * (t : ℝ) ^ gcmWorstCaseExp α β 1 ∧
            ‖quadGrad H xStar (gcmIter H xStar L α β x₀ t)‖ ^ 2 ≤
              C₂ * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * (t : ℝ) ^ gcmWorstCaseExp α β 2 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := gcmIter_worstCase_rates hα hβ
  refine ⟨C₁, C₂, hC₁, hC₂, fun {d L} hL H hPSD xStar x₀ hLip t ht ↦ ?_⟩
  refine hmain hL H hPSD.isHermitian.isSymm (fun v ↦ ⟨?_, ?_⟩) xStar x₀ t ht
  · have hq := quadObj_nonneg hPSD 0 v; rw [quadObj_def, sub_zero] at hq; linarith
  · have hd := hLip.dist_le_mul (v + xStar) xStar
    simp only [dist_eq_norm, quadGrad_def, add_sub_cancel_right, sub_self, map_zero, sub_zero,
      Real.coe_toNNReal L hL.le] at hd
    exact (real_inner_le_norm v _).trans
      ((mul_le_mul_of_nonneg_left hd (norm_nonneg v)).trans_eq (by ring))

end Optimization

section WorstCaseCounterexample

open _root_.Polynomial _root_.Papers.arxiv_2206_09901.Polynomial Optimization

/-- **Counterexample to the unguarded `2 * (α - β)` worst-case branch on `-1 < α < -1 / 2`**:
at `α = -3 / 4`, `β = -3 / 4`, `L = 1`, `d = 2`, on the positive-definite `1`-smooth quadratic
with Hessian `H = diag(1 / 2, 1)`, minimizer `xStar = 0`, and unit initial vector `x₀`, both
`β - 1 < α` and `β - 2 < α` hold while the objective gap and squared gradient norm grow as
`Ω((2 * m) ^ (1 / 2))` rather than `O(t ^ (2 * (α - β))) = O(1)`. -/
theorem gcm_worstCase_paper_e3_counterexample :
    let α : ℝ := -(3 / 4 : ℝ);
    let β : ℝ := -(3 / 4 : ℝ);
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1];
    let xStar : EuclideanSpace ℝ (Fin 2) := 0;
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1;
    -1 < α ∧ -1 < β ∧ β - 1 < α ∧ β - 2 < α ∧ H.PosDef ∧ H.IsSymm ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        0 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ 1 * ‖v‖ ^ 2) ∧
      ‖x₀ - xStar‖ = 1 ∧
      (∃ c > 0, ∀ m : ℕ, 1 ≤ m → c * ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        quadObj H xStar (gcmIter H xStar 1 α β x₀ (2 * m)) - quadObj H xStar xStar) ∧
      (¬ ∃ C₁ : ℝ, ∀ t : ℕ, 1 ≤ t →
        quadObj H xStar (gcmIter H xStar 1 α β x₀ t) - quadObj H xStar xStar ≤
          C₁ * 1 * (t : ℝ) ^ (2 * (α - β))) ∧
      (¬ ∃ C₂ : ℝ, ∀ t : ℕ, 1 ≤ t →
        ‖quadGrad H xStar (gcmIter H xStar 1 α β x₀ t)‖ ^ 2 ≤
          C₂ * 1 ^ 2 * (t : ℝ) ^ (2 * (α - β))) := by
  intro α β H xStar x₀
  have hα : -1 < α := by norm_num [α]
  have hH_pos : H.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hH_apply : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      (H.toEuclideanLin v) i = (if i = 0 then (1 / 2 : ℝ) else 1) * v i := fun v i ↦ by
    simp only [H, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; fin_cases i <;> simp
  have hH_spec : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ 1 * ‖v‖ ^ 2 := fun v ↦ by
    have hin : ⟪v, H.toEuclideanLin v⟫_ℝ = (1 / 2 : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, hH_apply v 0, hH_apply v 1]
      simp only [RCLike.inner_apply, conj_trivial]; norm_num; ring
    have hnsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    rw [hin, hnsq]; constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hx₀_norm : ‖x₀ - xStar‖ = 1 := by simp [x₀, xStar]
  have hx₀_eig : H.toEuclideanLin x₀ = (1 / 2 : ℝ) • x₀ := by
    ext i; rw [hH_apply x₀ i, PiLp.smul_apply, smul_eq_mul]; fin_cases i <;> simp [x₀]
  have hiter_eq : ∀ t : ℕ, gcmIter H xStar 1 α β x₀ t =
      ((shiftedResidualJacobiPoly 1 α β t).eval (1 / 2)) • x₀ := fun t ↦ by
    have h := gcmIter_eq_aeval_shiftedResidualJacobiPoly H xStar zero_lt_one hα hα x₀ t
    simp only [xStar, sub_zero] at h
    rw [h, Optimization.aeval_apply_of_apply_eq_smul H.toEuclideanLin hx₀_eig]
  have hP_eval : ∀ t : ℕ, ((shiftedResidualJacobiPoly 1 α β t).eval (1 / 2)) ^ 2 =
      ((jacobiPoly ℝ α α t).eval 0) ^ 2 / (Ring.choose ((t : ℝ) + α) t) ^ 2 := fun t ↦ by
    change ((shiftedResidualJacobiPoly 1 α α t).eval (1 / 2)) ^ 2 = _
    rw [shiftedResidualJacobiPoly_def, eval_mul, eval_C, eval_comp,
      show (C (2 / (1 : ℝ)) * X - 1 : ℝ[X]).eval (1 / 2 : ℝ) = 0 by simp,
      eval_neg_one_jacobiPoly, mul_pow, inv_pow, mul_pow, ← pow_mul, mul_comm t 2, pow_mul,
      neg_one_sq, one_pow, one_mul, add_comm α (t : ℝ), div_eq_inv_mul]
  have hobj_eq : ∀ t : ℕ, quadObj H xStar (gcmIter H xStar 1 α β x₀ t) - quadObj H xStar xStar =
      (1 / 4 : ℝ) * (((jacobiPoly ℝ α α t).eval 0) ^ 2 / (Ring.choose ((t : ℝ) + α) t) ^ 2) :=
    fun t ↦ by
      rw [quadObj_sub_eq, hiter_eq t]
      simp only [xStar, sub_zero, map_smul, hx₀_eig, smul_smul, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖x₀‖ = 1 by simpa [xStar] using hx₀_norm, one_pow, mul_one, ← hP_eval t]; ring
  have hgrad_eq : ∀ t : ℕ, ‖quadGrad H xStar (gcmIter H xStar 1 α β x₀ t)‖ ^ 2 =
      (1 / 4 : ℝ) * (((jacobiPoly ℝ α α t).eval 0) ^ 2 / (Ring.choose ((t : ℝ) + α) t) ^ 2) :=
    fun t ↦ by
      rw [quadGrad_def, hiter_eq t]
      simp only [xStar, sub_zero, map_smul, hx₀_eig, smul_smul, norm_smul, Real.norm_eq_abs,
        show ‖x₀‖ = 1 by simpa [xStar] using hx₀_norm, mul_one, mul_pow, sq_abs, ← hP_eval t]; ring
  obtain ⟨_, C_ch, _, hC_ch, hchoose⟩ := isTheta_ringChoose_add_nat_of_one_le hα
  have hgrowth : ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c * ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      quadObj H xStar (gcmIter H xStar 1 α β x₀ (2 * m)) - quadObj H xStar xStar := by
    obtain ⟨c₀, hc₀, hzero_lb⟩ := exists_const_mul_rpow_le_abs_eval_zero_jacobiPoly_even hα
    refine ⟨(1 / 4 : ℝ) * (c₀ / C_ch) ^ 2, by positivity, fun m hm ↦ ?_⟩
    have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (show 0 < 2 * m by omega)
    have hch_pos : 0 < Ring.choose (((2 * m : ℕ) : ℝ) + α) (2 * m) := by
      rw [show ((2 * m : ℕ) : ℝ) + α = ((2 * m : ℕ) : ℝ) + (α + 1) - 1 by ring]
      exact ring_choose_add_sub_one_pos (by linarith) (2 * m)
    have hnum : (c₀ * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
        ((jacobiPoly ℝ α α (2 * m)).eval 0) ^ 2 := by
      rw [← sq_abs ((jacobiPoly ℝ α α (2 * m)).eval 0)]
      exact pow_le_pow_left₀ (by positivity) (hzero_lb m hm) 2
    have hden := pow_le_pow_left₀ hch_pos.le (hchoose (2 * m) (by omega)).2 2
    have hrpow : (((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 / (((2 * m : ℕ) : ℝ) ^ α) ^ 2 =
        ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul h2m_pos.le,
        ← Real.rpow_natCast (_ ^ α) 2, ← Real.rpow_mul h2m_pos.le, ← Real.rpow_sub h2m_pos]
      congr 1; norm_num [α]
    rw [hobj_eq (2 * m)]
    calc (1 / 4 : ℝ) * (c₀ / C_ch) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        = (1 / 4 : ℝ) * ((c₀ * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 /
            (C_ch * ((2 * m : ℕ) : ℝ) ^ α) ^ 2) := by rw [← hrpow]; field_simp [hC_ch.ne']
      _ ≤ (1 / 4 : ℝ) * (((jacobiPoly ℝ α α (2 * m)).eval 0) ^ 2 /
            (Ring.choose (((2 * m : ℕ) : ℝ) + α) (2 * m)) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _) hnum (sq_pos_of_pos hch_pos) hden)
            (by positivity)
  have hnot_bdd : ¬ ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      (1 / 4 : ℝ) * (((jacobiPoly ℝ α α t).eval 0) ^ 2 / (Ring.choose ((t : ℝ) + α) t) ^ 2) ≤
        C := by
    rintro ⟨C, hC⟩; obtain ⟨c, hc, hlb⟩ := hgrowth
    have hC_nn : 0 ≤ C := by
      have hl1 := hlb 1 le_rfl; rw [hobj_eq (2 * 1)] at hl1
      exact le_trans (by positivity) (hl1.trans (hC 2 (by omega)))
    let M : ℕ := Nat.ceil ((C / c) ^ 2) + 1
    have hM_gt : (C / c) ^ 2 < (2 * M : ℕ) := (Nat.le_ceil _).trans_lt (by
      dsimp [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((C / c) ^ 2))])
    have hgt : C < c * ((2 * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) := (div_lt_iff₀' hc).mp (by
      rw [← Real.sqrt_eq_rpow]; exact (Real.lt_sqrt (div_nonneg hC_nn hc.le)).mpr hM_gt)
    have hle1 := hlb M (by omega); rw [hobj_eq (2 * M)] at hle1; linarith [hC (2 * M) (by omega)]
  refine ⟨hα, hα, by norm_num [α, β], by norm_num [α, β], hH_pos, hH_pos.isHermitian.isSymm,
    hH_spec, hx₀_norm, hgrowth, ?_, ?_⟩
  · rintro ⟨C₁, hC₁⟩; exact hnot_bdd ⟨C₁, fun t ht ↦ by
      have h := hC₁ t ht; rw [hobj_eq t, show α - β = 0 by ring] at h; simpa using h⟩
  · rintro ⟨C₂, hC₂⟩; exact hnot_bdd ⟨C₂, fun t ht ↦ by
      have h := hC₂ t ht; rw [hgrad_eq t, show α - β = 0 by ring] at h; simpa using h⟩

end WorstCaseCounterexample

/-! ### 4. Gamma Distribution Moments and Generalized Laguerre Orthogonality -/

namespace ProbabilityTheory

open _root_.ProbabilityTheory _root_.Polynomial TauCeti.Probability

/-- Every Gamma distribution `gammaMeasure a r` (`0 < a`, `0 < r`) has finite polynomial moments. -/
theorem hasFiniteMoments_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasFiniteMoments (gammaMeasure a r) :=
  hasFiniteMoments_iff.mpr fun n ↦ integrable_pow_gammaMeasure ha hr n

/-- `gammaMeasure a r` is concentrated on `[0, ∞)` almost everywhere. -/
theorem ae_nonneg_gammaMeasure (a r : ℝ) : ∀ᵐ x ∂(gammaMeasure a r), 0 ≤ x :=
  (ae_pos_gammaMeasure a r).mono fun _ hx ↦ hx.le

/-- Polynomial moment positivity for `gammaMeasure (α + 1) 1` (`-1 < α`): for every nonzero
polynomial `Q : ℝ[X]` and `k : ℕ`, `0 < ∫ x, Q.eval x ^ 2 * x ^ k ∂(gammaMeasure (α + 1) 1)`. -/
theorem integral_eval_sq_mul_pow_gammaMeasure_pos {α : ℝ} (hα : -1 < α) {Q : ℝ[X]}
    (hQ : Q ≠ 0) (k : ℕ) :
    0 < ∫ x, Q.eval x ^ 2 * x ^ k ∂(gammaMeasure (α + 1) 1) := by
  have ha : 0 < α + 1 := by linarith
  have hint : Integrable (fun x : ℝ ↦ Q.eval x ^ 2 * x ^ k) (gammaMeasure (α + 1) 1) := by
    rw [show (fun x : ℝ ↦ Q.eval x ^ 2 * x ^ k) = fun x : ℝ ↦ (Q ^ 2 * X ^ k).eval x by ext x; simp]
    exact integrable_eval_of_hasFiniteMoments (hasFiniteMoments_gammaMeasure ha zero_lt_one) _
  have hae_nn : 0 ≤ᵐ[gammaMeasure (α + 1) 1] fun x : ℝ ↦ Q.eval x ^ 2 * x ^ k :=
    (ae_nonneg_gammaMeasure (α + 1) 1).mono fun _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx k)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hae_nn) fun hzero ↦ ?_
  have hIoi := integral_gammaMeasure_eq_integral_Ioi ha zero_lt_one
    (fun x : ℝ ↦ Q.eval x ^ 2 * x ^ k)
  rw [← hzero] at hIoi
  let g : ℝ → ℝ := fun x ↦
    (1 ^ (α + 1) / Real.Gamma (α + 1) * x ^ (α + 1 - 1) * Real.exp (-(1 * x))) *
      (Q.eval x ^ 2 * x ^ k)
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrable_gammaMeasure_iff_integrableOn_Ioi ha zero_lt_one _).mp hint
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos ha
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.out.le _))
      (Real.exp_pos _).le) (mul_nonneg (sq_nonneg _) (pow_nonneg hx.out.le k))
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl hx.out.ne')) (by fun_prop)).mul
      (by fun_prop)
  have hg_eqOn : Set.EqOn g 0 (Set.Ioi 0) := Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hIoi.symm) isOpen_Ioi hg_cont
    continuousOn_const
  have hQ_roots : ∀ m : ℕ, Q.eval ((m : ℝ) + 1) = 0 := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hgm := hg_eqOn hm_pos
    simp only [g, Pi.zero_apply, Real.one_rpow, one_mul, add_sub_cancel_right] at hgm
    have hprod_ne :
        (1 / Real.Gamma (α + 1) * ((m : ℝ) + 1) ^ α * Real.exp (-((m : ℝ) + 1))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (one_div_ne_zero (Real.Gamma_pos_of_pos ha).ne')
        (Real.rpow_pos_of_pos hm_pos α).ne') (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hgm).elim (fun h1 ↦ absurd h1 hprod_ne) fun h2 ↦
      (mul_eq_zero.mp h2).elim sq_eq_zero_iff.mp fun hk2 ↦ absurd hk2 (pow_ne_zero k hm_pos.ne')
  let s : Finset ℝ := (Finset.range (Q.natDegree + 1)).image (fun m : ℕ ↦ (m : ℝ) + 1)
  have hs_card : s.card = Q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by exact_mod_cast add_right_cancel hab),
      Finset.card_range]
  have hs_sub : s ⊆ Q.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (hQ_roots m))
  have hcard_le : s.card ≤ Q.natDegree :=
    (Finset.card_le_card hs_sub).trans ((Multiset.toFinset_card_le Q.roots).trans (card_roots' Q))
  omega

/-- Power-weighted Gamma measure shift: integrating `f x * x ^ k` against `gammaMeasure (α + 1) 1`
equals `(Gamma (α + 1 + k) / Gamma (α + 1))` times the integral against
`gammaMeasure (α + 1 + k) 1`. -/
theorem integral_mul_pow_gammaMeasure_eq {α : ℝ} (hα : -1 < α) (k : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x * x ^ k ∂(gammaMeasure (α + 1) 1) =
      (Real.Gamma (α + 1 + k) / Real.Gamma (α + 1)) * ∫ x, f x ∂(gammaMeasure (α + 1 + k) 1) := by
  have ha1 : 0 < α + 1 := by linarith
  have hak : 0 < α + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [integral_gammaMeasure_eq_integral_Ioi ha1 zero_lt_one,
    integral_gammaMeasure_eq_integral_Ioi hak zero_lt_one, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  simp only [smul_eq_mul, Real.one_rpow, one_mul]
  have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
  have hGk : Real.Gamma (α + 1 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hak).ne'
  have hx_pow : x ^ (α + 1 - 1) * x ^ k = x ^ (α + 1 + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]; congr 1; ring
  calc 1 / Real.Gamma (α + 1) * x ^ (α + 1 - 1) * Real.exp (-x) * (f x * x ^ k)
      = 1 / Real.Gamma (α + 1) * (x ^ (α + 1 - 1) * x ^ k) * Real.exp (-x) * f x := by ring
    _ = (Real.Gamma (α + 1 + (k : ℝ)) / Real.Gamma (α + 1)) *
          (1 / Real.Gamma (α + 1 + (k : ℝ)) * x ^ (α + 1 + (k : ℝ) - 1) * Real.exp (-x) * f x) := by
        rw [hx_pow]; field_simp [hG1, hGk]

/-- Linear-factor Gamma measure shift: `∫ x, f x * x ∂(gammaMeasure (α + 1) 1) =
(α + 1) * ∫ x, f x ∂(gammaMeasure (α + 2) 1)` for `-1 < α`. -/
theorem integral_mul_x_gammaMeasure_eq {α : ℝ} (hα : -1 < α) (f : ℝ → ℝ) :
    ∫ x, f x * x ∂(gammaMeasure (α + 1) 1) = (α + 1) * ∫ x, f x ∂(gammaMeasure (α + 2) 1) := by
  have ha_pos : 0 < α + 1 := by linarith
  have h := integral_mul_pow_gammaMeasure_eq hα 1 f; simp only [pow_one, Nat.cast_one] at h
  have hG : Real.Gamma (α + 1 + 1) / Real.Gamma (α + 1) = α + 1 := by
    rw [show α + 1 + (1 : ℝ) = (α + 1) + 1 by ring, Real.Gamma_add_one ha_pos.ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha_pos).ne']
  rw [h, hG, show α + 1 + (1 : ℝ) = α + 2 by ring]

end ProbabilityTheory

namespace Polynomial

open _root_.Polynomial _root_.ProbabilityTheory TauCeti.Probability

private lemma integral_gammaMeasure_eq_inv_Gamma_mul_Ioi {β : ℝ} (hβ : -1 < β) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gammaMeasure (β + 1) 1) =
      (Real.Gamma (β + 1))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), f x * (x ^ β * Real.exp (-x)) := by
  rw [integral_gammaMeasure_eq_integral_Ioi (by linarith : 0 < β + 1) zero_lt_one,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [smul_eq_mul, Real.one_rpow, one_mul, add_sub_cancel_right]; ring

/-- Mutual orthogonality of generalized Laguerre polynomials `genLaguerre ℝ β` (`-1 < β`) under
`gammaMeasure (β + 1) 1`. -/
theorem integral_genLaguerre_mul_gammaMeasure_eq_zero {β : ℝ} (hβ : -1 < β) {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ x, (genLaguerre ℝ β m).eval x * (genLaguerre ℝ β n).eval x ∂(gammaMeasure (β + 1) 1) = 0 := by
  rw [integral_gammaMeasure_eq_inv_Gamma_mul_Ioi hβ, integral_genLaguerre_mul_eq_zero hβ hmn,
    mul_zero]

/-- Orthogonality of `genLaguerre ℝ β n` (`-1 < β`) to every polynomial `Q` with `Q.natDegree < n`
under `gammaMeasure (β + 1) 1`. -/
theorem integral_poly_mul_genLaguerre_gammaMeasure_eq_zero {β : ℝ} (hβ : -1 < β) {n : ℕ}
    {Q : ℝ[X]} (hQ : Q.natDegree < n) :
    ∫ x, Q.eval x * (genLaguerre ℝ β n).eval x ∂(gammaMeasure (β + 1) 1) = 0 := by
  rw [integral_gammaMeasure_eq_inv_Gamma_mul_Ioi hβ, integral_poly_mul_genLaguerre_eq_zero hβ hQ,
    mul_zero]

/-- Squared `L²` norm of `genLaguerre ℝ β n` (`-1 < β`) under `gammaMeasure (β + 1) 1`:
`∫ L_n^{(β)}(x) ^ 2 d(gammaMeasure (β + 1) 1) = Ring.choose (β + n) n`. -/
theorem integral_genLaguerre_sq_gammaMeasure {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    ∫ x, ((genLaguerre ℝ β n).eval x) ^ 2 ∂(gammaMeasure (β + 1) 1) = Ring.choose (β + n) n := by
  have hG : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [integral_gammaMeasure_eq_inv_Gamma_mul_Ioi hβ,
    show (∫ x in Set.Ioi (0 : ℝ), ((genLaguerre ℝ β n).eval x) ^ 2 * (x ^ β * Real.exp (-x))) =
      ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ β n).eval x * (genLaguerre ℝ β n).eval x * (x ^ β * Real.exp (-x)) by
      simp_rw [sq],
    integral_genLaguerre_mul hβ n n]
  simp only [↓reduceIte, Gamma_add_nat_add_one_div_factorial hβ n, inv_mul_cancel_left₀ hG]

/-- Generalized binomial hockey-stick identity:
`∑ k ∈ Finset.range (t + 1), Ring.choose (β + k) k = Ring.choose (β + 1 + t) t`. -/
theorem sum_ringChoose_add_nat_range_succ (β : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), Ring.choose (β + (k : ℝ)) k = Ring.choose (β + 1 + (t : ℝ)) t := by
  simpa only [Polynomial.eval_finsetSum, eval_zero_genLaguerre] using
    congrArg (Polynomial.eval 0) (sum_genLaguerre_range_succ β t)

/-! ### 5. Laguerre Residual Optimality and Average-Case Rates on Gamma Distributions -/

/-- General moment-order optimality of shifted residual Laguerre polynomials on
`gammaMeasure (α + 1) 1`: for `-1 < α` and `l, t : ℕ`, `laguerreResidualPoly (α + l + 1) t`
equals `optimalResidualPoly (gammaMeasure (α + 1) 1) l t`. -/
theorem laguerreResidualPoly_add_eq_optimalResidualPoly {α : ℝ} (hα : -1 < α) (l t : ℕ) :
    laguerreResidualPoly (α + (l : ℝ) + 1) t =
      optimalResidualPoly (gammaMeasure (α + 1) 1) l t := by
  have hαl : -1 < α + (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  refine eq_optimalResidualPoly_of_orthogonal
    (ProbabilityTheory.hasFiniteMoments_gammaMeasure (by linarith) zero_lt_one)
    (ProbabilityTheory.ae_nonneg_gammaMeasure (α + 1) 1)
    (fun _ hQ ↦ ProbabilityTheory.integral_eval_sq_mul_pow_gammaMeasure_pos hα hQ (l + 2))
    (natDegree_laguerreResidualPoly hαl t).le (eval_zero_laguerreResidualPoly hαl t) fun Q hQ ↦ ?_
  rw [ProbabilityTheory.integral_mul_pow_gammaMeasure_eq hα (l + 1),
    show α + 1 + ((l + 1 : ℕ) : ℝ) = (α + (l : ℝ) + 1) + 1 by push_cast; ring]
  have horth : ∫ x, (laguerreResidualPoly (α + (l : ℝ) + 1) t).eval x * Q.eval x
      ∂(gammaMeasure ((α + (l : ℝ) + 1) + 1) 1) = 0 := by
    rw [laguerreResidualPoly_def]
    have hfun : (fun x : ℝ ↦
        (C ((genLaguerre ℝ (α + (l : ℝ) + 1) t).eval 0)⁻¹ *
          genLaguerre ℝ (α + (l : ℝ) + 1) t).eval x * Q.eval x) =
        fun x : ℝ ↦ ((genLaguerre ℝ (α + (l : ℝ) + 1) t).eval 0)⁻¹ *
          (Q.eval x * (genLaguerre ℝ (α + (l : ℝ) + 1) t).eval x) := by
      ext x; simp only [eval_mul, eval_C]; ring
    rw [hfun, integral_const_mul, integral_poly_mul_genLaguerre_gammaMeasure_eq_zero hαl hQ,
      mul_zero]
  rw [horth, mul_zero]

/-- **Optimality of `laguerreResidualPoly (α + 2) t` for the objective gap on
`gammaMeasure (α + 1) 1`** (`l = 1`): for `-1 < α` and all `t : ℕ`,
`laguerreResidualPoly (α + 2) t = optimalResidualPoly (gammaMeasure (α + 1) 1) 1 t`. -/
theorem laguerreResidualPoly_eq_optimalResidualPoly {α : ℝ} (hα : -1 < α) (t : ℕ) :
    laguerreResidualPoly (α + 2) t = optimalResidualPoly (gammaMeasure (α + 1) 1) 1 t := by
  simpa only [Nat.cast_one, show α + (1 : ℝ) + 1 = α + 2 by ring] using
    laguerreResidualPoly_add_eq_optimalResidualPoly hα 1 t

/-- **Exact closed-form weighted `L²` integral of `laguerreResidualPoly (α + 2) t` under
`gammaMeasure (α + 1) 1`**:
`∫ P_t^{(α + 2)}(x) ^ 2 * x d(gammaMeasure (α + 1) 1) = (α + 1) / Ring.choose (α + 2 + t) t`. -/
theorem integral_laguerreResidualPoly_sq_mul_x_gammaMeasure {α : ℝ} (hα : -1 < α) (t : ℕ) :
    ∫ x, ((laguerreResidualPoly (α + 2) t).eval x) ^ 2 * x ∂(gammaMeasure (α + 1) 1) =
      (α + 1) / Ring.choose (α + 2 + (t : ℝ)) t := by
  have hα1 : -1 < α + 1 := by linarith
  have hfm2 := ProbabilityTheory.hasFiniteMoments_gammaMeasure (by linarith : 0 < α + 2) zero_lt_one
  have hsum_sq : ∫ x, ((genLaguerre ℝ (α + 2) t).eval x) ^ 2 ∂(gammaMeasure (α + 2) 1) =
      Ring.choose (α + 2 + (t : ℝ)) t := by
    have htel : genLaguerre ℝ (α + 2) t = ∑ k ∈ Finset.range (t + 1), genLaguerre ℝ (α + 1) k := by
      simpa only [show (α + 1) + 1 = α + 2 by ring] using
        (sum_genLaguerre_range_succ (α + 1) t).symm
    have hpi : ∫ x, ((genLaguerre ℝ (α + 2) t).eval x) ^ 2 ∂(gammaMeasure (α + 2) 1) =
        polyInner (gammaMeasure (α + 2) 1) (genLaguerre ℝ (α + 2) t) (genLaguerre ℝ (α + 2) t) := by
      simp_rw [polyInner_def, sq]
    rw [hpi, htel, polyInner_sum_left hfm2,
      Finset.sum_congr rfl fun j _ ↦ polyInner_sum_right hfm2 _ _ _]
    have hdiag : ∀ j ∈ Finset.range (t + 1),
        ∑ k ∈ Finset.range (t + 1),
          polyInner (gammaMeasure (α + 2) 1) (genLaguerre ℝ (α + 1) j) (genLaguerre ℝ (α + 1) k) =
          Ring.choose (α + 1 + (j : ℝ)) j := fun j hj ↦ by
      rw [Finset.sum_eq_single j]
      · rw [polyInner_def, show α + 2 = (α + 1) + 1 by ring]
        simpa only [sq] using integral_genLaguerre_sq_gammaMeasure hα1 j
      · intro k _ hkj; rw [polyInner_def, show α + 2 = (α + 1) + 1 by ring]
        exact integral_genLaguerre_mul_gammaMeasure_eq_zero hα1 hkj.symm
      · intro hnot; exact absurd hj hnot
    rw [Finset.sum_congr rfl hdiag, sum_ringChoose_add_nat_range_succ (α + 1) t]; congr 1; ring
  have hch_pos : 0 < Ring.choose (α + 2 + (t : ℝ)) t := by
    rw [show α + 2 + (t : ℝ) = (t : ℝ) + (α + 3) - 1 by ring]
    exact ring_choose_add_sub_one_pos (by linarith) t
  rw [ProbabilityTheory.integral_mul_x_gammaMeasure_eq hα]
  have hpull : ∫ x, ((laguerreResidualPoly (α + 2) t).eval x) ^ 2 ∂(gammaMeasure (α + 2) 1) =
      (Ring.choose (α + 2 + (t : ℝ)) t)⁻¹ ^ 2 *
        ∫ x, ((genLaguerre ℝ (α + 2) t).eval x) ^ 2 ∂(gammaMeasure (α + 2) 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [laguerreResidualPoly_def, eval_mul, eval_C, eval_zero_genLaguerre, mul_pow]
  rw [hpull, hsum_sq]; field_simp [hch_pos.ne']

/-- Global minimality of `laguerreResidualPoly (α + 2) t` among degree-`≤ t` residual polynomials
for `∫ P(x) ^ 2 * x d(gammaMeasure (α + 1) 1)`. -/
theorem integral_laguerreResidualPoly_sq_mul_x_le {α : ℝ} (hα : -1 < α) {t : ℕ} {P : ℝ[X]}
    (hP_deg : P.natDegree ≤ t) (hP_zero : P.eval 0 = 1) :
    ∫ x, ((laguerreResidualPoly (α + 2) t).eval x) ^ 2 * x ∂(gammaMeasure (α + 1) 1) ≤
      ∫ x, P.eval x ^ 2 * x ∂(gammaMeasure (α + 1) 1) := by
  rw [laguerreResidualPoly_eq_optimalResidualPoly hα t]
  simpa only [pow_one] using integral_optimalResidualPoly_le
    (ProbabilityTheory.hasFiniteMoments_gammaMeasure (by linarith) zero_lt_one)
    (ProbabilityTheory.ae_nonneg_gammaMeasure (α + 1) 1)
    (fun _ hQ ↦ ProbabilityTheory.integral_eval_sq_mul_pow_gammaMeasure_pos hα hQ 3) hP_deg hP_zero

/-- Strict minimality of `laguerreResidualPoly (α + 2) t` among distinct degree-`≤ t` residual
polynomials. -/
theorem integral_laguerreResidualPoly_sq_mul_x_lt {α : ℝ} (hα : -1 < α) {t : ℕ} {P : ℝ[X]}
    (hP_deg : P.natDegree ≤ t) (hP_zero : P.eval 0 = 1) (hne : P ≠ laguerreResidualPoly (α + 2) t) :
    ∫ x, ((laguerreResidualPoly (α + 2) t).eval x) ^ 2 * x ∂(gammaMeasure (α + 1) 1) <
      ∫ x, P.eval x ^ 2 * x ∂(gammaMeasure (α + 1) 1) := by
  rw [laguerreResidualPoly_eq_optimalResidualPoly hα t] at hne ⊢
  simpa only [pow_one] using integral_optimalResidualPoly_lt
    (ProbabilityTheory.hasFiniteMoments_gammaMeasure (by linarith) zero_lt_one)
    (ProbabilityTheory.ae_nonneg_gammaMeasure (α + 1) 1)
    (fun _ hQ ↦ ProbabilityTheory.integral_eval_sq_mul_pow_gammaMeasure_pos hα hQ 3)
    hP_deg hP_zero hne

/-- **Asymptotic `Θ(t ^ (-(α + 2)))` decay rate of `laguerreResidualPoly (α + 2) t` on
`gammaMeasure (α + 1) 1`**. -/
theorem integral_laguerreResidualPoly_sq_mul_x_isTheta {α : ℝ} (hα : -1 < α) :
    (fun t : ℕ ↦ ∫ x, ((laguerreResidualPoly (α + 2) t).eval x) ^ 2 * x
      ∂(gammaMeasure (α + 1) 1)) =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(α + 2))) := by
  have ha1 : 0 < α + 1 := by linarith
  obtain ⟨c, C, hc, hC, hch⟩ := isTheta_ringChoose_add_nat (β := α + 2) (by linarith)
  refine ⟨Asymptotics.IsBigO.of_bound ((α + 1) / c) ?_,
    Asymptotics.IsBigO.of_bound (C / (α + 1)) ?_⟩
  · filter_upwards [hch, eventually_ge_atTop 1] with t ht ht1
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hrp_pos : 0 < (t : ℝ) ^ (α + 2) := Real.rpow_pos_of_pos ht_pos _
    have hrp_neg_pos : 0 < (t : ℝ) ^ (-(α + 2)) := Real.rpow_pos_of_pos ht_pos _
    rw [integral_laguerreResidualPoly_sq_mul_x_gammaMeasure hα t,
      show α + 2 + (t : ℝ) = (t : ℝ) + (α + 2) by ring]
    have hch_pos : 0 < Ring.choose ((t : ℝ) + (α + 2)) t := lt_of_lt_of_le (by positivity) ht.1
    rw [Real.norm_of_nonneg (div_nonneg ha1.le hch_pos.le), Real.norm_of_nonneg hrp_neg_pos.le]
    refine (div_le_div_of_nonneg_left ha1.le (by positivity) ht.1).trans_eq ?_
    rw [Real.rpow_neg ht_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
  · filter_upwards [hch, eventually_ge_atTop 1] with t ht ht1
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hrp_neg_pos : 0 < (t : ℝ) ^ (-(α + 2)) := Real.rpow_pos_of_pos ht_pos _
    rw [integral_laguerreResidualPoly_sq_mul_x_gammaMeasure hα t,
      show α + 2 + (t : ℝ) = (t : ℝ) + (α + 2) by ring]
    have hch_pos : 0 < Ring.choose ((t : ℝ) + (α + 2)) t := lt_of_lt_of_le (by positivity) ht.1
    rw [Real.norm_of_nonneg hrp_neg_pos.le, Real.norm_of_nonneg (div_nonneg ha1.le hch_pos.le)]
    have hle := div_le_div_of_nonneg_left ha1.le hch_pos ht.2
    have hid : (C / (α + 1)) * ((α + 1) / (C * (t : ℝ) ^ (α + 2))) = (t : ℝ) ^ (-(α + 2)) := by
      rw [Real.rpow_neg ht_pos.le]; field_simp [ha1.ne', hC.ne']
    exact hid.symm.le.trans (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Asymptotic lower bound across all residual polynomial sequences on `gammaMeasure (α + 1) 1`:
for any sequence `P` with `(P t).natDegree ≤ t` and `(P t).eval 0 = 1`,
`(t : ℝ) ^ (-(α + 2)) =O[atTop] (∫ (P t)(x)^2 * x d(gammaMeasure (α + 1) 1))`. -/
theorem optimal_rate_gammaMeasure_isBigO {α : ℝ} (hα : -1 < α) {P : ℕ → ℝ[X]}
    (hdeg : ∀ t, (P t).natDegree ≤ t) (hzero : ∀ t, (P t).eval 0 = 1) :
    (fun t : ℕ ↦ (t : ℝ) ^ (-(α + 2))) =O[atTop]
      (fun t : ℕ ↦ ∫ x, (P t).eval x ^ 2 * x ∂(gammaMeasure (α + 1) 1)) := by
  refine (integral_laguerreResidualPoly_sq_mul_x_isTheta hα).symm.isBigO.trans ?_
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
  have hle := integral_laguerreResidualPoly_sq_mul_x_le hα (hdeg t) (hzero t)
  have hnn1 : 0 ≤ ∫ x, ((laguerreResidualPoly (α + 2) t).eval x) ^ 2 * x
      ∂(gammaMeasure (α + 1) 1) :=
    integral_nonneg_of_ae ((ProbabilityTheory.ae_nonneg_gammaMeasure (α + 1) 1).mono fun _ hx ↦
      mul_nonneg (sq_nonneg _) hx)
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg (hnn1.trans hle), one_mul]; exact hle

end Polynomial

namespace ProbabilityTheory

open _root_.ProbabilityTheory _root_.Polynomial _root_.Papers.arxiv_2206_09901.Polynomial
  Optimization

private lemma integrable_trace_pow_of_expectedSpectralDist_gamma {Ω : Type*} [MeasureSpace Ω]
    {d : ℕ} (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef)
    (hH_meas : AEMeasurable H ℙ) {α : ℝ} (hα : -1 < α)
    (hESD : expectedSpectralDist hd H hH = gammaMeasure (α + 1) 1) (m : ℕ) :
    Integrable (fun ω ↦ (H ω ^ m).trace) ℙ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hae_meas : AEMeasurable (empiricalSpectralDist hd H hH) ℙ := by
    have hsub : AEMeasurable (fun ω ↦ (⟨H ω, (hH ω).isHermitian⟩ :
        {A : Matrix (Fin d) (Fin d) ℝ // A.IsHermitian})) ℙ := by
      change AEMeasurable (Set.codRestrict H {A | A.IsHermitian} fun ω ↦ (hH ω).isHermitian) ℙ
      exact hH_meas.subtype_mk
    exact (measurable_subtype_coe.comp Matrix.measurable_spectralMeasure).comp_aemeasurable hsub
  have hm_int : Integrable (fun lam : ℝ ↦ lam ^ m) (expectedSpectralDist hd H hH) :=
    hESD ▸ TauCeti.Probability.integrable_pow_gammaMeasure (by linarith) zero_lt_one m
  have hfin := hm_int.hasFiniteIntegral
  rw [HasFiniteIntegral, expectedSpectralDist_def,
    Measure.lintegral_bind hae_meas (continuous_pow m).measurable.eNorm.aemeasurable] at hfin
  have hω : ∀ ω, ∫⁻ lam, ‖lam ^ m‖ₑ ∂(empiricalSpectralDist hd H hH ω) =
      ‖(d : ℝ)⁻¹ * (H ω ^ m).trace‖ₑ := fun ω ↦ by
    rw [empiricalSpectralDist_def, Matrix.lintegral_spectralMeasure, Fintype.card_fin]
    have heig : ∀ i : Fin d, 0 ≤ (hH ω).isHermitian.eigenvalues i ^ m := fun i ↦
      pow_nonneg ((hH ω).eigenvalues_pos i).le m
    have htr_eq : ∑ i : Fin d, (hH ω).isHermitian.eigenvalues i ^ m = (H ω ^ m).trace := by
      simpa using ((hH ω).isHermitian.trace_pow_eq_sum_eigenvalues_pow m).symm
    have hsum : ∑ i : Fin d, ‖(hH ω).isHermitian.eigenvalues i ^ m‖ₑ =
        ENNReal.ofReal (H ω ^ m).trace := by
      simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (heig _)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ heig i, htr_eq]
    have htr : 0 ≤ (H ω ^ m).trace := htr_eq ▸ Finset.sum_nonneg fun i _ ↦ heig i
    rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd),
      ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (by positivity) htr)]
  simp_rw [hω] at hfin
  have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (A ^ m).trace) := by fun_prop
  have hint_scaled : Integrable (fun ω ↦ (d : ℝ)⁻¹ * (H ω ^ m).trace) ℙ :=
    ⟨(hcont.measurable.comp_aemeasurable hH_meas).aestronglyMeasurable.const_mul _, hfin⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact (hint_scaled.const_mul (d : ℝ)).congr
    (Filter.Eventually.of_forall fun ω ↦ mul_inv_cancel_left₀ hd_ne _)

/-- **End-to-end Laguerre method rates and global optimality on random SPD quadratics with Gamma
expected spectral distribution**: when `H` has expected spectral distribution
`gammaMeasure (α + 1) 1` (`-1 < α`) and is independent of `x₀ - xStar` with isotropic covariance
`𝔼[(x₀ - xStar)(x₀ - xStar)ᵀ] = R^2 I_d`, the `(α + 2)`-tuned Laguerre method achieves exact
expected objective gap `(d * R^2 / 2) * ((α + 1) / Ring.choose (α + 2 + t) t)`, asymptotic rate
`Θ(t ^ (-(α + 2)))` (for `R ≠ 0`), and global optimality among all oblivious first-order methods. -/
theorem expected_laguerreIter_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ} (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {α : ℝ} (hα : -1 < α) (hESD : expectedSpectralDist hd H hH = gammaMeasure (α + 1) 1) :
    (let xLag : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      laguerreIter (H ω) (xStar ω) (α + 2) (x₀ ω) t
    (∀ t : ℕ, ∫ ω, (quadObj (H ω) (xStar ω) (xLag t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ =
      ((d : ℝ) * R ^ 2 / 2) * ((α + 1) / Ring.choose (α + 2 + (t : ℝ)) t)) ∧
    (R ≠ 0 → (fun t : ℕ ↦
      ∫ ω, (quadObj (H ω) (xStar ω) (xLag t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =Θ[atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(α + 2)))) ∧
    (∀ (m : ObliviousFOM) (t : ℕ),
      ∫ ω, (quadObj (H ω) (xStar ω) (xLag t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ ≤
        ∫ ω, (quadObj (H ω) (xStar ω) (obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) t) -
          quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)) := by
  intro xLag
  have hH_all := integrable_trace_pow_of_expectedSpectralDist_gamma hd hH hH_meas hα hESD
  have hexact : ∀ t : ℕ,
      ∫ ω, (quadObj (H ω) (xStar ω) (xLag t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ =
        ((d : ℝ) * R ^ 2 / 2) *
          ∫ lam, ((laguerreResidualPoly (α + 2) t).eval lam) ^ 2 * lam
            ∂(gammaMeasure (α + 1) 1) := fun t ↦ by
    simp only [quadObj_at_xStar, sub_zero]
    rw [expected_quadObj_eq hd hH hH_meas xLag t (laguerreResidualPoly (α + 2) t)
      (fun ω ↦ laguerreIter_eq_aeval_laguerreResidualPoly (H ω) (xStar ω) (by linarith) (x₀ ω) t)
      hv_meas hv_int hIndep hcov (fun k _ ↦ hH_all k), hESD]
  refine ⟨fun t ↦ by rw [hexact t, integral_laguerreResidualPoly_sq_mul_x_gammaMeasure hα t],
    fun hR ↦ ?_, fun m t ↦ ?_⟩
  · have hc_ne : ((d : ℝ) * R ^ 2 / 2) ≠ 0 := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR; positivity
    rw [funext hexact]
    exact (integral_laguerreResidualPoly_sq_mul_x_isTheta hα).const_mul_left hc_ne
  · simp only [quadObj_at_xStar, sub_zero]
    let xM : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
      obliviousFOMIter m (H ω) (xStar ω) (x₀ ω) s
    have hm_eq : ∫ ω, quadObj (H ω) (xStar ω) (xM t ω) ∂ℙ = ((d : ℝ) * R ^ 2 / 2) *
        ∫ lam, (obliviousFOMPoly m t).eval lam ^ 2 * lam ∂(gammaMeasure (α + 1) 1) := by
      rw [expected_quadObj_eq hd hH hH_meas xM t (obliviousFOMPoly m t)
        (fun ω ↦ obliviousFOMIter_sub_eq_aeval m (H ω) (xStar ω) (x₀ ω) t)
        hv_meas hv_int hIndep hcov (fun k _ ↦ hH_all k), hESD]
    have hlag_eq := hexact t; simp only [quadObj_at_xStar, sub_zero] at hlag_eq
    rw [hlag_eq, hm_eq]
    exact mul_le_mul_of_nonneg_left
      (integral_laguerreResidualPoly_sq_mul_x_le hα
        (natDegree_obliviousFOMPoly_le m t) (eval_zero_obliviousFOMPoly m t)) (by positivity)

/-- Non-vacuity witness for `expected_laguerreIter_rates`: for every `-1 < α`, there exists a
probability space carrying an independent random SPD matrix `H` on `EuclideanSpace ℝ (Fin 1)` with
expected spectral distribution `gammaMeasure (α + 1) 1` and Rademacher initial error (`R = 1`)
satisfying all hypotheses of `expected_laguerreIter_rates`. -/
theorem ex_gammaRandomQuad {α : ℝ} (hα : -1 < α) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (H : Ω → Matrix (Fin 1) (Fin 1) ℝ) (hH : ∀ ω, (H ω).PosDef)
      (xStar x₀ : Ω → EuclideanSpace ℝ (Fin 1)),
      Measurable H ∧ AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ ∧
      (∀ i j : Fin 1, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
      H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
      (∀ i j : Fin 1, ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
        (1 : ℝ) ^ 2 * (if i = j then 1 else 0)) ∧
      expectedSpectralDist Nat.one_pos H hH = gammaMeasure (α + 1) 1 := by
  let μ₁ : Measure ℝ := gammaMeasure (α + 1) 1
  let μ₂ : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • Measure.count
  have hprob₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure (by linarith)
    zero_lt_one
  have hprob₂ : IsProbabilityMeasure μ₂ := ⟨by simp [μ₂, ENNReal.inv_mul_cancel]⟩
  let μ : Measure (ℝ × Fin 2) := μ₁.prod μ₂
  let mΩ : MeasureSpace (ℝ × Fin 2) := ⟨μ⟩
  have hprob : IsProbabilityMeasure μ :=
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ μ₁ μ₂ hprob₁ hprob₂
  let posLam : ℝ → ℝ := fun x ↦ if 0 < x then x else 1
  have hposLam_pos : ∀ x, 0 < posLam x := fun x ↦ by dsimp [posLam]; split_ifs with hx <;> linarith
  have hposLam_meas : Measurable posLam :=
    Measurable.ite measurableSet_Ioi measurable_id measurable_const
  let H : ℝ × Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦ posLam ω.1 • 1
  have hH : ∀ ω, (H ω).PosDef := fun ω ↦ by
    rw [show H ω = Matrix.diagonal ![posLam ω.1] by ext i j; fin_cases i; fin_cases j; simp [H],
      Matrix.posDef_diagonal_iff]; intro i; fin_cases i; exact hposLam_pos ω.1
  let errVec : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun b ↦
    WithLp.toLp 2 ![if b = 0 then (1 : ℝ) else -1]
  let xStar : ℝ × Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₀ : ℝ × Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ errVec ω.2
  have hH_meas : Measurable H :=
    (show Continuous fun c : ℝ ↦ c • (1 : Matrix (Fin 1) (Fin 1) ℝ) by fun_prop).measurable.comp
      (hposLam_meas.comp measurable_fst)
  have hv_eq : (fun ω : ℝ × Fin 2 ↦ x₀ ω - xStar ω) = fun ω ↦ errVec ω.2 :=
    funext fun ω ↦ by simp [x₀, xStar]
  have herr_meas : Measurable errVec := measurable_of_countable errVec
  have hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) μ :=
    hv_eq ▸ (herr_meas.comp measurable_snd).aemeasurable
  have hIndep : H ⟂ᵢ[μ] (fun ω ↦ x₀ ω - xStar ω) := hv_eq ▸ _root_.ProbabilityTheory.indepFun_prod
    (by fun_prop : Measurable (fun x : ℝ ↦ posLam x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) herr_meas
  have hunit : ∀ (i j : Fin 1) (ω : ℝ × Fin 2), (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j = 1 := by
    rintro i j ⟨_, b⟩; fin_cases i; fin_cases j; fin_cases b <;> simp [x₀, xStar, errVec]
  have hv_int : ∀ i j : Fin 1,
      Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) μ := fun i j ↦ by
    simp_rw [hunit i j]; exact integrable_const 1
  have hcov : ∀ i j : Fin 1, ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂μ =
      (1 : ℝ) ^ 2 * (if i = j then 1 else 0) := fun i j ↦ by
    simp_rw [hunit i j]; rw [integral_const]; fin_cases i; fin_cases j; simp [μ]
  have hESD : @expectedSpectralDist (ℝ × Fin 2) 1 mΩ Nat.one_pos H hH = μ₁ := by
    have hemp : ∀ ω : ℝ × Fin 2,
        empiricalSpectralDist Nat.one_pos H hH ω = Measure.dirac (posLam ω.1) := fun ω ↦ by
      ext s hs; rw [empiricalSpectralDist_def, Matrix.spectralMeasure_apply _ _ hs]
      have heig : (hH ω).isHermitian.eigenvalues 0 = posLam ω.1 := by
        have hv0 := (hH ω).isHermitian.toEuclideanLin_eigenvectorBasis 0
        have hHlin : (H ω).toEuclideanLin ((hH ω).isHermitian.eigenvectorBasis 0) =
            posLam ω.1 • (hH ω).isHermitian.eigenvectorBasis 0 := by ext i; fin_cases i; simp [H]
        rw [hHlin] at hv0
        exact smul_left_injective ℝ ((hH ω).isHermitian.eigenvectorBasis.orthonormal.ne_zero 0)
          (by simpa using hv0.symm)
      simp [heig]
    ext s hs; change (μ.bind (empiricalSpectralDist Nat.one_pos H hH)) s = μ₁ s
    have hae_meas : AEMeasurable (empiricalSpectralDist Nat.one_pos H hH) μ := by
      rw [funext hemp]
      exact (Measure.measurable_dirac.comp (hposLam_meas.comp measurable_fst)).aemeasurable
    rw [Measure.bind_apply hs hae_meas]; simp_rw [hemp, Measure.dirac_apply' _ hs]
    have hprod_fst : μ.map Prod.fst = μ₁ := by have := hprob₂; simp [μ, Measure.map_fst_prod]
    have hdirac : ∫⁻ ω, s.indicator 1 (posLam ω.1) ∂μ = ∫⁻ x, s.indicator 1 (posLam x) ∂μ₁ := by
      rw [← hprod_fst]
      exact (lintegral_map (f := fun x ↦ s.indicator 1 (posLam x))
        ((measurable_one.indicator hs).comp hposLam_meas) measurable_fst).symm
    have hae_eq : (fun x : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (posLam x)) =ᵐ[μ₁]
        fun x : ℝ ↦ s.indicator 1 x := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (α + 1) 1] with x hx
      simp [posLam, hx]
    rw [hdirac, lintegral_congr_ae hae_eq, lintegral_indicator_one hs]
  exact ⟨ℝ × Fin 2, mΩ, hprob, H, hH, xStar, x₀, hH_meas, hv_meas, hv_int, hIndep, hcov, hESD⟩

end ProbabilityTheory

end Papers.arxiv_2206_09901

end
