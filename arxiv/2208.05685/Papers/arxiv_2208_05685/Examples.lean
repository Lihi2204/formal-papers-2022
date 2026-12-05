module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Nguyen Thanh Huong, Dang
   Quang Long, "Existence results and numerical solution of fully fourth order nonlinear
   functional differential equations", arXiv:2208.05685 (v1), https://arxiv.org/abs/2208.05685.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05685.Existence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Benchmark Examples and Source Discrepancies Verification (Section 4)

Formalization under standard Lean axioms of all six benchmark boundary value problems from
Section 4 of `Paper1_11-8_.tex`, including exact solutions, Hermite boundary polynomials and
sup-norms, verified Lipschitz and contraction bounds on $\mathcal{D}_M$, existence and uniqueness
via `BVPProblem.thm1`, unboundedness witnesses on $\mathcal{D}_M$, and formal counterexamples
for compiled-source discrepancies.

## Main declarations

* Example 1: `example1Prob`, `example1_exact_isSolution`, `example1_hermitePoly`,
  `example1_hermiteDerivNorm`, `example1_contractionConst`, `example1_thm1_hypotheses`,
  `example1_satisfiesAPrioriBound`, `example1_existsUnique`.
* Example 2: `example2Prob` (literal constant delay), `example2RepairedProb` (proportional delay
  $t/2$), `example2_not_exact_isSolution`, `example2Repaired_exact_isSolution`,
  `example2_hermitePoly`, `example2_hermiteDerivNorm`, `example2_contractionConst`,
  `example2_thm1_hypotheses`, `example2_existsUnique`, `example2Repaired_thm1_hypotheses`,
  `example2Repaired_existsUnique`.
* Example 3: `example3Prob`, `example3_exact_isSolution`, `example3_hermitePoly`,
  `example3_hermiteDerivNorm`, `example3_thm1_hypotheses`, `example3_existsUnique`,
  `example3_printed_L_counterexample`, `example3_printed_q_counterexample`.
* Example 4: `example4Phi`, `example4ProbEq45`, `example4ProbDisplay`, `example4_hermitePoly`,
  `example4_hermiteDerivNorm`, `example4Eq45_thm1_hypotheses`, `example4Eq45_existsUnique`,
  `example4Display_thm1_hypotheses`, `example4Display_existsUnique`.
* Examples 5 and 6: `example5Prob`, `example5_exact_isSolution`, `example5_no_aPriori_bound`,
  `example6Prob`, `example6_no_aPriori_bound`.

## Source correspondence

`Paper1_11-8_.tex` (`arXiv:2208.05685v1`), Section 4:
* Example 1: `example1Prob` through `example1_existsUnique`.
* Example 2: `example2Prob` through `example2Repaired_existsUnique`.
* Example 3: `example3Prob` through `example3_printed_q_counterexample`.
* Example 4: `example4ProbEq45` through `example4Display_existsUnique`.
* Examples 5–6: `example5Prob` through `example6_no_aPriori_bound`.

## Formalization Notes

1. Example 2: the compiled source prints constant delay $u(1/2)$ while claiming
   exact solution $u(t) = e^t$ (and Table 2 matches $u(t) = e^t$); `example2_not_exact_isSolution`
   proves $e^t$ is not a solution of `example2Prob`, whereas `example2Repaired_exact_isSolution`
   and `example2Repaired_existsUnique` hold under proportional delay $u(t/2)$.
2. Example 3: the printed Lipschitz constants $L_2 = 0.47$ and $L_4 = 0.94$
   underestimate the domain $\mathcal{D}_{20}$ bounds (`example3_printed_L_counterexample`),
   and the printed contraction factor $q = 0.6446$ is strictly below the actual value $> 0.71$
   (`example3_printed_q_counterexample`); replacing $L_2, L_4$ with $0.471, 0.941$ restores all
   hypotheses of `BVPProblem.thm1` with contraction factor $< 1$.
3. Example 4: `\label{eqExam4}` prints coefficient $1/2$ on
   $u'(t)u'(\varphi_1(t))$, whereas the displayed formula below it has coefficient $1$ (matching
   $M = 23$, $L_2 = L_3 = 3.7$); both variants satisfy `BVPProblem.thm1` with the stated bounds.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2208_05685

/-! ### 1. Shared Analytic, Domain, and Hermite-Norm Helpers -/

section SharedHelpers

private lemma sqrt_three_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma greenL1Bound_one_lt : greenL1Bound 1 < (125 : ℝ) / 15588 := by
  rw [greenL1Bound_one]
  have hmul : 72 * ((1732 : ℝ) / 1000) < 72 * Real.sqrt 3 := by linarith [sqrt_three_gt]
  calc (1 : ℝ) / (72 * Real.sqrt 3)
      < 1 / (72 * (1732 / 1000)) := one_div_lt_one_div_of_lt (by norm_num) hmul
    _ = 125 / 15588 := by norm_num

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_mul_le_of {c L : ℝ} (d : ℝ) (h : |c| ≤ L) : |c * d| ≤ L * |d| := by
  rw [abs_mul]; gcongr

private lemma abs_linear7_le {c₀ c₁ c₂ c₃ c₄ c₅ c₆ d₀ d₁ d₂ d₃ d₄ d₅ d₆ L₀ L₁ L₂ L₃ L₄ L₅ L₆ : ℝ}
    (h0 : |c₀| ≤ L₀) (h1 : |c₁| ≤ L₁) (h2 : |c₂| ≤ L₂) (h3 : |c₃| ≤ L₃)
    (h4 : |c₄| ≤ L₄) (h5 : |c₅| ≤ L₅) (h6 : |c₆| ≤ L₆) :
    |c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃ + c₄ * d₄ + c₅ * d₅ + c₆ * d₆| ≤
      L₀ * |d₀| + L₁ * |d₁| + L₂ * |d₂| + L₃ * |d₃| + L₄ * |d₄| + L₅ * |d₅| + L₆ * |d₆| := by
  linarith [abs_add_le (c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃ + c₄ * d₄ + c₅ * d₅) (c₆ * d₆),
    abs_add_le (c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃ + c₄ * d₄) (c₅ * d₅),
    abs_add_le (c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃) (c₄ * d₄),
    abs_add4_le (c₀ * d₀) (c₁ * d₁) (c₂ * d₂) (c₃ * d₃),
    abs_mul_le_of d₀ h0, abs_mul_le_of d₁ h1, abs_mul_le_of d₂ h2, abs_mul_le_of d₃ h3,
    abs_mul_le_of d₄ h4, abs_mul_le_of d₅ h5, abs_mul_le_of d₆ h6]

private lemma abs_linear8_le
    {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ L₀ L₁ L₂ L₃ L₄ L₅ L₆ L₇ : ℝ}
    (h0 : |c₀| ≤ L₀) (h1 : |c₁| ≤ L₁) (h2 : |c₂| ≤ L₂) (h3 : |c₃| ≤ L₃)
    (h4 : |c₄| ≤ L₄) (h5 : |c₅| ≤ L₅) (h6 : |c₆| ≤ L₆) (h7 : |c₇| ≤ L₇) :
    |c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃ + c₄ * d₄ + c₅ * d₅ + c₆ * d₆ + c₇ * d₇| ≤
      L₀ * |d₀| + L₁ * |d₁| + L₂ * |d₂| + L₃ * |d₃| +
        L₄ * |d₄| + L₅ * |d₅| + L₆ * |d₆| + L₇ * |d₇| := by
  linarith [abs_add_le (c₀ * d₀ + c₁ * d₁ + c₂ * d₂ + c₃ * d₃ + c₄ * d₄ + c₅ * d₅ + c₆ * d₆)
      (c₇ * d₇),
    abs_linear7_le (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄)
      (d₅ := d₅) (d₆ := d₆) h0 h1 h2 h3 h4 h5 h6, abs_mul_le_of d₇ h7]

private lemma mem_domainD_single {prob : BVPProblem} {M : ℝ} (hM : 0 ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {j : Fin 8} {v : ℝ} (hv : |v| ≤ prob.stateBound M j) :
    (t, Function.update (0 : Fin 8 → ℝ) j v) ∈ prob.domainD M := by
  rw [prob.mem_domainD_iff]; refine ⟨ht, fun i ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hij, Pi.zero_apply, abs_zero] using
      prob.stateBound_nonneg hM i

private lemma mem_domainD_update {prob : BVPProblem} {M : ℝ} {t : ℝ} {x : Fin 8 → ℝ}
    (hx : (t, x) ∈ prob.domainD M) {j : Fin 8} {v : ℝ} (hv : |v| ≤ prob.stateBound M j) :
    (t, Function.update x j v) ∈ prob.domainD M := by
  rw [prob.mem_domainD_iff] at hx ⊢; refine ⟨hx.1, fun i ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hij] using hx.2 i

private lemma hermiteDerivNorm_eq_of {prob : BVPProblem} {m : Fin 4} {B t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hB : |iteratedDeriv m.1 prob.hermitePoly t₀| = B)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv m.1 prob.hermitePoly t| ≤ B) :
    prob.hermiteDerivNorm m = B :=
  le_antisymm ((prob.hermiteDerivNorm_le_iff m B).mpr hle)
    (hB ▸ prob.abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm m ht₀)

private lemma exp_hermitePoly_eq {prob : BVPProblem} (ha : prob.a = 1)
    (hb : prob.b = Real.exp 1) (hc : prob.c = 1) (hd : prob.d = Real.exp 1) (t : ℝ) :
    prob.hermitePoly t =
      (3 - Real.exp 1) * t ^ 3 + (2 * Real.exp 1 - 5) * t ^ 2 + t + 1 := by
  rw [prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def, ha, hb, hc, hd]; ring

private lemma exp_hermiteDerivNorm_eq {prob : BVPProblem} (ha : prob.a = 1)
    (hb : prob.b = Real.exp 1) (hc : prob.c = 1) (hd : prob.d = Real.exp 1) :
    prob.hermiteDerivNorm 0 = Real.exp 1 ∧ prob.hermiteDerivNorm 1 = Real.exp 1 ∧
      prob.hermiteDerivNorm 2 = 8 - 2 * Real.exp 1 ∧
      prob.hermiteDerivNorm 3 = 18 - 6 * Real.exp 1 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hfn : prob.hermitePoly = ODE.clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d :=
    prob.hermitePoly_def
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hermiteDerivNorm_eq_of (t₀ := 1) (right_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · rw [Fin.val_zero, iteratedDeriv_zero, exp_hermitePoly_eq ha hb hc hd,
        show (3 - Real.exp 1) * 1 ^ 3 + (2 * Real.exp 1 - 5) * 1 ^ 2 + 1 + 1 = Real.exp 1
          by ring, abs_of_pos (Real.exp_pos 1)]
    · rw [Fin.val_zero, iteratedDeriv_zero, exp_hermitePoly_eq ha hb hc hd,
        abs_of_nonneg (by nlinarith [ht.1, pow_nonneg ht.1 2, pow_nonneg ht.1 3])]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have ht3 : t ^ 3 ≤ 1 := by nlinarith [ht.1, ht.2, ht2]
      nlinarith [ht.2, mul_le_mul_of_nonneg_left ht3 (by linarith : 0 ≤ 3 - Real.exp 1),
        mul_le_mul_of_nonneg_left ht2 (by linarith : 0 ≤ 2 * Real.exp 1 - 5)]
  · refine hermiteDerivNorm_eq_of (t₀ := 1) (right_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · rw [Fin.val_one, iteratedDeriv_one, hfn, ODE.deriv_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 1 + 2 * (3 * (Real.exp 1 - 1) - 2 * 1 - Real.exp 1) * 1 +
          3 * (2 * (1 - Real.exp 1) + 1 + Real.exp 1) * 1 ^ 2 = Real.exp 1 by ring,
        abs_of_pos (Real.exp_pos 1)]
    · rw [Fin.val_one, iteratedDeriv_one, hfn, ODE.deriv_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 1 + 2 * (3 * (Real.exp 1 - 1) - 2 * 1 - Real.exp 1) * t +
          3 * (2 * (1 - Real.exp 1) + 1 + Real.exp 1) * t ^ 2 =
          3 * (3 - Real.exp 1) * t ^ 2 + 2 * (2 * Real.exp 1 - 5) * t + 1 by ring,
        abs_of_nonneg (by nlinarith [ht.1, pow_nonneg ht.1 2])]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [mul_le_mul_of_nonneg_left ht2 (by linarith : 0 ≤ 3 * (3 - Real.exp 1)),
        mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ 2 * (2 * Real.exp 1 - 5))]
  · refine hermiteDerivNorm_eq_of (t₀ := 1) (right_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · change |iteratedDeriv 2 prob.hermitePoly 1| = 8 - 2 * Real.exp 1
      rw [hfn, ODE.iteratedDeriv_two_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 2 * (3 * (Real.exp 1 - 1) - 2 * 1 - Real.exp 1) +
          6 * (2 * (1 - Real.exp 1) + 1 + Real.exp 1) * 1 = 8 - 2 * Real.exp 1 by ring,
        abs_of_nonneg (by linarith)]
    · change |iteratedDeriv 2 prob.hermitePoly t| ≤ 8 - 2 * Real.exp 1
      rw [hfn, ODE.iteratedDeriv_two_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 2 * (3 * (Real.exp 1 - 1) - 2 * 1 - Real.exp 1) +
          6 * (2 * (1 - Real.exp 1) + 1 + Real.exp 1) * t =
          (18 - 6 * Real.exp 1) * t + (4 * Real.exp 1 - 10) by ring,
        abs_of_nonneg (by nlinarith [ht.1])]
      nlinarith [ht.2]
  · refine hermiteDerivNorm_eq_of (t₀ := 0) (left_mem_Icc.mpr zero_le_one) ?_ fun t _ ↦ ?_
    · change |iteratedDeriv 3 prob.hermitePoly 0| = 18 - 6 * Real.exp 1
      rw [hfn, ODE.iteratedDeriv_three_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 6 * (2 * (1 - Real.exp 1) + 1 + Real.exp 1) = 18 - 6 * Real.exp 1 by ring,
        abs_of_nonneg (by linarith)]
    · change |iteratedDeriv 3 prob.hermitePoly t| ≤ 18 - 6 * Real.exp 1
      rw [hfn, ODE.iteratedDeriv_three_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 6 * (2 * (1 - Real.exp 1) + 1 + Real.exp 1) = 18 - 6 * Real.exp 1 by ring,
        abs_of_nonneg (by linarith)]

private lemma iteratedDeriv_exp (n : ℕ) (t : ℝ) : iteratedDeriv n Real.exp t = Real.exp t := by
  simpa only [one_mul, one_pow] using congrFun (iteratedDeriv_exp_const_mul n 1) t

private lemma iteratedDerivWithin_exp (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n Real.exp (Icc 0 1) t = Real.exp t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (Real.contDiff_exp.contDiffAt) ht, iteratedDeriv_exp]

private lemma evalState_exp {prob : BVPProblem}
    (hφ_mem : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, prob.φ m t ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    prob.evalState Real.exp t 0 = Real.exp t ∧ prob.evalState Real.exp t 1 = Real.exp (prob.φ 0 t) ∧
      prob.evalState Real.exp t 2 = Real.exp t ∧
      prob.evalState Real.exp t 3 = Real.exp (prob.φ 1 t) ∧
      prob.evalState Real.exp t 4 = Real.exp t ∧
      prob.evalState Real.exp t 5 = Real.exp (prob.φ 2 t) ∧
      prob.evalState Real.exp t 6 = Real.exp t ∧
      prob.evalState Real.exp t 7 = Real.exp (prob.φ 3 t) :=
  ⟨rfl, rfl,
    by simpa only [BVPProblem.evalState_two, ← iteratedDerivWithin_one] using
      iteratedDerivWithin_exp 1 ht,
    by simpa only [BVPProblem.evalState_three, ← iteratedDerivWithin_one] using
      iteratedDerivWithin_exp 1 (hφ_mem 1 t ht),
    by simpa only [BVPProblem.evalState_four] using iteratedDerivWithin_exp 2 ht,
    by simpa only [BVPProblem.evalState_five] using iteratedDerivWithin_exp 2 (hφ_mem 2 t ht),
    by simpa only [BVPProblem.evalState_six] using iteratedDerivWithin_exp 3 ht,
    by simpa only [BVPProblem.evalState_seven] using iteratedDerivWithin_exp 3 (hφ_mem 3 t ht)⟩

private lemma isSolution_exp_of {prob : BVPProblem} (ha : prob.a = 1) (hb : prob.b = Real.exp 1)
    (hc : prob.c = 1) (hd : prob.d = Real.exp 1)
    (hf : EqOn (fun t ↦ Real.exp t) (fun t ↦ prob.f t (prob.evalState Real.exp t)) (Icc 0 1)) :
    prob.IsSolution Real.exp := by
  rw [prob.isSolution_iff]
  have hd0 : derivWithin Real.exp (Icc 0 1) 0 = 1 := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_exp 1 (left_mem_Icc.mpr zero_le_one),
      Real.exp_zero]
  have hd1 : derivWithin Real.exp (Icc 0 1) 1 = Real.exp 1 := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_exp 1 (right_mem_Icc.mpr zero_le_one)]
  refine ⟨Real.contDiff_exp.contDiffOn, by rw [ha, Real.exp_zero], by rw [hb],
    by rw [hc, hd0], by rw [hd, hd1], fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_exp 4 ht]; exact hf ht

private lemma satisfiesAPrioriBound_exp_of {prob : BVPProblem} {M : ℝ} (hM : 15 ≤ M)
    (ha : prob.a = 1) (hb : prob.b = Real.exp 1) (hc : prob.c = 1) (hd : prob.d = Real.exp 1) :
    prob.SatisfiesAPrioriBound M Real.exp := by
  obtain ⟨h0, h1, h2, h3⟩ := exp_hermiteDerivNorm_eq ha hb hc hd
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hM_nn : 0 ≤ M := by linarith
  intro m t ht
  rw [iteratedDerivWithin_exp m.1 ht, abs_of_pos (Real.exp_pos t)]
  have hexp_le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
  fin_cases m
  · change Real.exp t ≤ prob.hermiteDerivNorm 0 + greenL1Bound 0 * M
    rw [h0]; linarith [mul_nonneg (greenL1Bound_nonneg 0) hM_nn]
  · change Real.exp t ≤ prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    rw [h1]; linarith [mul_nonneg (greenL1Bound_nonneg 1) hM_nn]
  · change Real.exp t ≤ prob.hermiteDerivNorm 2 + greenL1Bound 2 * M
    rw [h2, greenL1Bound_two]; linarith
  · change Real.exp t ≤ prob.hermiteDerivNorm 3 + greenL1Bound 3 * M
    rw [h3, greenL1Bound_three]; linarith

end SharedHelpers

/-! ### 2. Example 1 (Exact Solution `1 / (t + 1)`) -/

section Example1

/-- Boundary value problem of Example 1:
`u⁽⁴⁾(t) = 22/(t+1)⁵ + (1/(t+1)²)(u(t)² + u(t)³)u(t/2)` on `[0, 1]` with boundary data
`(1, 1/2, -1, -1/4)`. -/
@[expose] noncomputable def example1Prob : BVPProblem where
  f := fun t x ↦ 22 / (t + 1) ^ 5 + (1 / (t + 1) ^ 2) * (x 0 ^ 2 + x 0 ^ 3) * x 1
  φ := fun _ t ↦ t / 2
  a := 1
  b := 1 / 2
  c := -1
  d := -1 / 4

/-- Definitional formula for `example1Prob.f`. -/
theorem example1Prob_f (t : ℝ) (x : Fin 8 → ℝ) :
    example1Prob.f t x =
      22 / (t + 1) ^ 5 + (1 / (t + 1) ^ 2) * (x 0 ^ 2 + x 0 ^ 3) * x 1 := rfl

private lemma hasDerivAt_inv_pow {c : ℝ} {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (s + 1) ^ k) (-(c * (k : ℝ)) / (t + 1) ^ (k + 1)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ k) ((k : ℝ) * (t + 1) ^ (k - 1)) t := by
    convert ((hasDerivAt_id' t).add_const 1).pow k using 1; ring
  have hdiv := (hasDerivAt_const t c).div hpow (pow_ne_zero k ht)
  convert hdiv using 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simp only [Nat.succ_sub_one, zero_mul, zero_sub, pow_succ]
  field_simp [ht]

private lemma example1_exact_derivs :
    let u : ℝ → ℝ := fun t ↦ 1 / (t + 1)
    EqOn (derivWithin u (Icc 0 1)) (fun t ↦ -1 / (t + 1) ^ 2) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 2 u (Icc 0 1)) (fun t ↦ 2 / (t + 1) ^ 3) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 3 u (Icc 0 1)) (fun t ↦ -6 / (t + 1) ^ 4) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 4 u (Icc 0 1)) (fun t ↦ 24 / (t + 1) ^ 5) (Icc 0 1) := by
  intro u
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hd1 : EqOn (derivWithin u (Icc 0 1)) (fun t ↦ -1 / (t + 1) ^ 2) (Icc 0 1) := fun t ht ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (s + 1) ^ 1) (-1 / (t + 1) ^ 2) t := by
      simpa only [one_mul, Nat.cast_one] using
        hasDerivAt_inv_pow (c := 1) (k := 1) le_rfl (hne t ht)
    exact ((show (fun s : ℝ ↦ (1 : ℝ) / (s + 1) ^ 1) = u from funext fun s ↦ by simp [u]) ▸
      h).hasDerivWithinAt.derivWithin (hud t ht)
  have hd2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) (fun t ↦ 2 / (t + 1) ^ 3) (Icc 0 1) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ht)]
      have h : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) / (s + 1) ^ 2) (2 / (t + 1) ^ 3) t := by
        simpa only [neg_mul, one_mul, neg_neg, Nat.cast_ofNat] using
          hasDerivAt_inv_pow (c := -1) (k := 2) (by norm_num) (hne t ht)
      exact h.hasDerivWithinAt.derivWithin (hud t ht)
  have hd3 : EqOn (iteratedDerivWithin 3 u (Icc 0 1)) (fun t ↦ -6 / (t + 1) ^ 4) (Icc 0 1) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 ht)]
      have h : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) / (s + 1) ^ 3) (-6 / (t + 1) ^ 4) t := by
        convert hasDerivAt_inv_pow (c := 2) (k := 3) (by norm_num) (hne t ht) using 2; norm_num
      exact h.hasDerivWithinAt.derivWithin (hud t ht)
  have hd4 : EqOn (iteratedDerivWithin 4 u (Icc 0 1)) (fun t ↦ 24 / (t + 1) ^ 5) (Icc 0 1) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hd3 (hd3 ht)]
      have h : HasDerivAt (fun s : ℝ ↦ (-6 : ℝ) / (s + 1) ^ 4) (24 / (t + 1) ^ 5) t := by
        convert hasDerivAt_inv_pow (c := -6) (k := 4) (by norm_num) (hne t ht) using 2; norm_num
      exact h.hasDerivWithinAt.derivWithin (hud t ht)
  exact ⟨hd1, hd2, hd3, hd4⟩

/-- The function `u(t) = 1 / (t + 1)` is a classical solution of `example1Prob`. -/
theorem example1_exact_isSolution : example1Prob.IsSolution (fun t ↦ 1 / (t + 1)) := by
  let u : ℝ → ℝ := fun t ↦ 1 / (t + 1)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hcd : ContDiffOn ℝ 4 u (Icc 0 1) :=
    contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) hne
  obtain ⟨hd1, _, _, hd4⟩ := example1_exact_derivs
  rw [example1Prob.isSolution_iff]
  refine ⟨hcd, by norm_num [u, example1Prob], by norm_num [u, example1Prob], ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hd1 (left_mem_Icc.mpr zero_le_one)]; norm_num [example1Prob]
  · rw [hd1 (right_mem_Icc.mpr zero_le_one)]; norm_num [example1Prob]
  · dsimp only
    rw [hd4 ht, example1Prob_f, BVPProblem.evalState_zero, BVPProblem.evalState_one]
    have hne1 : t + 1 ≠ 0 := hne t ht
    have hne2 : t / 2 + 1 ≠ 0 := by linarith [ht.1]
    have hne3 : t + 2 ≠ 0 := by linarith [ht.1]
    change 24 / (t + 1) ^ 5 = 22 / (t + 1) ^ 5 +
      (1 / (t + 1) ^ 2) * ((1 / (t + 1)) ^ 2 + (1 / (t + 1)) ^ 3) * (1 / (t / 2 + 1))
    field_simp [hne1, hne2, hne3]; ring

/-- Closed-form cubic Hermite boundary polynomial of `example1Prob`. -/
theorem example1_hermitePoly (t : ℝ) :
    example1Prob.hermitePoly t = -t ^ 3 / 4 + 3 * t ^ 2 / 4 - t + 1 := by
  rw [example1Prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def]
  dsimp only [example1Prob]; ring

/-- Exact supremum norms of the derivatives of the Hermite polynomial for `example1Prob`. -/
theorem example1_hermiteDerivNorm :
    example1Prob.hermiteDerivNorm 0 = 1 ∧ example1Prob.hermiteDerivNorm 1 = 1 ∧
      example1Prob.hermiteDerivNorm 2 = 3 / 2 ∧ example1Prob.hermiteDerivNorm 3 = 3 / 2 := by
  have hfn : example1Prob.hermitePoly =
      ODE.clampedBeamBoundaryPoly example1Prob.a example1Prob.b example1Prob.c example1Prob.d :=
    example1Prob.hermitePoly_def
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hermiteDerivNorm_eq_of (t₀ := 0) (left_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · rw [Fin.val_zero, iteratedDeriv_zero, example1_hermitePoly]; norm_num
    · rw [Fin.val_zero, iteratedDeriv_zero, example1_hermitePoly]
      have hlo : 0 ≤ -t ^ 3 / 4 + 3 * t ^ 2 / 4 - t + 1 := by
        have hm := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
        nlinarith [ht.1, ht.2, sq_nonneg (t - 1), hm]
      have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      rw [abs_of_nonneg hlo]; nlinarith [ht.1, ht.2]
  · refine hermiteDerivNorm_eq_of (t₀ := 0) (left_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · rw [Fin.val_one, iteratedDeriv_one, hfn, ODE.deriv_clampedBeamBoundaryPoly]
      dsimp only [example1Prob]; norm_num
    · rw [Fin.val_one, iteratedDeriv_one, hfn, ODE.deriv_clampedBeamBoundaryPoly]
      have hid : example1Prob.c + 2 * (3 * (example1Prob.b - example1Prob.a) -
            2 * example1Prob.c - example1Prob.d) * t +
            3 * (2 * (example1Prob.a - example1Prob.b) + example1Prob.c +
              example1Prob.d) * t ^ 2 = -(3 / 4 * (1 - t) ^ 2 + 1 / 4) := by
        dsimp only [example1Prob]; ring
      rw [hid, abs_neg, abs_of_nonneg (by nlinarith [sq_nonneg (1 - t)])]; nlinarith [ht.1, ht.2]
  · refine hermiteDerivNorm_eq_of (t₀ := 0) (left_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · change |iteratedDeriv 2 example1Prob.hermitePoly 0| = 3 / 2
      rw [hfn, ODE.iteratedDeriv_two_clampedBeamBoundaryPoly]; dsimp only [example1Prob]; norm_num
    · change |iteratedDeriv 2 example1Prob.hermitePoly t| ≤ 3 / 2
      rw [hfn, ODE.iteratedDeriv_two_clampedBeamBoundaryPoly,
        show 2 * (3 * (example1Prob.b - example1Prob.a) - 2 * example1Prob.c - example1Prob.d) +
          6 * (2 * (example1Prob.a - example1Prob.b) + example1Prob.c + example1Prob.d) * t =
          3 / 2 * (1 - t) by dsimp only [example1Prob]; ring,
        abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
  · refine hermiteDerivNorm_eq_of (t₀ := 0) (left_mem_Icc.mpr zero_le_one) ?_ fun t _ ↦ ?_
    · change |iteratedDeriv 3 example1Prob.hermitePoly 0| = 3 / 2
      rw [hfn, ODE.iteratedDeriv_three_clampedBeamBoundaryPoly]; dsimp only [example1Prob]; norm_num
    · change |iteratedDeriv 3 example1Prob.hermitePoly t| ≤ 3 / 2
      rw [hfn, ODE.iteratedDeriv_three_clampedBeamBoundaryPoly]; dsimp only [example1Prob]; norm_num

/-- Exact contraction constant for `example1Prob` with Lipschitz vector `(6, 12/5, 0, ..., 0)`. -/
theorem example1_contractionConst :
    contractionConst ![6, 12 / 5, 0, 0, 0, 0, 0, 0] = 7 / 320 := by
  rw [contractionConst_def, greenL1Bound_zero, greenL1Bound_one, greenL1Bound_two,
    greenL1Bound_three]; norm_num

/-- Verification of all hypotheses of `BVPProblem.thm1` for `example1Prob` with `M = 25` and
`L = ![6, 12 / 5, 0, 0, 0, 0, 0, 0]`. -/
theorem example1_thm1_hypotheses :
    let L : Fin 8 → ℝ := ![6, 12 / 5, 0, 0, 0, 0, 0, 0]
    (0 : ℝ) < 25 ∧
      (∀ m, ContinuousOn (example1Prob.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example1Prob.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry example1Prob.f) (example1Prob.domainD 25) ∧
      (∀ p ∈ example1Prob.domainD 25, |example1Prob.f p.1 p.2| ≤ 25) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example1Prob.domainD 25 → (t, x₂) ∈ example1Prob.domainD 25 →
        |example1Prob.f t x₁ - example1Prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 := by
  intro L
  have hnorm0 := example1_hermiteDerivNorm.1
  have hB0 : example1Prob.stateBound 25 0 = 409 / 384 := by
    rw [BVPProblem.stateBound_zero, hnorm0, greenL1Bound_zero]; norm_num
  have hB1 : example1Prob.stateBound 25 1 = 409 / 384 := by
    rw [BVPProblem.stateBound_one, hnorm0, greenL1Bound_zero]; norm_num
  refine ⟨by norm_num, fun _ ↦ (continuous_id.div_const 2).continuousOn,
    fun _ t ht ↦ by change t / 2 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ?_, ?_, fun i ↦ by fin_cases i <;> norm_num [L], ?_, ?_⟩
  · have hne_dom : ∀ k : ℕ, ∀ p ∈ example1Prob.domainD 25, (p.1 + 1) ^ k ≠ 0 := fun k p hp ↦
      pow_ne_zero k (by linarith [(example1Prob.mem_domainD_iff 25 p).mp hp |>.1.1])
    exact (continuousOn_const.div ((continuous_fst.add continuous_const).pow 5).continuousOn
      (fun p hp ↦ hne_dom 5 p hp)).add (((continuousOn_const.div ((continuous_fst.add
        continuous_const).pow 2).continuousOn (fun p hp ↦ hne_dom 2 p hp)).mul
        ((((continuous_apply 0).comp continuous_snd).pow 2).add
          (((continuous_apply 0).comp continuous_snd).pow 3)).continuousOn).mul
        ((continuous_apply 1).comp continuous_snd).continuousOn)
  · intro p hp
    rw [example1Prob.mem_domainD_iff] at hp
    have hx0 : |p.2 0| ≤ 409 / 384 := hB0 ▸ hp.2 0
    have hx1 : |p.2 1| ≤ 409 / 384 := hB1 ▸ hp.2 1
    have ht1 : 1 ≤ p.1 + 1 := by linarith [hp.1.1]
    have hinv2 : 1 / (p.1 + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ ht1) (by positivity)
    have h1 : |22 / (p.1 + 1) ^ 5| ≤ 22 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have hp5 : (1 : ℝ) ≤ (p.1 + 1) ^ 5 := one_le_pow₀ ht1; linarith
    have h2 : |(1 / (p.1 + 1) ^ 2) * (p.2 0 ^ 2 + p.2 0 ^ 3) * p.2 1| ≤
        ((409 / 384) ^ 2 + (409 / 384) ^ 3) * (409 / 384) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (p.1 + 1) ^ 2)]
      have hp2 : |p.2 0 ^ 2| ≤ (409 / 384) ^ 2 := by rw [abs_pow]; gcongr
      have hp3 : |p.2 0 ^ 3| ≤ (409 / 384) ^ 3 := by rw [abs_pow]; gcongr
      have hsq : |p.2 0 ^ 2 + p.2 0 ^ 3| ≤ (409 / 384) ^ 2 + (409 / 384) ^ 3 :=
        (abs_add_le _ _).trans (add_le_add hp2 hp3)
      simpa only [one_mul] using mul_le_mul (mul_le_mul hinv2 hsq (abs_nonneg _) zero_le_one)
        hx1 (abs_nonneg _) (by positivity)
    rw [example1Prob_f]
    have htr := abs_add_le (22 / (p.1 + 1) ^ 5)
      ((1 / (p.1 + 1) ^ 2) * (p.2 0 ^ 2 + p.2 0 ^ 3) * p.2 1)
    linarith
  · intro t x₁ x₂ h1 h2
    rw [example1Prob.mem_domainD_iff] at h1 h2
    have hx10 : |x₁ 0| ≤ 409 / 384 := hB0 ▸ h1.2 0
    have hx20 : |x₂ 0| ≤ 409 / 384 := hB0 ▸ h2.2 0
    have hx11 : |x₁ 1| ≤ 409 / 384 := hB1 ▸ h1.2 1
    have hinv2 : |1 / (t + 1) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (one_le_pow₀ (by linarith [h1.1.1])) (by positivity)
    have hdiff : example1Prob.f t x₁ - example1Prob.f t x₂ = (1 / (t + 1) ^ 2) *
        ((x₁ 0 - x₂ 0) * (x₁ 0 + x₂ 0 + x₁ 0 ^ 2 + x₁ 0 * x₂ 0 + x₂ 0 ^ 2) * x₁ 1 +
          (x₂ 0 ^ 2 + x₂ 0 ^ 3) * (x₁ 1 - x₂ 1)) := by simp only [example1Prob_f]; ring
    have hc0 : |(x₁ 0 + x₂ 0 + x₁ 0 ^ 2 + x₁ 0 * x₂ 0 + x₂ 0 ^ 2) * x₁ 1| ≤ 6 := by
      have hb : |x₁ 0 * x₂ 0| ≤ (409 / 384) ^ 2 := by rw [abs_mul, sq]; gcongr
      have hc : |x₁ 0 ^ 2| ≤ (409 / 384) ^ 2 := by rw [abs_pow]; gcongr
      have hd : |x₂ 0 ^ 2| ≤ (409 / 384) ^ 2 := by rw [abs_pow]; gcongr
      have hp1 : |x₁ 0 + x₂ 0 + x₁ 0 ^ 2 + x₁ 0 * x₂ 0 + x₂ 0 ^ 2| ≤
          2 * (409 / 384) + 3 * (409 / 384) ^ 2 := by
        linarith [abs_add4_le (x₁ 0 + x₂ 0) (x₁ 0 ^ 2) (x₁ 0 * x₂ 0) (x₂ 0 ^ 2),
          abs_add_le (x₁ 0) (x₂ 0)]
      rw [abs_mul]; exact (mul_le_mul hp1 hx11 (abs_nonneg _) (by positivity)).trans (by norm_num)
    have hc1 : |x₂ 0 ^ 2 + x₂ 0 ^ 3| ≤ 12 / 5 := by
      have ha : |x₂ 0 ^ 2| ≤ (409 / 384) ^ 2 := by rw [abs_pow]; gcongr
      have hb : |x₂ 0 ^ 3| ≤ (409 / 384) ^ 3 := by rw [abs_pow]; gcongr
      linarith [abs_add_le (x₂ 0 ^ 2) (x₂ 0 ^ 3)]
    have hmain : |example1Prob.f t x₁ - example1Prob.f t x₂| ≤
        6 * |x₁ 0 - x₂ 0| + (12 / 5) * |x₁ 1 - x₂ 1| := by
      rw [hdiff, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hinv2).trans ((abs_add_le _ _).trans ?_)
      refine add_le_add ?_ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
      rw [mul_assoc, abs_mul]
      exact (mul_le_mul_of_nonneg_left hc0 (abs_nonneg _)).trans_eq (mul_comm _ _)
    rw [Fin.sum_univ_eight]
    simpa only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] using hmain
  · rw [example1_contractionConst]; norm_num

/-- Verification that the exact solution `u(t) = 1 / (t + 1)` satisfies the `M = 25` a priori
derivative bounds for `example1Prob`. -/
theorem example1_satisfiesAPrioriBound :
    example1Prob.SatisfiesAPrioriBound 25 (fun t ↦ 1 / (t + 1)) := by
  obtain ⟨hd1, hd2, hd3, _⟩ := example1_exact_derivs
  obtain ⟨hn0, hn1, hn2, hn3⟩ := example1_hermiteDerivNorm
  intro m t ht
  have ht1 : 1 ≤ t + 1 := by linarith [ht.1]
  have hinv2 : 1 / (t + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ ht1) (by positivity)
  fin_cases m
  · change |iteratedDerivWithin 0 (fun t ↦ 1 / (t + 1)) (Icc 0 1) t| ≤
      example1Prob.hermiteDerivNorm 0 + greenL1Bound 0 * 25
    rw [iteratedDerivWithin_zero, hn0, greenL1Bound_zero, abs_of_nonneg (by positivity)]
    exact (div_le_one_of_le₀ ht1 (by positivity)).trans (by norm_num)
  · change |iteratedDerivWithin 1 (fun t ↦ 1 / (t + 1)) (Icc 0 1) t| ≤
      example1Prob.hermiteDerivNorm 1 + greenL1Bound 1 * 25
    rw [iteratedDerivWithin_one, hd1 ht, hn1]; dsimp only
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have hg1 : 0 ≤ greenL1Bound 1 * 25 := mul_nonneg (greenL1Bound_nonneg 1) (by norm_num)
    linarith
  · change |iteratedDerivWithin 2 (fun t ↦ 1 / (t + 1)) (Icc 0 1) t| ≤
      example1Prob.hermiteDerivNorm 2 + greenL1Bound 2 * 25
    rw [hd2 ht, hn2, greenL1Bound_two]; dsimp only
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hp3 : (1 : ℝ) ≤ (t + 1) ^ 3 := one_le_pow₀ ht1; linarith
  · change |iteratedDerivWithin 3 (fun t ↦ 1 / (t + 1)) (Icc 0 1) t| ≤
      example1Prob.hermiteDerivNorm 3 + greenL1Bound 3 * 25
    rw [hd3 ht, hn3, greenL1Bound_three]; dsimp only
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hp4 : (1 : ℝ) ≤ (t + 1) ^ 4 := one_le_pow₀ ht1; linarith

/-- Existence and uniqueness for `example1Prob`, identifying the unique solution in the `M = 25`
ball with `u(t) = 1 / (t + 1)` on `[0, 1]`. -/
theorem example1_existsUnique :
    ∃ u : ℝ → ℝ, example1Prob.IsSolution u ∧ example1Prob.SatisfiesAPrioriBound 25 u ∧
      EqOn u (fun t ↦ 1 / (t + 1)) (Icc 0 1) ∧
      (∀ v, example1Prob.IsSolution v → example1Prob.SatisfiesAPrioriBound 25 v →
        EqOn v (fun t ↦ 1 / (t + 1)) (Icc 0 1)) := by
  obtain ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example1_thm1_hypotheses
  obtain ⟨u, hu_sol, hu_ap, huniq⟩ :=
    example1Prob.thm1 hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have hex_eq : EqOn (fun t ↦ 1 / (t + 1)) u (Icc 0 1) :=
    huniq _ example1_exact_isSolution example1_satisfiesAPrioriBound
  refine ⟨u, hu_sol, hu_ap, hex_eq.symm, fun v hv_sol hv_ap ↦ ?_⟩
  exact (huniq v hv_sol hv_ap).trans hex_eq.symm

end Example1

/-! ### 3. Example 2 (Power `u^{3/2}`, Constant vs. Proportional Delay) -/

section Example2

private lemma rpow_three_halves_eq_mul_sqrt (u : ℝ) : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.rpow_def_of_neg hu, Real.sqrt_eq_zero_of_nonpos hu.le, mul_zero]
    have hcos : Real.cos (3 / 2 * Real.pi) = 0 := by
      rw [show (3 / 2 : ℝ) * Real.pi = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [hcos, mul_zero]
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hu.ne',
      ← Real.sqrt_eq_rpow, mul_comm]

private lemma continuous_rpow_three_halves : Continuous (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) :=
  (continuous_id.mul Real.continuous_sqrt).congr fun u ↦ (rpow_three_halves_eq_mul_sqrt u).symm

private lemma rpow_three_halves_lip_ordered {R a b : ℝ} (hab : a ≤ b) (hb : b ≤ R) :
    |b ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ)| ≤ (3 / 2) * Real.sqrt R * |b - a| := by
  rw [rpow_three_halves_eq_mul_sqrt b, rpow_three_halves_eq_mul_sqrt a,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases le_or_gt b 0 with hb0 | hb0
  · have ha0 : a ≤ 0 := hab.trans hb0
    rw [Real.sqrt_eq_zero_of_nonpos hb0, Real.sqrt_eq_zero_of_nonpos ha0,
      mul_zero, mul_zero, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg R)) (sub_nonneg.mpr hab)
  · rcases le_or_gt a 0 with ha0 | ha0
    · rw [Real.sqrt_eq_zero_of_nonpos ha0, mul_zero, sub_zero,
        abs_of_nonneg (mul_nonneg hb0.le (Real.sqrt_nonneg b))]
      have hsq : Real.sqrt b ≤ Real.sqrt R := Real.sqrt_le_sqrt hb
      have hbm : b ≤ b - a := by linarith
      nlinarith [Real.sqrt_nonneg b, Real.sqrt_nonneg R]
    · have hsqrt_le : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
      have hsqrt_R : Real.sqrt b ≤ Real.sqrt R := Real.sqrt_le_sqrt hb
      have hdiff_nn : 0 ≤ b * Real.sqrt b - a * Real.sqrt a :=
        sub_nonneg.mpr (mul_le_mul hab hsqrt_le (Real.sqrt_nonneg a) hb0.le)
      rw [abs_of_nonneg hdiff_nn]
      let x := Real.sqrt b; let y := Real.sqrt a
      have hx : x ^ 2 = b := Real.sq_sqrt hb0.le
      have hy : y ^ 2 = a := Real.sq_sqrt ha0.le
      have hid : (3 / 2 : ℝ) * x * (x ^ 2 - y ^ 2) - (x ^ 2 * x - y ^ 2 * y) =
          (1 / 2 : ℝ) * (x - y) ^ 2 * (x + 2 * y) := by ring
      rw [hx, hy] at hid
      have hpos : 0 ≤ (1 / 2 : ℝ) * (x - y) ^ 2 * (x + 2 * y) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (by linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
      have hcore : b * x - a * y ≤ (3 / 2 : ℝ) * x * (b - a) := by linarith
      exact hcore.trans (by gcongr)

private lemma rpow_three_halves_lip {R u₁ u₂ : ℝ} (h1 : |u₁| ≤ R) (h2 : |u₂| ≤ R) :
    |u₂ ^ (3 / 2 : ℝ) - u₁ ^ (3 / 2 : ℝ)| ≤ (3 / 2) * Real.sqrt R * |u₂ - u₁| := by
  rcases le_total u₁ u₂ with h | h
  · exact rpow_three_halves_lip_ordered h (le_trans (le_abs_self u₂) h2)
  · rw [abs_sub_comm (u₂ ^ (3 / 2 : ℝ)), abs_sub_comm u₂ u₁]
    exact rpow_three_halves_lip_ordered h (le_trans (le_abs_self u₁) h1)

/-- Boundary value problem of Example 2 literally as printed in the source (constant delay
`φ _ _ = 1 / 2`): `u⁽⁴⁾(t) = e⁻ᵗ [u(t)]^(3/2) u(1/2)` with `(1, e, 1, e)`. -/
@[expose] noncomputable def example2Prob : BVPProblem where
  f := fun t x ↦ Real.exp (-t) * ((x 0) ^ (3 / 2 : ℝ)) * x 1
  φ := fun _ _ ↦ 1 / 2
  a := 1
  b := Real.exp 1
  c := 1
  d := Real.exp 1

/-- Repaired proportional-delay variant of Example 2 (`φ _ t = t / 2`):
`u⁽⁴⁾(t) = e⁻ᵗ [u(t)]^(3/2) u(t/2)` with `(1, e, 1, e)`. -/
@[expose] noncomputable def example2RepairedProb : BVPProblem where
  f := fun t x ↦ Real.exp (-t) * ((x 0) ^ (3 / 2 : ℝ)) * x 1
  φ := fun _ t ↦ t / 2
  a := 1
  b := Real.exp 1
  c := 1
  d := Real.exp 1

/-- Definitional formula for `example2Prob.f`. -/
theorem example2Prob_f (t : ℝ) (x : Fin 8 → ℝ) :
    example2Prob.f t x = Real.exp (-t) * ((x 0) ^ (3 / 2 : ℝ)) * x 1 := rfl

/-- Definitional formula for `example2RepairedProb.f`. -/
theorem example2RepairedProb_f (t : ℝ) (x : Fin 8 → ℝ) :
    example2RepairedProb.f t x = Real.exp (-t) * ((x 0) ^ (3 / 2 : ℝ)) * x 1 := rfl

/-- Erratum counterexample for Example 2 as printed with constant delay `u(1/2)`: `Real.exp` does
not satisfy the differential equation at `t = 0` (`1 ≠ √e`). -/
theorem example2_not_exact_isSolution : ¬ example2Prob.IsSolution Real.exp := by
  intro hsol
  rw [example2Prob.isSolution_iff] at hsol
  have heq := hsol.2.2.2.2.2 (left_mem_Icc.mpr zero_le_one)
  dsimp only at heq
  rw [iteratedDerivWithin_exp 4 (left_mem_Icc.mpr zero_le_one), example2Prob_f,
    BVPProblem.evalState_zero, BVPProblem.evalState_one] at heq
  change Real.exp 0 = Real.exp (-0) * ((Real.exp 0) ^ (3 / 2 : ℝ)) * Real.exp (1 / 2) at heq
  simp only [neg_zero, Real.exp_zero, Real.one_rpow, one_mul] at heq
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)]

/-- For the proportional delay `φ₀(t) = t / 2`, `Real.exp` is an exact classical solution of
`example2RepairedProb`. -/
theorem example2Repaired_exact_isSolution : example2RepairedProb.IsSolution Real.exp := by
  refine isSolution_exp_of rfl rfl rfl rfl fun t _ ↦ ?_
  dsimp only
  rw [example2RepairedProb_f, BVPProblem.evalState_zero, BVPProblem.evalState_one]
  change Real.exp t = Real.exp (-t) * ((Real.exp t) ^ (3 / 2 : ℝ)) * Real.exp (t / 2)
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Closed-form cubic Hermite boundary polynomial of `example2Prob` (and `example2RepairedProb`).
-/
theorem example2_hermitePoly (t : ℝ) :
    example2Prob.hermitePoly t =
      (3 - Real.exp 1) * t ^ 3 + (2 * Real.exp 1 - 5) * t ^ 2 + t + 1 :=
  exp_hermitePoly_eq rfl rfl rfl rfl t

/-- Exact supremum norms of the derivatives of the Hermite polynomial for `example2Prob`. -/
theorem example2_hermiteDerivNorm :
    example2Prob.hermiteDerivNorm 0 = Real.exp 1 ∧
      example2Prob.hermiteDerivNorm 1 = Real.exp 1 ∧
      example2Prob.hermiteDerivNorm 2 = 8 - 2 * Real.exp 1 ∧
      example2Prob.hermiteDerivNorm 3 = 18 - 6 * Real.exp 1 :=
  exp_hermiteDerivNorm_eq rfl rfl rfl rfl

/-- Exact contraction constant for Example 2 with `L = ![7, 5, 0, ..., 0]`. -/
theorem example2_contractionConst :
    contractionConst ![7, 5, 0, 0, 0, 0, 0, 0] = 1 / 32 := by
  rw [contractionConst_def, greenL1Bound_zero, greenL1Bound_one, greenL1Bound_two,
    greenL1Bound_three]; norm_num

private lemma example2_f_hypotheses {prob : BVPProblem}
    (hf : prob.f = fun t x ↦ Real.exp (-t) * ((x 0) ^ (3 / 2 : ℝ)) * x 1)
    (hB0_eq : prob.stateBound 15 0 = Real.exp 1 + 5 / 128)
    (hB1_eq : prob.stateBound 15 1 = Real.exp 1 + 5 / 128) :
    let L : Fin 8 → ℝ := ![7, 5, 0, 0, 0, 0, 0, 0]
    ContinuousOn (Function.uncurry prob.f) (prob.domainD 15) ∧
      (∀ p ∈ prob.domainD 15, |prob.f p.1 p.2| ≤ 15) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ prob.domainD 15 → (t, x₂) ∈ prob.domainD 15 →
        |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 := by
  intro L
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hB_le : Real.exp 1 + 5 / 128 ≤ 69 / 25 := by linarith
  have hsqrtB_le : Real.sqrt (69 / 25) ≤ 167 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num [L], ?_, ?_⟩
  · rw [hf]
    change ContinuousOn (fun p : ℝ × (Fin 8 → ℝ) ↦
        Real.exp (-p.1) * ((p.2 0) ^ (3 / 2 : ℝ)) * p.2 1) (prob.domainD 15)
    refine (((Real.continuous_exp.comp continuous_neg).comp continuous_fst).continuousOn.mul
      (continuous_rpow_three_halves.comp ((continuous_apply 0).comp
        continuous_snd)).continuousOn).mul ((continuous_apply 1).comp continuous_snd).continuousOn
  · intro p hp
    rw [prob.mem_domainD_iff] at hp
    have hx0 : |p.2 0| ≤ 69 / 25 := (hB0_eq ▸ hp.2 0).trans hB_le
    have hx1 : |p.2 1| ≤ 69 / 25 := (hB1_eq ▸ hp.2 1).trans hB_le
    have hexp_le : |Real.exp (-p.1)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hp.1.1]
    have hsqrt_x0 := (Real.sqrt_le_sqrt ((le_abs_self (p.2 0)).trans hx0)).trans hsqrtB_le
    have hrpow : |(p.2 0) ^ (3 / 2 : ℝ)| ≤ (69 / 25) * (167 / 100) := by
      rw [rpow_three_halves_eq_mul_sqrt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
    rw [hf]; dsimp only; rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hexp_le hrpow (abs_nonneg _) zero_le_one) hx1 (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  · intro t x₁ x₂ h1 h2
    rw [prob.mem_domainD_iff] at h1 h2
    have hx10 : |x₁ 0| ≤ 69 / 25 := (hB0_eq ▸ h1.2 0).trans hB_le
    have hx20 : |x₂ 0| ≤ 69 / 25 := (hB0_eq ▸ h2.2 0).trans hB_le
    have hx11 : |x₁ 1| ≤ 69 / 25 := (hB1_eq ▸ h1.2 1).trans hB_le
    have hexp_le : |Real.exp (-t)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [h1.1.1]
    have hsqrt_x20 := (Real.sqrt_le_sqrt ((le_abs_self (x₂ 0)).trans hx20)).trans hsqrtB_le
    have hrpow_lip : |x₁ 0 ^ (3 / 2 : ℝ) - x₂ 0 ^ (3 / 2 : ℝ)| ≤
        (3 / 2 : ℝ) * (167 / 100) * |x₁ 0 - x₂ 0| := by
      have hbase := rpow_three_halves_lip hx20 hx10
      nlinarith [abs_nonneg (x₁ 0 - x₂ 0)]
    have hrpow_bd : |x₂ 0 ^ (3 / 2 : ℝ)| ≤ (69 / 25) * (167 / 100) := by
      rw [rpow_three_halves_eq_mul_sqrt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
    have hdiff : prob.f t x₁ - prob.f t x₂ = Real.exp (-t) *
        ((x₁ 0 ^ (3 / 2 : ℝ) - x₂ 0 ^ (3 / 2 : ℝ)) * x₁ 1 +
          x₂ 0 ^ (3 / 2 : ℝ) * (x₁ 1 - x₂ 1)) := by rw [hf]; dsimp only; ring
    have hmain : |prob.f t x₁ - prob.f t x₂| ≤ 7 * |x₁ 0 - x₂ 0| + 5 * |x₁ 1 - x₂ 1| := by
      rw [hdiff, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hexp_le).trans ((abs_add_le _ _).trans ?_)
      refine add_le_add ?_ ?_
      · rw [abs_mul]; exact (mul_le_mul hrpow_lip hx11 (abs_nonneg _) (by positivity)).trans
          (by nlinarith [abs_nonneg (x₁ 0 - x₂ 0)])
      · rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hrpow_bd (abs_nonneg _)).trans
          (by nlinarith [abs_nonneg (x₁ 1 - x₂ 1)])
    rw [Fin.sum_univ_eight]
    simpa only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] using hmain
  · rw [example2_contractionConst]; norm_num

/-- Verification of all hypotheses of `BVPProblem.thm1` for `example2Prob` (literal constant
delay `1/2`) with `M = 15` and `L = ![7, 5, 0, 0, 0, 0, 0, 0]`. -/
theorem example2_thm1_hypotheses :
    let L : Fin 8 → ℝ := ![7, 5, 0, 0, 0, 0, 0, 0]
    (0 : ℝ) < 15 ∧
      (∀ m, ContinuousOn (example2Prob.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example2Prob.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry example2Prob.f) (example2Prob.domainD 15) ∧
      (∀ p ∈ example2Prob.domainD 15, |example2Prob.f p.1 p.2| ≤ 15) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example2Prob.domainD 15 → (t, x₂) ∈ example2Prob.domainD 15 →
        |example2Prob.f t x₁ - example2Prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 := by
  have hnorm0 := example2_hermiteDerivNorm.1
  have hB0 : example2Prob.stateBound 15 0 = Real.exp 1 + 5 / 128 := by
    rw [BVPProblem.stateBound_zero, hnorm0, greenL1Bound_zero]; ring
  have hB1 : example2Prob.stateBound 15 1 = Real.exp 1 + 5 / 128 := by
    rw [BVPProblem.stateBound_one, hnorm0, greenL1Bound_zero]; ring
  refine ⟨by norm_num, fun _ ↦ continuousOn_const, fun _ _ _ ↦ ?_,
    example2_f_hypotheses rfl hB0 hB1⟩
  change (1 / 2 : ℝ) ∈ Icc 0 1; exact ⟨by norm_num, by norm_num⟩

/-- Existence and uniqueness of a `C⁴([0, 1])` solution satisfying the `M = 15` a priori bounds
for `example2Prob` (literal constant delay `1/2`). -/
theorem example2_existsUnique :
    ∃ u : ℝ → ℝ, example2Prob.IsSolution u ∧ example2Prob.SatisfiesAPrioriBound 15 u ∧
      (∀ v, example2Prob.IsSolution v → example2Prob.SatisfiesAPrioriBound 15 v →
        EqOn v u (Icc 0 1)) := by
  obtain ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example2_thm1_hypotheses
  exact example2Prob.thm1 hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq

/-- Verification of all hypotheses of `BVPProblem.thm1` for `example2RepairedProb`
(proportional delay `t / 2`) with `M = 15` and `L = ![7, 5, 0, 0, 0, 0, 0, 0]`. -/
theorem example2Repaired_thm1_hypotheses :
    let L : Fin 8 → ℝ := ![7, 5, 0, 0, 0, 0, 0, 0]
    (0 : ℝ) < 15 ∧
      (∀ m, ContinuousOn (example2RepairedProb.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example2RepairedProb.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry example2RepairedProb.f) (example2RepairedProb.domainD 15) ∧
      (∀ p ∈ example2RepairedProb.domainD 15, |example2RepairedProb.f p.1 p.2| ≤ 15) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example2RepairedProb.domainD 15 →
        (t, x₂) ∈ example2RepairedProb.domainD 15 →
        |example2RepairedProb.f t x₁ - example2RepairedProb.f t x₂| ≤
          ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 := by
  have hnorm0 : example2RepairedProb.hermiteDerivNorm 0 = Real.exp 1 :=
    (exp_hermiteDerivNorm_eq rfl rfl rfl rfl).1
  have hB0 : example2RepairedProb.stateBound 15 0 = Real.exp 1 + 5 / 128 := by
    rw [BVPProblem.stateBound_zero, hnorm0, greenL1Bound_zero]; ring
  have hB1 : example2RepairedProb.stateBound 15 1 = Real.exp 1 + 5 / 128 := by
    rw [BVPProblem.stateBound_one, hnorm0, greenL1Bound_zero]; ring
  refine ⟨by norm_num, fun _ ↦ (continuous_id.div_const 2).continuousOn, fun _ t ht ↦ ?_,
    example2_f_hypotheses rfl hB0 hB1⟩
  change t / 2 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Existence and uniqueness for `example2RepairedProb` (proportional delay `t / 2`), showing
that the unique solution in the `M = 15` ball coincides with `Real.exp` on `[0, 1]`. -/
theorem example2Repaired_existsUnique :
    ∃ u : ℝ → ℝ, example2RepairedProb.IsSolution u ∧
      example2RepairedProb.SatisfiesAPrioriBound 15 u ∧ EqOn u Real.exp (Icc 0 1) ∧
      (∀ v, example2RepairedProb.IsSolution v →
        example2RepairedProb.SatisfiesAPrioriBound 15 v → EqOn v Real.exp (Icc 0 1)) := by
  obtain ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example2Repaired_thm1_hypotheses
  obtain ⟨u, hu_sol, hu_ap, huniq⟩ :=
    example2RepairedProb.thm1 hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have hexp_ap : example2RepairedProb.SatisfiesAPrioriBound 15 Real.exp :=
    satisfiesAPrioriBound_exp_of le_rfl rfl rfl rfl rfl
  have hex_eq : EqOn Real.exp u (Icc 0 1) := huniq _ example2Repaired_exact_isSolution hexp_ap
  refine ⟨u, hu_sol, hu_ap, hex_eq.symm, fun v hv_sol hv_ap ↦ ?_⟩
  exact (huniq v hv_sol hv_ap).trans hex_eq.symm

end Example2

/-! ### 4. Example 3 (Full Nonlinearity and Lipschitz/Contraction Errata) -/

section Example3

/-- Boundary value problem of Example 3:
`u⁽⁴⁾(t) = eᵗ + (1/9)([u(t/2)]² u'''(t/2) - u'(t)u''(t/2) + u(t)u'''(t) - [u''(t)]²)` with
boundary data `(1, e, 1, e)`. -/
@[expose] noncomputable def example3Prob : BVPProblem where
  f := fun t x ↦ Real.exp t + (1 / 9) * (x 1 ^ 2 * x 7 - x 2 * x 5 + x 0 * x 6 - x 4 ^ 2)
  φ := fun _ t ↦ t / 2
  a := 1
  b := Real.exp 1
  c := 1
  d := Real.exp 1

/-- Definitional formula for `example3Prob.f`. -/
theorem example3Prob_f (t : ℝ) (x : Fin 8 → ℝ) :
    example3Prob.f t x =
      Real.exp t + (1 / 9) * (x 1 ^ 2 * x 7 - x 2 * x 5 + x 0 * x 6 - x 4 ^ 2) := rfl

/-- The function `u(t) = eᵗ` is an exact classical solution of `example3Prob`. -/
theorem example3_exact_isSolution : example3Prob.IsSolution Real.exp := by
  have hφ : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, example3Prob.φ m t ∈ Icc 0 1 := fun _ t ht ↦ by
    change t / 2 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine isSolution_exp_of rfl rfl rfl rfl fun t ht ↦ ?_
  obtain ⟨h0, h1, h2, _, h4, h5, h6, h7⟩ := evalState_exp hφ ht
  dsimp only
  rw [example3Prob_f, h0, h1, h2, h4, h5, h6, h7]
  dsimp only [example3Prob]
  have hcube : (Real.exp (t / 2)) ^ 2 * Real.exp (t / 2) = Real.exp t * Real.exp (t / 2) := by
    rw [sq, ← Real.exp_add, show t / 2 + t / 2 = t by ring]
  rw [hcube, sq]; ring

/-- Closed-form cubic Hermite boundary polynomial of `example3Prob`. -/
theorem example3_hermitePoly (t : ℝ) :
    example3Prob.hermitePoly t =
      (3 - Real.exp 1) * t ^ 3 + (2 * Real.exp 1 - 5) * t ^ 2 + t + 1 :=
  exp_hermitePoly_eq rfl rfl rfl rfl t

/-- Exact supremum norms of the derivatives of the Hermite polynomial for `example3Prob`. -/
theorem example3_hermiteDerivNorm :
    example3Prob.hermiteDerivNorm 0 = Real.exp 1 ∧
      example3Prob.hermiteDerivNorm 1 = Real.exp 1 ∧
      example3Prob.hermiteDerivNorm 2 = 8 - 2 * Real.exp 1 ∧
      example3Prob.hermiteDerivNorm 3 = 18 - 6 * Real.exp 1 :=
  exp_hermiteDerivNorm_eq rfl rfl rfl rfl

private lemma example3_stateBounds :
    example3Prob.stateBound 20 0 = Real.exp 1 + 5 / 96 ∧
      example3Prob.stateBound 20 1 = Real.exp 1 + 5 / 96 ∧
      example3Prob.stateBound 20 2 = Real.exp 1 + 20 * greenL1Bound 1 ∧
      example3Prob.stateBound 20 4 = 29 / 3 - 2 * Real.exp 1 ∧
      example3Prob.stateBound 20 5 = 29 / 3 - 2 * Real.exp 1 ∧
      example3Prob.stateBound 20 6 = 28 - 6 * Real.exp 1 ∧
      example3Prob.stateBound 20 7 = 28 - 6 * Real.exp 1 := by
  obtain ⟨hn0, hn1, hn2, hn3⟩ := example3_hermiteDerivNorm
  refine ⟨by rw [BVPProblem.stateBound_zero, hn0, greenL1Bound_zero]; ring,
    by rw [BVPProblem.stateBound_one, hn0, greenL1Bound_zero]; ring,
    by rw [BVPProblem.stateBound_two, hn1]; ring,
    by rw [BVPProblem.stateBound_four, hn2, greenL1Bound_two]; ring,
    by rw [BVPProblem.stateBound_five, hn2, greenL1Bound_two]; ring,
    by rw [BVPProblem.stateBound_six, hn3, greenL1Bound_three]; ring,
    by rw [BVPProblem.stateBound_seven, hn3, greenL1Bound_three]; ring⟩

private lemma example3_rat_bounds :
    example3Prob.stateBound 20 0 ≤ 2771 / 1000 ∧
      example3Prob.stateBound 20 1 ≤ 2771 / 1000 ∧
      example3Prob.stateBound 20 2 ≤ 2879 / 1000 ∧
      example3Prob.stateBound 20 4 ≤ 4231 / 1000 ∧
      example3Prob.stateBound 20 5 ≤ 4231 / 1000 ∧
      example3Prob.stateBound 20 6 ≤ 11691 / 1000 ∧
      example3Prob.stateBound 20 7 ≤ 11691 / 1000 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  obtain ⟨hs0, hs1, hs2, hs4, hs5, hs6, hs7⟩ := example3_stateBounds
  refine ⟨by rw [hs0]; linarith, by rw [hs1]; linarith,
    by rw [hs2]; linarith [greenL1Bound_one_lt], by rw [hs4]; linarith,
    by rw [hs5]; linarith, by rw [hs6]; linarith, by rw [hs7]; linarith⟩

private lemma example3_hf_bd {p : ℝ × (Fin 8 → ℝ)} (hp : p ∈ example3Prob.domainD 20) :
    |example3Prob.f p.1 p.2| ≤ 20 := by
  obtain ⟨hB0, hB1, hB2, hB4, hB5, hB6, hB7⟩ := example3_rat_bounds
  rw [example3Prob.mem_domainD_iff] at hp
  have hx0 := (hp.2 0).trans hB0; have hx1 := (hp.2 1).trans hB1
  have hx2 := (hp.2 2).trans hB2; have hx4 := (hp.2 4).trans hB4
  have hx5 := (hp.2 5).trans hB5; have hx6 := (hp.2 6).trans hB6
  have hx7 := (hp.2 7).trans hB7
  have hexp_le : |Real.exp p.1| ≤ 2719 / 1000 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr hp.1.2).trans (by linarith [Real.exp_one_lt_d9])
  have h17 : |p.2 1 ^ 2 * p.2 7| ≤ (2771 / 1000) ^ 2 * (11691 / 1000) := by
    rw [abs_mul, abs_pow]; gcongr
  have h25 : |p.2 2 * p.2 5| ≤ (2879 / 1000) * (4231 / 1000) := by rw [abs_mul]; gcongr
  have h06 : |p.2 0 * p.2 6| ≤ (2771 / 1000) * (11691 / 1000) := by rw [abs_mul]; gcongr
  have h4 : |p.2 4 ^ 2| ≤ (4231 / 1000) ^ 2 := by rw [abs_pow]; gcongr
  have hbr := abs_add4_le (p.2 1 ^ 2 * p.2 7) (-(p.2 2 * p.2 5)) (p.2 0 * p.2 6) (-(p.2 4 ^ 2))
  rw [← sub_eq_add_neg (p.2 1 ^ 2 * p.2 7), ← sub_eq_add_neg _ (p.2 4 ^ 2), abs_neg, abs_neg] at hbr
  have htr := abs_add_le (Real.exp p.1)
    ((1 / 9) * (p.2 1 ^ 2 * p.2 7 - p.2 2 * p.2 5 + p.2 0 * p.2 6 - p.2 4 ^ 2))
  rw [← example3Prob_f, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9)] at htr
  linarith

private lemma example3_hf_lip {t : ℝ} {x₁ x₂ : Fin 8 → ℝ}
    (h1 : (t, x₁) ∈ example3Prob.domainD 20) (h2 : (t, x₂) ∈ example3Prob.domainD 20) :
    |example3Prob.f t x₁ - example3Prob.f t x₂| ≤
      (13 / 10) * |x₁ 0 - x₂ 0| + (36 / 5) * |x₁ 1 - x₂ 1| +
        (471 / 1000) * |x₁ 2 - x₂ 2| + (941 / 1000) * |x₁ 4 - x₂ 4| +
        (32 / 100) * |x₁ 5 - x₂ 5| + (31 / 100) * |x₁ 6 - x₂ 6| +
        (86 / 100) * |x₁ 7 - x₂ 7| := by
  obtain ⟨hB0, hB1, hB2, hB4, hB5, hB6, hB7⟩ := example3_rat_bounds
  rw [example3Prob.mem_domainD_iff] at h1 h2
  have h20 := (h2.2 0).trans hB0; have h11 := (h1.2 1).trans hB1
  have h21 := (h2.2 1).trans hB1; have h22 := (h2.2 2).trans hB2
  have h14 := (h1.2 4).trans hB4; have h24 := (h2.2 4).trans hB4
  have h15 := (h1.2 5).trans hB5; have h16 := (h1.2 6).trans hB6
  have h27 := (h2.2 7).trans hB7
  have hsplit : example3Prob.f t x₁ - example3Prob.f t x₂ =
      (1 / 9 * x₁ 6) * (x₁ 0 - x₂ 0) + (1 / 9 * ((x₁ 1 + x₂ 1) * x₂ 7)) * (x₁ 1 - x₂ 1) +
        (-(1 / 9 * x₁ 5)) * (x₁ 2 - x₂ 2) + (-(1 / 9 * (x₁ 4 + x₂ 4))) * (x₁ 4 - x₂ 4) +
        (-(1 / 9 * x₂ 2)) * (x₁ 5 - x₂ 5) + (1 / 9 * x₂ 0) * (x₁ 6 - x₂ 6) +
        (1 / 9 * x₁ 1 ^ 2) * (x₁ 7 - x₂ 7) := by simp only [example3Prob_f]; ring
  have hc0 : |1 / 9 * x₁ 6| ≤ 13 / 10 := by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hc1 : |1 / 9 * ((x₁ 1 + x₂ 1) * x₂ 7)| ≤ 36 / 5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_mul]
    have h12 : |x₁ 1 + x₂ 1| ≤ 2 * (2771 / 1000) := (abs_add_le _ _).trans (by linarith)
    linarith [mul_le_mul h12 h27 (abs_nonneg _) (by positivity)]
  have hc2 : |-(1 / 9 * x₁ 5)| ≤ 471 / 1000 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hc4 : |-(1 / 9 * (x₁ 4 + x₂ 4))| ≤ 941 / 1000 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num)]; linarith [abs_add_le (x₁ 4) (x₂ 4)]
  have hc5 : |-(1 / 9 * x₂ 2)| ≤ 32 / 100 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hc6 : |1 / 9 * x₂ 0| ≤ 31 / 100 := by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hc7 : |1 / 9 * x₁ 1 ^ 2| ≤ 86 / 100 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg (x₁ 1)) h11 2]
  rw [hsplit]
  exact abs_linear7_le hc0 hc1 hc2 hc4 hc5 hc6 hc7

/-- Verification of all hypotheses of `BVPProblem.thm1` for `example3Prob` with `M = 20` and the
repaired Lipschitz vector `L = ![13/10, 36/5, 471/1000, 0, 941/1000, 32/100, 31/100, 86/100]`. -/
theorem example3_thm1_hypotheses :
    let L : Fin 8 → ℝ :=
      ![13 / 10, 36 / 5, 471 / 1000, 0, 941 / 1000, 32 / 100, 31 / 100, 86 / 100]
    (0 : ℝ) < 20 ∧
      (∀ m, ContinuousOn (example3Prob.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example3Prob.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry example3Prob.f) (example3Prob.domainD 20) ∧
      (∀ p ∈ example3Prob.domainD 20, |example3Prob.f p.1 p.2| ≤ 20) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example3Prob.domainD 20 → (t, x₂) ∈ example3Prob.domainD 20 →
        |example3Prob.f t x₁ - example3Prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 := by
  intro L
  refine ⟨by norm_num, fun _ ↦ (continuous_id.div_const 2).continuousOn,
    fun _ t ht ↦ ?_, ?_, fun _ hp ↦ example3_hf_bd hp,
    fun i ↦ by fin_cases i <;> norm_num [L], fun _ _ _ h1 h2 ↦ ?_, ?_⟩
  · change t / 2 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · change ContinuousOn (fun p : ℝ × (Fin 8 → ℝ) ↦
        Real.exp p.1 + (1 / 9) * (p.2 1 ^ 2 * p.2 7 - p.2 2 * p.2 5 + p.2 0 * p.2 6 - p.2 4 ^ 2))
      (example3Prob.domainD 20)
    fun_prop
  · rw [Fin.sum_univ_eight]
    simpa only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] using example3_hf_lip h1 h2
  · rw [contractionConst_def, greenL1Bound_zero, greenL1Bound_two, greenL1Bound_three]
    dsimp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [greenL1Bound_one_lt]

/-- Existence and uniqueness for `example3Prob`, identifying the unique solution in the `M = 20`
ball with `Real.exp` on `[0, 1]`. -/
theorem example3_existsUnique :
    ∃ u : ℝ → ℝ, example3Prob.IsSolution u ∧ example3Prob.SatisfiesAPrioriBound 20 u ∧
      EqOn u Real.exp (Icc 0 1) ∧
      (∀ v, example3Prob.IsSolution v → example3Prob.SatisfiesAPrioriBound 20 v →
        EqOn v Real.exp (Icc 0 1)) := by
  obtain ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example3_thm1_hypotheses
  obtain ⟨u, hu_sol, hu_ap, huniq⟩ :=
    example3Prob.thm1 hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have hexp_ap : example3Prob.SatisfiesAPrioriBound 20 Real.exp :=
    satisfiesAPrioriBound_exp_of (by norm_num) rfl rfl rfl rfl
  have hex_eq : EqOn Real.exp u (Icc 0 1) := huniq _ example3_exact_isSolution hexp_ap
  refine ⟨u, hu_sol, hu_ap, hex_eq.symm, fun v hv_sol hv_ap ↦ ?_⟩
  exact (huniq v hv_sol hv_ap).trans hex_eq.symm

/-- Erratum counterexample for the printed Lipschitz vector in Example 3: both `L₂ = 0.47` and
`L₄ = 0.94` fail the Lipschitz inequality on `example3Prob.domainD 20`. -/
theorem example3_printed_L_counterexample :
    let L_paper : Fin 8 → ℝ :=
      ![130 / 100, 720 / 100, 47 / 100, 0, 94 / 100, 32 / 100, 31 / 100, 86 / 100]
    (∃ x₁ x₂ : Fin 8 → ℝ,
      (0, x₁) ∈ example3Prob.domainD 20 ∧ (0, x₂) ∈ example3Prob.domainD 20 ∧
      ∑ i : Fin 8, L_paper i * |x₂ i - x₁ i| < |example3Prob.f 0 x₂ - example3Prob.f 0 x₁|) ∧
    (∃ x₁' x₂' : Fin 8 → ℝ,
      (0, x₁') ∈ example3Prob.domainD 20 ∧ (0, x₂') ∈ example3Prob.domainD 20 ∧
      ∑ i : Fin 8, L_paper i * |x₂' i - x₁' i| <
        |example3Prob.f 0 x₂' - example3Prob.f 0 x₁'|) := by
  intro L_paper
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  obtain ⟨_, _, hs2, hs4, hs5, _, _⟩ := example3_stateBounds
  have hB2_gt : (1 : ℝ) ≤ example3Prob.stateBound 20 2 := by
    rw [hs2]; linarith [Real.exp_one_gt_d9, greenL1Bound_nonneg 1]
  have hB4_gt : (4 : ℝ) < example3Prob.stateBound 20 4 := by rw [hs4]; linarith
  have hB5_nn : 0 ≤ example3Prob.stateBound 20 5 :=
    example3Prob.stateBound_nonneg (by norm_num) 5
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  constructor
  · let x₁ : Fin 8 → ℝ := Function.update 0 5 (example3Prob.stateBound 20 5)
    let x₂ : Fin 8 → ℝ := Function.update x₁ 2 1
    have hx1 : (0, x₁) ∈ example3Prob.domainD 20 :=
      mem_domainD_single (j := 5) (by norm_num) h0_mem (by rw [abs_of_nonneg hB5_nn])
    have hx2 : (0, x₂) ∈ example3Prob.domainD 20 :=
      mem_domainD_update hx1 (j := 2) (by rw [abs_one]; exact hB2_gt)
    refine ⟨x₁, x₂, hx1, hx2, ?_⟩
    have hsum : ∑ i : Fin 8, L_paper i * |x₂ i - x₁ i| = 47 / 100 := by
      rw [Fin.sum_univ_eight]; simp [L_paper, x₂, x₁]
    have hdiff : |example3Prob.f 0 x₂ - example3Prob.f 0 x₁| = (29 / 3 - 2 * Real.exp 1) / 9 := by
      have hfx1 : example3Prob.f 0 x₁ = Real.exp 0 := by simp [example3Prob_f, x₁]
      have hfx2 : example3Prob.f 0 x₂ = Real.exp 0 - example3Prob.stateBound 20 5 / 9 := by
        simp [example3Prob_f, x₂, x₁]; ring
      rw [hfx2, hfx1, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (div_nonneg hB5_nn (by norm_num)), hs5]
    rw [hsum, hdiff]; linarith
  · let B₄ := example3Prob.stateBound 20 4
    let x₁' : Fin 8 → ℝ := Function.update 0 4 (B₄ - 1 / 10000)
    let x₂' : Fin 8 → ℝ := Function.update 0 4 B₄
    have hx1' : (0, x₁') ∈ example3Prob.domainD 20 :=
      mem_domainD_single (j := 4) (by norm_num) h0_mem
        (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hx2' : (0, x₂') ∈ example3Prob.domainD 20 :=
      mem_domainD_single (j := 4) (by norm_num) h0_mem (by rw [abs_of_nonneg (by linarith)])
    refine ⟨x₁', x₂', hx1', hx2', ?_⟩
    have hsum : ∑ i : Fin 8, L_paper i * |x₂' i - x₁' i| = (94 / 100) * (1 / 10000) := by
      rw [Fin.sum_univ_eight]; simp [L_paper, x₂', x₁']
    have hdiff : |example3Prob.f 0 x₂' - example3Prob.f 0 x₁'| =
        (2 * B₄ - 1 / 10000) * (1 / 90000) := by
      rw [show example3Prob.f 0 x₂' - example3Prob.f 0 x₁' =
          -((2 * B₄ - 1 / 10000) * (1 / 90000)) by simp [example3Prob_f, x₂', x₁']; ring,
        abs_neg, abs_of_nonneg (by nlinarith [hB4_gt])]
    rw [hsum, hdiff, show B₄ = 29 / 3 - 2 * Real.exp 1 from hs4]; linarith

/-- Erratum check for the printed contraction factor `q = 0.6446` in Example 3: the printed
Lipschitz coefficients actually yield `contractionConst L_paper > 0.71 > 0.6446` (while remaining
`< 1`). -/
theorem example3_printed_q_counterexample :
    let L_paper : Fin 8 → ℝ :=
      ![130 / 100, 720 / 100, 47 / 100, 0, 94 / 100, 32 / 100, 31 / 100, 86 / 100]
    (6446 : ℝ) / 10000 < contractionConst L_paper ∧
      (71 : ℝ) / 100 < contractionConst L_paper ∧
      contractionConst L_paper < 1 := by
  intro L_paper
  rw [contractionConst_def, greenL1Bound_zero, greenL1Bound_two, greenL1Bound_three]
  dsimp only [L_paper, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by linarith [greenL1Bound_nonneg 1], by linarith [greenL1Bound_nonneg 1],
    by linarith [greenL1Bound_one_lt]⟩

end Example3

/-! ### 5. Example 4 (Both Equation (45) and Displayed Nonlinearity) -/

section Example4

/-- Common deviating argument vector `φ = (t/2, t², t²/2, t²/3)` for Examples 4 and 6. -/
@[expose] noncomputable def example4Phi : Fin 4 → ℝ → ℝ :=
  ![fun t ↦ t / 2, fun t ↦ t ^ 2, fun t ↦ t ^ 2 / 2, fun t ↦ t ^ 2 / 3]

private lemma example4Phi_continuousOn : ∀ m, ContinuousOn (example4Phi m) (Icc 0 1) := by
  intro m; fin_cases m
  · change ContinuousOn (fun t : ℝ ↦ t / 2) (Icc 0 1); fun_prop
  · change ContinuousOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1); fun_prop
  · change ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2) (Icc 0 1); fun_prop
  · change ContinuousOn (fun t : ℝ ↦ t ^ 2 / 3) (Icc 0 1); fun_prop

private lemma example4Phi_mem : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, example4Phi m t ∈ Icc 0 1 := by
  intro m t ht; fin_cases m
  · change t / 2 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · change t ^ 2 ∈ Icc 0 1; exact ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  · change t ^ 2 / 2 ∈ Icc 0 1; exact ⟨by positivity, by nlinarith [ht.1, ht.2, sq_nonneg t]⟩
  · change t ^ 2 / 3 ∈ Icc 0 1; exact ⟨by positivity, by nlinarith [ht.1, ht.2, sq_nonneg t]⟩

/-- Example 4 problem with coefficient `1/2` on `u'(t)u'(φ₁(t))`. -/
@[expose] noncomputable def example4ProbEq45 : BVPProblem where
  f := fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + (1 / 2) * x 2 * x 3 +
    (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7))
  φ := example4Phi
  a := 1
  b := 19 / 6
  c := 1
  d := 7 / 2

/-- Example 4 problem matching the displayed nonlinearity (coefficient `1` on `u'(t)u'(φ₁(t))`).
-/
@[expose] noncomputable def example4ProbDisplay : BVPProblem where
  f := fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + x 2 * x 3 +
    (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7))
  φ := example4Phi
  a := 1
  b := 19 / 6
  c := 1
  d := 7 / 2

/-- Definitional formula for `example4ProbEq45.f`. -/
theorem example4ProbEq45_f (t : ℝ) (x : Fin 8 → ℝ) :
    example4ProbEq45.f t x = t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + (1 / 2) * x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)) := rfl

/-- Definitional formula for `example4ProbDisplay.f`. -/
theorem example4ProbDisplay_f (t : ℝ) (x : Fin 8 → ℝ) :
    example4ProbDisplay.f t x = t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)) := rfl

private lemma poly46_hermitePoly_eq {prob : BVPProblem} (ha : prob.a = 1) (hb : prob.b = 19 / 6)
    (hc : prob.c = 1) (hd : prob.d = 7 / 2) (t : ℝ) :
    prob.hermitePoly t = t ^ 3 / 6 + t ^ 2 + t + 1 := by
  rw [prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def, ha, hb, hc, hd]; ring

private lemma poly46_hermiteDerivNorm_eq {prob : BVPProblem} (ha : prob.a = 1)
    (hb : prob.b = 19 / 6) (hc : prob.c = 1) (hd : prob.d = 7 / 2) :
    prob.hermiteDerivNorm 0 = 19 / 6 ∧ prob.hermiteDerivNorm 1 = 7 / 2 ∧
      prob.hermiteDerivNorm 2 = 3 ∧ prob.hermiteDerivNorm 3 = 1 := by
  have hfn : prob.hermitePoly = ODE.clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d :=
    prob.hermitePoly_def
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hermiteDerivNorm_eq_of (t₀ := 1) (right_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · rw [Fin.val_zero, iteratedDeriv_zero, poly46_hermitePoly_eq ha hb hc hd]; norm_num
    · rw [Fin.val_zero, iteratedDeriv_zero, poly46_hermitePoly_eq ha hb hc hd,
        abs_of_nonneg (by nlinarith [ht.1, sq_nonneg t, pow_nonneg ht.1 3])]
      nlinarith [ht.1, ht.2, sq_nonneg t]
  · refine hermiteDerivNorm_eq_of (t₀ := 1) (right_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · rw [Fin.val_one, iteratedDeriv_one, hfn, ODE.deriv_clampedBeamBoundaryPoly, ha, hb, hc, hd]
      norm_num
    · rw [Fin.val_one, iteratedDeriv_one, hfn, ODE.deriv_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 1 + 2 * (3 * (19 / 6 - 1) - 2 * 1 - 7 / 2) * t +
          3 * (2 * (1 - 19 / 6) + 1 + 7 / 2) * t ^ 2 = t ^ 2 / 2 + 2 * t + 1 by ring,
        abs_of_nonneg (by nlinarith [ht.1, sq_nonneg t])]
      nlinarith [ht.1, ht.2]
  · refine hermiteDerivNorm_eq_of (t₀ := 1) (right_mem_Icc.mpr zero_le_one) ?_ fun t ht ↦ ?_
    · change |iteratedDeriv 2 prob.hermitePoly 1| = 3
      rw [hfn, ODE.iteratedDeriv_two_clampedBeamBoundaryPoly, ha, hb, hc, hd]; norm_num
    · change |iteratedDeriv 2 prob.hermitePoly t| ≤ 3
      rw [hfn, ODE.iteratedDeriv_two_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 2 * (3 * (19 / 6 - 1) - 2 * 1 - 7 / 2) +
          6 * (2 * (1 - 19 / 6) + 1 + 7 / 2) * t = t + 2 by ring,
        abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
  · refine hermiteDerivNorm_eq_of (t₀ := 0) (left_mem_Icc.mpr zero_le_one) ?_ fun t _ ↦ ?_
    · change |iteratedDeriv 3 prob.hermitePoly 0| = 1
      rw [hfn, ODE.iteratedDeriv_three_clampedBeamBoundaryPoly, ha, hb, hc, hd]; norm_num
    · change |iteratedDeriv 3 prob.hermitePoly t| ≤ 1
      rw [hfn, ODE.iteratedDeriv_three_clampedBeamBoundaryPoly, ha, hb, hc, hd,
        show 6 * (2 * (1 - 19 / 6) + 1 + 7 / 2) = (1 : ℝ) by ring, abs_one]

/-- Closed-form cubic Hermite boundary polynomial of `example4ProbDisplay` (and `example4ProbEq45`).
-/
theorem example4_hermitePoly (t : ℝ) :
    example4ProbDisplay.hermitePoly t = t ^ 3 / 6 + t ^ 2 + t + 1 :=
  poly46_hermitePoly_eq rfl rfl rfl rfl t

/-- Exact supremum norms of the derivatives of the Hermite polynomial for Example 4. -/
theorem example4_hermiteDerivNorm :
    example4ProbDisplay.hermiteDerivNorm 0 = 19 / 6 ∧
      example4ProbDisplay.hermiteDerivNorm 1 = 7 / 2 ∧
      example4ProbDisplay.hermiteDerivNorm 2 = 3 ∧
      example4ProbDisplay.hermiteDerivNorm 3 = 1 :=
  poly46_hermiteDerivNorm_eq rfl rfl rfl rfl

private lemma example4_stateBounds {prob : BVPProblem}
    (ha : prob.a = 1) (hb : prob.b = 19 / 6) (hc : prob.c = 1) (hd : prob.d = 7 / 2) :
    prob.stateBound 23 0 = 413 / 128 ∧ prob.stateBound 23 1 = 413 / 128 ∧
      prob.stateBound 23 2 ≤ 37 / 10 ∧ prob.stateBound 23 3 ≤ 37 / 10 ∧
      prob.stateBound 23 4 = 59 / 12 ∧ prob.stateBound 23 5 = 59 / 12 := by
  obtain ⟨hn0, hn1, hn2, _⟩ := poly46_hermiteDerivNorm_eq ha hb hc hd
  refine ⟨by rw [BVPProblem.stateBound_zero, hn0, greenL1Bound_zero]; norm_num,
    by rw [BVPProblem.stateBound_one, hn0, greenL1Bound_zero]; norm_num,
    by rw [BVPProblem.stateBound_two, hn1]; linarith [greenL1Bound_one_lt],
    by rw [BVPProblem.stateBound_three, hn1]; linarith [greenL1Bound_one_lt],
    by rw [BVPProblem.stateBound_four, hn2, greenL1Bound_two]; norm_num,
    by rw [BVPProblem.stateBound_five, hn2, greenL1Bound_two]; norm_num⟩

private lemma example4_hf_bd (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {prob : BVPProblem}
    (hf : prob.f = fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + α * x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)))
    (ha : prob.a = 1) (hb : prob.b = 19 / 6) (hc : prob.c = 1) (hd : prob.d = 7 / 2)
    {p : ℝ × (Fin 8 → ℝ)} (hp : p ∈ prob.domainD 23) : |prob.f p.1 p.2| ≤ 23 := by
  obtain ⟨hB0, hB1, hB2, hB3, hB4, hB5⟩ := example4_stateBounds ha hb hc hd
  rw [prob.mem_domainD_iff] at hp
  have hx0 : |p.2 0| ≤ 413 / 128 := hB0 ▸ hp.2 0
  have hx1 : |p.2 1| ≤ 413 / 128 := hB1 ▸ hp.2 1
  have hx2 := (hp.2 2).trans hB2; have hx3 := (hp.2 3).trans hB3
  have hx4 : |p.2 4| ≤ 59 / 12 := hB4 ▸ hp.2 4
  have hx5 : |p.2 5| ≤ 59 / 12 := hB5 ▸ hp.2 5
  have ht2 : |p.1 ^ 2| ≤ 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg p.1, show |p.1| ≤ 1 by rw [abs_of_nonneg hp.1.1]; exact hp.1.2]
  have htrig : |(1 / 4 : ℝ) * (Real.sin (p.2 6) + Real.cos (p.2 7))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith [(abs_add_le _ _).trans (add_le_add (Real.abs_sin_le_one (p.2 6))
      (Real.abs_cos_le_one (p.2 7)))]
  have h23 : |α * p.2 2 * p.2 3| ≤ (37 / 10) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    linarith [mul_le_mul (mul_le_mul hα1 hx2 (abs_nonneg _) zero_le_one) hx3 (abs_nonneg _)
      (by positivity)]
  have h450 : |(1 / 8 : ℝ) * (p.2 4 + p.2 5) * p.2 0| ≤
      (1 / 8) * (2 * (59 / 12)) * (413 / 128) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith))
      (by norm_num)) hx0 (abs_nonneg _) (by positivity)
  have h0b : |1 / 4 * p.2 0| ≤ (1 / 4) * (413 / 128) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have h1b : |1 / 4 * p.2 1 ^ 2| ≤ (1 / 4) * (413 / 128) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg (p.2 1)) hx1 2]
  have hsplit : prob.f p.1 p.2 = p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2 +
      (α * p.2 2 * p.2 3) + (1 / 8) * (p.2 4 + p.2 5) * p.2 0 +
      (1 / 4) * (Real.sin (p.2 6) + Real.cos (p.2 7)) := by rw [hf]; dsimp only; ring
  have htri := abs_add_le (p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2 +
    (α * p.2 2 * p.2 3) + (1 / 8) * (p.2 4 + p.2 5) * p.2 0)
    ((1 / 4) * (Real.sin (p.2 6) + Real.cos (p.2 7)))
  have htri2 := abs_add_le (p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2 +
    (α * p.2 2 * p.2 3)) ((1 / 8) * (p.2 4 + p.2 5) * p.2 0)
  have htri3 := abs_add4_le (p.1 ^ 2) (-(1 / 4 * p.2 0)) ((1 / 4) * p.2 1 ^ 2) (α * p.2 2 * p.2 3)
  rw [← hsplit] at htri; rw [abs_neg] at htri3; linarith

private lemma example4_hf_lip (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {prob : BVPProblem}
    (hf : prob.f = fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + α * x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)))
    (ha : prob.a = 1) (hb : prob.b = 19 / 6) (hc : prob.c = 1) (hd : prob.d = 7 / 2)
    {t : ℝ} {x₁ x₂ : Fin 8 → ℝ}
    (h1 : (t, x₁) ∈ prob.domainD 23) (h2 : (t, x₂) ∈ prob.domainD 23) :
    |prob.f t x₁ - prob.f t x₂| ≤
      (148 / 100) * |x₁ 0 - x₂ 0| + (162 / 100) * |x₁ 1 - x₂ 1| +
        (37 / 10) * |x₁ 2 - x₂ 2| + (37 / 10) * |x₁ 3 - x₂ 3| +
        (41 / 100) * |x₁ 4 - x₂ 4| + (41 / 100) * |x₁ 5 - x₂ 5| +
        (25 / 100) * |x₁ 6 - x₂ 6| + (25 / 100) * |x₁ 7 - x₂ 7| := by
  obtain ⟨hB0, hB1, hB2, hB3, hB4, hB5⟩ := example4_stateBounds ha hb hc hd
  rw [prob.mem_domainD_iff] at h1 h2
  have h11 : |x₁ 1| ≤ 413 / 128 := hB1 ▸ h1.2 1
  have h21 : |x₂ 1| ≤ 413 / 128 := hB1 ▸ h2.2 1
  have h22 := (h2.2 2).trans hB2; have h13 := (h1.2 3).trans hB3
  have h14 : |x₁ 4| ≤ 59 / 12 := hB4 ▸ h1.2 4
  have h15 : |x₁ 5| ≤ 59 / 12 := hB5 ▸ h1.2 5
  have h20 : |x₂ 0| ≤ 413 / 128 := hB0 ▸ h2.2 0
  have hc0 : |-(1 / 4 : ℝ) + (1 / 8) * (x₁ 4 + x₁ 5)| ≤ 148 / 100 := by
    have ha1 := abs_add_le (-(1 / 4 : ℝ)) ((1 / 8) * (x₁ 4 + x₁ 5))
    rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ha1
    linarith [abs_add_le (x₁ 4) (x₁ 5)]
  have hc1 : |(1 / 4 : ℝ) * (x₁ 1 + x₂ 1)| ≤ 162 / 100 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [abs_add_le (x₁ 1) (x₂ 1)]
  have hc2 : |α * x₁ 3| ≤ 37 / 10 := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul hα1 h13 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hc3 : |α * x₂ 2| ≤ 37 / 10 := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul hα1 h22 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hc4 : |(1 / 8 : ℝ) * x₂ 0| ≤ 41 / 100 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hs6 : |(1 / 4 : ℝ) * (Real.sin (x₁ 6) - Real.sin (x₂ 6))| ≤
      (25 / 100) * |x₁ 6 - x₂ 6| := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_sin_sub_sin_le (x₁ 6) (x₂ 6)]
  have hs7 : |(1 / 4 : ℝ) * (Real.cos (x₁ 7) - Real.cos (x₂ 7))| ≤
      (25 / 100) * |x₁ 7 - x₂ 7| := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_cos_sub_cos_le (x₁ 7) (x₂ 7)]
  have hmain := abs_linear8_le
    (d₀ := x₁ 0 - x₂ 0) (d₁ := x₁ 1 - x₂ 1) (d₂ := x₁ 2 - x₂ 2) (d₃ := x₁ 3 - x₂ 3)
    (d₄ := x₁ 4 - x₂ 4) (d₅ := x₁ 5 - x₂ 5)
    (d₆ := (1 / 4) * (Real.sin (x₁ 6) - Real.sin (x₂ 6)))
    (d₇ := (1 / 4) * (Real.cos (x₁ 7) - Real.cos (x₂ 7)))
    hc0 hc1 hc2 hc3 hc4 hc4 (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [show (-(1 / 4) + 1 / 8 * (x₁ 4 + x₁ 5)) * (x₁ 0 - x₂ 0) +
      (1 / 4 * (x₁ 1 + x₂ 1)) * (x₁ 1 - x₂ 1) + (α * x₁ 3) * (x₁ 2 - x₂ 2) +
      (α * x₂ 2) * (x₁ 3 - x₂ 3) + (1 / 8 * x₂ 0) * (x₁ 4 - x₂ 4) +
      (1 / 8 * x₂ 0) * (x₁ 5 - x₂ 5) + 1 * ((1 / 4) * (Real.sin (x₁ 6) - Real.sin (x₂ 6))) +
      1 * ((1 / 4) * (Real.cos (x₁ 7) - Real.cos (x₂ 7))) = prob.f t x₁ - prob.f t x₂
    by rw [hf]; dsimp only; ring] at hmain
  linarith

private lemma example4_common_hypotheses (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {prob : BVPProblem}
    (hf : prob.f = fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + α * x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)))
    (hφ : prob.φ = example4Phi) (ha : prob.a = 1) (hb : prob.b = 19 / 6)
    (hc : prob.c = 1) (hd : prob.d = 7 / 2) :
    let L : Fin 8 → ℝ :=
      ![148 / 100, 162 / 100, 37 / 10, 37 / 10, 41 / 100, 41 / 100, 25 / 100, 25 / 100]
    (0 : ℝ) < 23 ∧
      (∀ m, ContinuousOn (prob.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry prob.f) (prob.domainD 23) ∧
      (∀ p ∈ prob.domainD 23, |prob.f p.1 p.2| ≤ 23) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ prob.domainD 23 → (t, x₂) ∈ prob.domainD 23 →
        |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 := by
  intro L
  refine ⟨by norm_num, hφ ▸ example4Phi_continuousOn, hφ ▸ example4Phi_mem, ?_,
    fun _ hp ↦ example4_hf_bd α hα0 hα1 hf ha hb hc hd hp,
    fun i ↦ by fin_cases i <;> norm_num [L], fun _ _ _ h1 h2 ↦ ?_, ?_⟩
  · rw [hf]
    change ContinuousOn (fun p : ℝ × (Fin 8 → ℝ) ↦ p.1 ^ 2 - (1 / 4) * p.2 0 +
        (1 / 4) * p.2 1 ^ 2 + α * p.2 2 * p.2 3 + (1 / 8) * (p.2 4 + p.2 5) * p.2 0 +
        (1 / 4) * (Real.sin (p.2 6) + Real.cos (p.2 7))) (prob.domainD 23)
    fun_prop
  · rw [Fin.sum_univ_eight]
    simpa only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      example4_hf_lip α hα0 hα1 hf ha hb hc hd h1 h2
  · rw [contractionConst_def, greenL1Bound_zero, greenL1Bound_two, greenL1Bound_three]
    dsimp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [greenL1Bound_one_lt]

/-- Verification of all hypotheses of `BVPProblem.thm1` for `example4ProbEq45` with `M = 23` and
`L = ![148/100, 162/100, 37/10, 37/10, 41/100, 41/100, 25/100, 25/100]`. -/
theorem example4Eq45_thm1_hypotheses :
    let L : Fin 8 → ℝ :=
      ![148 / 100, 162 / 100, 37 / 10, 37 / 10, 41 / 100, 41 / 100, 25 / 100, 25 / 100]
    (0 : ℝ) < 23 ∧
      (∀ m, ContinuousOn (example4ProbEq45.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example4ProbEq45.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry example4ProbEq45.f) (example4ProbEq45.domainD 23) ∧
      (∀ p ∈ example4ProbEq45.domainD 23, |example4ProbEq45.f p.1 p.2| ≤ 23) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example4ProbEq45.domainD 23 → (t, x₂) ∈ example4ProbEq45.domainD 23 →
        |example4ProbEq45.f t x₁ - example4ProbEq45.f t x₂| ≤
          ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 :=
  example4_common_hypotheses (1 / 2) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl

/-- Existence and uniqueness of a `C⁴([0, 1])` solution satisfying the `M = 23` a priori bounds
for `example4ProbEq45`. -/
theorem example4Eq45_existsUnique :
    ∃ u : ℝ → ℝ, example4ProbEq45.IsSolution u ∧ example4ProbEq45.SatisfiesAPrioriBound 23 u ∧
      (∀ v, example4ProbEq45.IsSolution v → example4ProbEq45.SatisfiesAPrioriBound 23 v →
        EqOn v u (Icc 0 1)) :=
  let ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example4Eq45_thm1_hypotheses
  example4ProbEq45.thm1 hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq

/-- Verification of all hypotheses of `BVPProblem.thm1` for `example4ProbDisplay` with `M = 23`
and `L = ![148/100, 162/100, 37/10, 37/10, 41/100, 41/100, 25/100, 25/100]`. -/
theorem example4Display_thm1_hypotheses :
    let L : Fin 8 → ℝ :=
      ![148 / 100, 162 / 100, 37 / 10, 37 / 10, 41 / 100, 41 / 100, 25 / 100, 25 / 100]
    (0 : ℝ) < 23 ∧
      (∀ m, ContinuousOn (example4ProbDisplay.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example4ProbDisplay.φ m t ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry example4ProbDisplay.f) (example4ProbDisplay.domainD 23) ∧
      (∀ p ∈ example4ProbDisplay.domainD 23, |example4ProbDisplay.f p.1 p.2| ≤ 23) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example4ProbDisplay.domainD 23 →
        (t, x₂) ∈ example4ProbDisplay.domainD 23 →
        |example4ProbDisplay.f t x₁ - example4ProbDisplay.f t x₂| ≤
          ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 :=
  example4_common_hypotheses 1 zero_le_one le_rfl (by ext t x; simp [example4ProbDisplay_f])
    rfl rfl rfl rfl rfl

/-- Existence and uniqueness of a `C⁴([0, 1])` solution satisfying the `M = 23` a priori bounds
for `example4ProbDisplay`. -/
theorem example4Display_existsUnique :
    ∃ u : ℝ → ℝ, example4ProbDisplay.IsSolution u ∧
      example4ProbDisplay.SatisfiesAPrioriBound 23 u ∧
      (∀ v, example4ProbDisplay.IsSolution v →
        example4ProbDisplay.SatisfiesAPrioriBound 23 v → EqOn v u (Icc 0 1)) :=
  let ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example4Display_thm1_hypotheses
  example4ProbDisplay.thm1 hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq

end Example4

/-! ### 6. Examples 5 and 6 (Failure of Any `M`-Bound on $\mathcal{D}_M$) -/

section Examples5And6

private lemma quartic_gt_self {M B : ℝ} (hB52 : 5 / 2 < B) (hBM12 : M / 12 < B) :
    M < B ^ 4 := by
  rcases le_or_gt M 39 with hle | hgt
  · have hpow := pow_lt_pow_left₀ hB52 (by norm_num) (by norm_num : 4 ≠ 0)
    linarith [show (39 : ℝ) < (5 / 2 : ℝ) ^ 4 by norm_num]
  · have hpow := pow_lt_pow_left₀ hBM12 (by positivity) (by norm_num : 4 ≠ 0)
    have hp := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
    have h3 : (20736 : ℝ) < M ^ 3 := by linarith [show (20736 : ℝ) < 39 ^ 3 by norm_num]
    nlinarith [show (M / 12) ^ 4 - M = M * (M ^ 3 - 20736) / 20736 by ring]

/-- Boundary value problem of Example 5:
`u⁽⁴⁾(t) = [u''(t/4)]⁴` on `[0, 1]` with boundary data `(1, e, 1, e)`. -/
@[expose] noncomputable def example5Prob : BVPProblem where
  f := fun _ x ↦ x 5 ^ 4
  φ := fun _ t ↦ t / 4
  a := 1
  b := Real.exp 1
  c := 1
  d := Real.exp 1

/-- Definitional formula for `example5Prob.f`. -/
theorem example5Prob_f (t : ℝ) (x : Fin 8 → ℝ) : example5Prob.f t x = x 5 ^ 4 := rfl

/-- The function `u(t) = eᵗ` is an exact classical solution of `example5Prob`. -/
theorem example5_exact_isSolution : example5Prob.IsSolution Real.exp := by
  have hφ : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, example5Prob.φ m t ∈ Icc 0 1 := fun _ t ht ↦ by
    change t / 4 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine isSolution_exp_of rfl rfl rfl rfl fun t ht ↦ ?_
  obtain ⟨_, _, _, _, _, h5, _, _⟩ := evalState_exp hφ ht
  dsimp only; rw [example5Prob_f, h5]
  change Real.exp t = (Real.exp (t / 4)) ^ 4
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- No radius `M > 0` makes `example5Prob.f` bounded by `M` on `example5Prob.domainD M`. -/
theorem example5_no_aPriori_bound :
    ∀ M > 0, ∃ p ∈ example5Prob.domainD M, M < |example5Prob.f p.1 p.2| := by
  intro M hM
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  let B₅ := example5Prob.stateBound M 5
  have hB5_eq : B₅ = 8 - 2 * Real.exp 1 + M / 12 := by
    have hn2 := (exp_hermiteDerivNorm_eq (prob := example5Prob) rfl rfl rfl rfl).2.2.1
    rw [show B₅ = example5Prob.stateBound M 5 from rfl, BVPProblem.stateBound_five, hn2,
      greenL1Bound_two]; ring
  have hB5_nn : 0 ≤ B₅ := example5Prob.stateBound_nonneg hM.le 5
  let p : ℝ × (Fin 8 → ℝ) := (0, Function.update 0 5 B₅)
  refine ⟨p, mem_domainD_single (j := 5) hM.le (left_mem_Icc.mpr zero_le_one)
    (by rw [abs_of_nonneg hB5_nn]), ?_⟩
  rw [show |example5Prob.f p.1 p.2| = B₅ ^ 4 by
    simp only [example5Prob_f, p, Function.update_self, abs_pow, abs_of_nonneg hB5_nn]]
  exact quartic_gt_self (by rw [hB5_eq]; linarith) (by rw [hB5_eq]; linarith)

/-- Boundary value problem of Example 6:
`u⁽⁴⁾(t) = [u(t)]² + [u''(t²/2)]⁴` on `[0, 1]` with boundary data `(1, 19/6, 1, 7/2)`. -/
@[expose] noncomputable def example6Prob : BVPProblem where
  f := fun _ x ↦ x 0 ^ 2 + x 5 ^ 4
  φ := example4Phi
  a := 1
  b := 19 / 6
  c := 1
  d := 7 / 2

/-- Definitional formula for `example6Prob.f`. -/
theorem example6Prob_f (t : ℝ) (x : Fin 8 → ℝ) :
    example6Prob.f t x = x 0 ^ 2 + x 5 ^ 4 := rfl

/-- No radius `M > 0` makes `example6Prob.f` bounded by `M` on `example6Prob.domainD M`. -/
theorem example6_no_aPriori_bound :
    ∀ M > 0, ∃ p ∈ example6Prob.domainD M, M < |example6Prob.f p.1 p.2| := by
  intro M hM
  let B₅ := example6Prob.stateBound M 5
  have hB5_eq : B₅ = 3 + M / 12 := by
    have hn2 := (poly46_hermiteDerivNorm_eq (prob := example6Prob) rfl rfl rfl rfl).2.2.1
    rw [show B₅ = example6Prob.stateBound M 5 from rfl, BVPProblem.stateBound_five, hn2,
      greenL1Bound_two]; ring
  have hB5_nn : 0 ≤ B₅ := example6Prob.stateBound_nonneg hM.le 5
  let p : ℝ × (Fin 8 → ℝ) := (0, Function.update 0 5 B₅)
  refine ⟨p, mem_domainD_single (j := 5) hM.le (left_mem_Icc.mpr zero_le_one)
    (by rw [abs_of_nonneg hB5_nn]), ?_⟩
  rw [show |example6Prob.f p.1 p.2| = B₅ ^ 4 by
    simp [example6Prob_f, p, abs_of_nonneg (pow_nonneg hB5_nn 4)]]
  exact quartic_gt_self (by rw [hB5_eq]; linarith) (by rw [hB5_eq]; linarith)

end Examples5And6

end Papers.arxiv_2208_05685

end
