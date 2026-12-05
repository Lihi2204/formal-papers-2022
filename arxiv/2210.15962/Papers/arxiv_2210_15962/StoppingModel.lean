module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borko Bošković, Jana Herzog, Janez Brest,
   "Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem",
   arXiv:2210.15962, https://arxiv.org/abs/2210.15962, DOI:
   https://doi.org/10.1016/j.jocs.2024.102260. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Predictive Exponential Stopping Model (`arXiv:2210.15962`, Section 4)

This module formalizes the predictive exponential distribution model for stopping conditions
and optimality probability in Section 4 of Bošković, Herzog, and Brest (`arXiv:2210.15962`),
connecting Eq. (6) (, `main.tex:469-472`) and Eq. (7)
(, `main.tex:483-486`) directly to Mathlib's canonical exponential
distribution `ProbabilityTheory.expMeasure` (`Mathlib.Probability.Distributions.Exponential`):

* **Optimality probability (Eq. 7)**: `optProbability lam totalNSEs = 1 - exp (-lam * totalNSEs)`,
  proved equal to `ProbabilityTheory.cdf (ProbabilityTheory.expMeasure lam) totalNSEs` for
  `0 < lam` and `0 ≤ totalNSEs`.
* **Independent-run pooling (`main.tex:474-481`)**: pooling `N` independent exponential runs
  with budgets `nses : Fin N → ℝ` satisfies
  `1 - ∏ i, (1 - optProbability lam (nses i)) = optProbability lam (∑ i, nses i)`.
* **Stopping condition inversion (Eq. 6 ↔ Eq. 7)**:
  `stoppingLimit lam N P = log (1 - P) / (-lam * N)` is the exact unique per-run budget achieving
  pooled probability `P` across `N` independent runs.
* **Fitted rate and stopping limit (`main.tex:438, 470`)**: `sokolLambda L = 0.006753 * 0.8617 ^ L`
  and `sokolStoppingLimit L = stoppingLimit (sokolLambda L) 100 (99 / 100)`, with positivity,
  exact geometric scaling `(10000 / 8617)` per increment of `L`, and strict monotonicity.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_15962

open ProbabilityTheory Filter

/-! ### 1. Exponential Optimality Probability (Eq. 7) and Stopping Condition (Eq. 6) -/

/-- Optimality probability `P = 1 - exp (-λ · totalNSEs)` under the exponential stopping model
(Eq. 7, , `main.tex:484`). -/
noncomputable def optProbability (lam totalNSEs : ℝ) : ℝ :=
  1 - Real.exp (-lam * totalNSEs)

/-- Per-run evaluation budget `NSEs_lmt = ln(1 - P) / (-λ · N)` needed to reach optimality with
probability `P` across `N` independent runs (Eq. 6, , `main.tex:470`). -/
noncomputable def stoppingLimit (lam : ℝ) (N : ℕ) (P : ℝ) : ℝ :=
  Real.log (1 - P) / (-lam * (N : ℝ))

/-- Fitted exponential decay parameter `λ(L) = 0.006753 · 0.8617 ^ L` from Section 4.1
(`main.tex:438`, `main.tex:470`). -/
noncomputable def sokolLambda (L : ℕ) : ℝ :=
  (6753 / 1000000 : ℝ) * (8617 / 10000 : ℝ) ^ L

/-- Paper's 99%-probability stopping limit `NSEs_lmt(L)` for `N = 100` independent runs
(Eq. 6, `main.tex:470`). -/
noncomputable def sokolStoppingLimit (L : ℕ) : ℝ :=
  stoppingLimit (sokolLambda L) 100 (99 / 100)

/-- For `0 < lam` and `0 ≤ x`, Eq. (7) coincides identically with the cumulative distribution
function of Mathlib's canonical exponential distribution `ProbabilityTheory.expMeasure lam`. -/
theorem optProbability_eq_cdf_expMeasure {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    optProbability lam x = cdf (expMeasure lam) x := by
  simp [optProbability, cdf_expMeasure_eq hlam x, hx, neg_mul]

/-- Independent-run pooling identity (`main.tex:474-476, 480-481`):
if `N` independent runs each succeed with exponential probability `optProbability lam (nses i)`,
the probability that at least one run reaches the optimum equals `optProbability lam (∑ i, nses i)`,
justifying treating `N` independent runs as a single combined run. -/
theorem optProbability_sum_eq_one_sub_prod_survival {N : ℕ} (lam : ℝ) (nses : Fin N → ℝ) :
    1 - ∏ i : Fin N, (1 - optProbability lam (nses i)) =
      optProbability lam (∑ i : Fin N, nses i) := by
  have hterm : ∀ i : Fin N, 1 - optProbability lam (nses i) = Real.exp (-lam * nses i) := by
    intro i
    simp [optProbability]
  simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]
  rfl

/-- Equivalent `cdf (expMeasure lam)` formulation of independent-run pooling for nonnegative
per-run evaluation budgets. -/
theorem cdf_expMeasure_sum_eq_one_sub_prod {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (nses : Fin N → ℝ) (hnonneg : ∀ i, 0 ≤ nses i) :
    1 - ∏ i : Fin N, (1 - cdf (expMeasure lam) (nses i)) =
      cdf (expMeasure lam) (∑ i : Fin N, nses i) := by
  have hsum : 0 ≤ ∑ i : Fin N, nses i := Finset.sum_nonneg fun i _ ↦ hnonneg i
  rw [← optProbability_eq_cdf_expMeasure hlam hsum,
    ← optProbability_sum_eq_one_sub_prod_survival lam nses]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [optProbability_eq_cdf_expMeasure hlam (hnonneg i)]

/-- Exact algebraic equivalence between Eq. (6) and Eq. (7): for `0 < lam`, `0 < N`, and `P < 1`,
`N` equal runs of budget `x` achieve optimality probability `P` iff `x = stoppingLimit lam N P`. -/
theorem optProbability_mul_eq_iff_eq_stoppingLimit {lam x P : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N) (hP : P < 1) :
    optProbability lam ((N : ℝ) * x) = P ↔ x = stoppingLimit lam N P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1P : 0 < 1 - P := sub_pos.mpr hP
  have hden : -lam * (N : ℝ) ≠ 0 := by nlinarith
  rw [optProbability, stoppingLimit]
  constructor
  · intro h
    have hexp : Real.exp (-lam * ((N : ℝ) * x)) = 1 - P := by linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    exact (eq_div_iff_mul_eq hden).mpr (by linarith)
  · intro hx
    rw [hx]
    have harg : -lam * ((N : ℝ) * (Real.log (1 - P) / (-lam * (N : ℝ)))) = Real.log (1 - P) := by
      field_simp [hden]
    rw [harg, Real.exp_log h1P]
    ring

/-- Substituting Eq. (6) (`stoppingLimit lam N P`) into Eq. (7) across `N` identical runs
recovers the target probability `P` identically. -/
theorem optProbability_sum_stoppingLimit {lam P : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N) (hP : P < 1) :
    optProbability lam (∑ _ : Fin N, stoppingLimit lam N P) = P := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact (optProbability_mul_eq_iff_eq_stoppingLimit hlam hN hP).mpr rfl

/-- For `0 < lam`, `0 < N`, and `0 < P < 1`, the stopping limit Eq. (6) is strictly positive. -/
theorem stoppingLimit_pos {lam P : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N) (hP0 : 0 < P) (hP1 : P < 1) :
    0 < stoppingLimit lam N P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : Real.log (1 - P) < 0 := Real.log_neg (by linarith) (by linarith)
  have hden : -lam * (N : ℝ) < 0 := by nlinarith
  exact div_pos_of_neg_of_neg hlog hden

/-- For `0 < lam`, `optProbability lam` is strictly increasing in total evaluations. -/
theorem optProbability_strictMono {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (optProbability lam) := by
  intro x y hxy
  rw [optProbability, optProbability]
  have harg : -lam * y < -lam * x := by nlinarith
  linarith [Real.exp_lt_exp.mpr harg]

/-- For `0 < lam` and `0 < totalNSEs`, `optProbability lam totalNSEs` lies strictly in `(0, 1)`. -/
theorem optProbability_mem_Ioo {lam totalNSEs : ℝ} (hlam : 0 < lam) (hx : 0 < totalNSEs) :
    0 < optProbability lam totalNSEs ∧ optProbability lam totalNSEs < 1 := by
  rw [optProbability]
  have hpos : 0 < Real.exp (-lam * totalNSEs) := Real.exp_pos _
  have hlt1 : Real.exp (-lam * totalNSEs) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- As the total evaluation count tends to `∞`, the optimality probability tends to `1`. -/
theorem tendsto_optProbability_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (optProbability lam) atTop (nhds 1) := by
  have hneg : Tendsto (fun x : ℝ ↦ -lam * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-lam * x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsub : Tendsto (fun x : ℝ ↦ (1 : ℝ) - Real.exp (-lam * x)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hfun : optProbability lam = fun x : ℝ ↦ (1 : ℝ) - Real.exp (-lam * x) := rfl
  rw [hfun]
  simpa only [sub_zero] using hsub

/-! ### 2. Properties of the Fitted `sokol_skew` Rate and Stopping Limit -/

/-- The fitted exponential parameter `sokolLambda L` is strictly positive for every `L`. -/
theorem sokolLambda_pos (L : ℕ) : 0 < sokolLambda L := by
  rw [sokolLambda]
  positivity

/-- The fitted rate `sokolLambda` decays geometrically by factor `0.8617` per unit length. -/
theorem sokolLambda_succ (L : ℕ) :
    sokolLambda (L + 1) = (8617 / 10000 : ℝ) * sokolLambda L := by
  rw [sokolLambda, sokolLambda, pow_succ]
  ring

/-- The fitted rate `sokolLambda` is strictly decreasing in sequence length `L`. -/
theorem sokolLambda_strictAnti : StrictAnti sokolLambda := by
  refine strictAnti_nat_of_succ_lt fun L ↦ ?_
  rw [sokolLambda_succ]
  have hpos := sokolLambda_pos L
  linarith

/-- The 99%-probability stopping limit `sokolStoppingLimit L` is strictly positive for all `L`. -/
theorem sokolStoppingLimit_pos (L : ℕ) : 0 < sokolStoppingLimit L :=
  stoppingLimit_pos (sokolLambda_pos L) (by norm_num) (by norm_num) (by norm_num)

/-- Running `100` independent runs each up to `sokolStoppingLimit L` yields exact modeled
optimality probability `99%` (`99 / 100`). -/
theorem optProbability_sokolStoppingLimit (L : ℕ) :
    optProbability (sokolLambda L) (∑ _ : Fin 100, sokolStoppingLimit L) = 99 / 100 :=
  optProbability_sum_stoppingLimit (sokolLambda_pos L) (by norm_num) (by norm_num)

/-- The required stopping budget `sokolStoppingLimit L` grows geometrically by factor
`10000 / 8617` per unit increase in `L`. -/
theorem sokolStoppingLimit_succ (L : ℕ) :
    sokolStoppingLimit (L + 1) = (10000 / 8617 : ℝ) * sokolStoppingLimit L := by
  rw [sokolStoppingLimit, sokolStoppingLimit, stoppingLimit, stoppingLimit, sokolLambda_succ]
  have hlam : sokolLambda L ≠ 0 := ne_of_gt (sokolLambda_pos L)
  field_simp [hlam]

/-- The required stopping budget `sokolStoppingLimit` is strictly increasing in sequence length. -/
theorem sokolStoppingLimit_strictMono : StrictMono sokolStoppingLimit := by
  refine strictMono_nat_of_lt_succ fun L ↦ ?_
  rw [sokolStoppingLimit_succ]
  have hpos := sokolStoppingLimit_pos L
  linarith

end Papers.arxiv_2210_15962
