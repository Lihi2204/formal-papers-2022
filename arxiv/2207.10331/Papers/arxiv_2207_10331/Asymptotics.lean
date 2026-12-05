module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugnė Čižikovienė and Viktor Skorniakov,
   "On the Optimal Pairwise Group Testing Algorithm", arXiv:2207.10331,
   https://arxiv.org/abs/2207.10331, DOI: https://doi.org/10.1214/24-BJPS603. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import Papers.arxiv_2207_10331.ExplicitFormula
public import Papers.arxiv_2207_10331.MomentGenerating

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic Laws of the Pairwise Testing Algorithm Cost Process

This module formalizes the asymptotic limit laws for the random test count
`Papers.arxiv_2207_10331.ptaCost X n` (`T_n`) of the Pairwise Testing Algorithm (PTA) in
Ugnė Čižikovienė and Viktor Skorniakov, *On the Optimal Pairwise Group Testing Algorithm*
(`arXiv:2207.10331v1`), on canonical Mathlib/`TauCeti`/`PaperLib` carriers
(`MeasureTheory.eLpNorm`, `ProbabilityTheory.cgf`, `ProbabilityTheory.mgf`,
`ProbabilityTheory.gartnerEllisRate`, `TauCeti.Probability.IsGoodRateFunction`,
`TauCeti.Probability.HasLDP`, `MeasureTheory.TendstoInDistribution`,
`ProbabilityTheory.gaussianReal`, `Measure.infinitePi`):

1. **Asymptotic mean, variance, limiting CGF, and rate function**:
   `Papers.arxiv_2207_10331.ptaAsymptoticMean`,
   `Papers.arxiv_2207_10331.ptaAsymptoticVar`, `Papers.arxiv_2207_10331.ptaLogAlpha0`,
   exact first and second derivatives of `ptaLogAlpha0` at `0`, global differentiability on `ℝ`,
   and the Legendre–Fenchel rate function `Papers.arxiv_2207_10331.ptaRateFunction` with
   goodness (`isGoodRateFunction_ptaRateFunction`), convexity of `ptaLogAlpha0`, and unique-zero
   characterization (`ptaRateFunction_eq_zero_iff`).
2. **Canonical infinite Bernoulli sequence**:
   `Papers.arxiv_2207_10331.ptaBernoulliSeqMeasure` and
   `Papers.arxiv_2207_10331.ptaBernoulliSeqVar` on `↥(Set.Ici (1 : ℕ)) → ℝ` via
   `Measure.infinitePi`.
3. **Laws of large numbers, large deviation principle, and central limit theorem**:
   `L²`-LLN (`tendsto_integral_sq_ptaCost_div`, `tendsto_eLpNorm_ptaCost_div`), scaled CGF
   convergence (`tendsto_scaled_cgf_ptaCost`), full Gärtner–Ellis LDP (`hasLDP_ptaCost_div`,
   `ptaCost_div_ldp_closed_upper`, `ptaCost_div_ldp_open_lower`), Borel–Cantelli tail summability
   and a.s.-LLN (`summable_probReal_abs_ptaCost_div_sub_gt`, `ae_tendsto_ptaCost_div`),
   standardized MGF convergence and Gaussian CLT (`tendsto_mgf_ptaCost_standardized`,
   `tendstoInDistribution_ptaCost_clt`), and the combined asymptotic bundle
   `Papers.arxiv_2207_10331.ptaCost_asymptotic_results`.
4. **Intended-domain joint non-vacuity benchmark**:
   `Papers.arxiv_2207_10331.pta_intended_domain_joint_witness_one_third` simultaneously verifying
   at `p = 1 / 3 ∈ ((2 - √2) / 2, (3 - √5) / 2)` on the infinite Bernoulli product space that
   Yao–Hwang unique optimality, the explicit matrix-product formula (`n ≥ 4`), the exact MGF
   (`n ≥ 3`), exact mean and variance, and all asymptotic laws hold concurrently.

## Main declarations

- `Papers.arxiv_2207_10331.ptaAsymptoticMean`, `Papers.arxiv_2207_10331.ptaAsymptoticMean_def`,
  `Papers.arxiv_2207_10331.ptaAsymptoticMean_pos`,
  `Papers.arxiv_2207_10331.ptaAsymptoticMean_one_third`
- `Papers.arxiv_2207_10331.ptaAsymptoticVar`, `Papers.arxiv_2207_10331.ptaAsymptoticVar_def`,
  `Papers.arxiv_2207_10331.ptaAsymptoticVar_pos`,
  `Papers.arxiv_2207_10331.ptaAsymptoticVar_nonneg`,
  `Papers.arxiv_2207_10331.ptaAsymptoticVar_one_third`
- `Papers.arxiv_2207_10331.ptaLogAlpha0`, `Papers.arxiv_2207_10331.ptaLogAlpha0_def`,
  `Papers.arxiv_2207_10331.ptaLogAlpha0_zero`,
  `Papers.arxiv_2207_10331.differentiable_ptaLogAlpha0`,
  `Papers.arxiv_2207_10331.hasDerivAt_ptaLogAlpha0_zero`,
  `Papers.arxiv_2207_10331.hasDerivAt_deriv_ptaLogAlpha0_zero`
- `Papers.arxiv_2207_10331.ptaRateFunction`, `Papers.arxiv_2207_10331.ptaRateFunction_def`,
  `Papers.arxiv_2207_10331.le_ptaRateFunction`,
  `Papers.arxiv_2207_10331.ptaRateFunction_le_iff`,
  `Papers.arxiv_2207_10331.isGoodRateFunction_ptaRateFunction`,
  `Papers.arxiv_2207_10331.ptaRateFunction_eq_zero_iff`
- `Papers.arxiv_2207_10331.ptaBernoulliSeqMeasure`,
  `Papers.arxiv_2207_10331.ptaBernoulliSeqMeasure_def`,
  `Papers.arxiv_2207_10331.instIsProbabilityMeasurePtaBernoulliSeqMeasure`,
  `Papers.arxiv_2207_10331.isProbabilityMeasure_ptaBernoulliSeqMeasure`,
  `Papers.arxiv_2207_10331.ptaBernoulliSeqVar`,
  `Papers.arxiv_2207_10331.ptaBernoulliSeqVar_def`,
  `Papers.arxiv_2207_10331.hasLaw_ptaBernoulliSeqVar`,
  `Papers.arxiv_2207_10331.iIndepFun_ptaBernoulliSeqVar`
- `Papers.arxiv_2207_10331.tendsto_integral_sq_ptaCost_div`,
  `Papers.arxiv_2207_10331.tendsto_eLpNorm_ptaCost_div`,
  `Papers.arxiv_2207_10331.tendsto_scaled_cgf_ptaCost`,
  `Papers.arxiv_2207_10331.hasLDP_ptaCost_div`,
  `Papers.arxiv_2207_10331.ptaCost_div_ldp_closed_upper`,
  `Papers.arxiv_2207_10331.ptaCost_div_ldp_open_lower`,
  `Papers.arxiv_2207_10331.summable_probReal_abs_ptaCost_div_sub_gt`,
  `Papers.arxiv_2207_10331.ae_tendsto_ptaCost_div`,
  `Papers.arxiv_2207_10331.tendsto_mgf_ptaCost_standardized`,
  `Papers.arxiv_2207_10331.tendstoInDistribution_ptaCost_clt`,
  `Papers.arxiv_2207_10331.ptaCost_asymptotic_results`
- `Papers.arxiv_2207_10331.pta_intended_domain_joint_witness_one_third`

## Source correspondence (`main.tex`)

- Corollary 2.2 (`\label{c:asymptotic_results}`, lines 255--268) and Appendix proof
  (lines 514--645):
  - `L²`-LLN (lines 258, 563--575): `Papers.arxiv_2207_10331.tendsto_integral_sq_ptaCost_div`,
    `Papers.arxiv_2207_10331.tendsto_eLpNorm_ptaCost_div`.
  - Borel–Cantelli condition `\eqref{e:as_conv_cond}` and a.s.-LLN (lines 258, 576--617):
    `Papers.arxiv_2207_10331.summable_probReal_abs_ptaCost_div_sub_gt`,
    `Papers.arxiv_2207_10331.ae_tendsto_ptaCost_div`.
  - Gaussian CLT (lines 259, 619--636):
    `Papers.arxiv_2207_10331.tendsto_mgf_ptaCost_standardized`,
    `Papers.arxiv_2207_10331.tendstoInDistribution_ptaCost_clt`.
  - Large Deviation Principle (lines 260--267, 638--645):
    `Papers.arxiv_2207_10331.ptaLogAlpha0`, `Papers.arxiv_2207_10331.ptaRateFunction`,
    `Papers.arxiv_2207_10331.isGoodRateFunction_ptaRateFunction`,
    `Papers.arxiv_2207_10331.tendsto_scaled_cgf_ptaCost`,
    `Papers.arxiv_2207_10331.hasLDP_ptaCost_div`,
    `Papers.arxiv_2207_10331.ptaCost_div_ldp_closed_upper`,
    `Papers.arxiv_2207_10331.ptaCost_div_ldp_open_lower`.
  - Combined Corollary 2.2 statement: `Papers.arxiv_2207_10331.ptaCost_asymptotic_results`.

## Formalization Notes

None (the statement of Corollary `\ref{c:asymptotic_results}` holds verbatim; minor typos in the
appendix proof prose at lines 521, 611, and 636 do not affect the statement).
-/

@[expose] public section

namespace Papers.arxiv_2207_10331

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Asymptotic Mean, Asymptotic Variance, Limiting CGF, and Rate Function -/

section ConstantsAndCGF

/-- Asymptotic per-item expected test count `(2 - (1 - p) ^ 2) / (1 + (1 - p))` of the Pairwise
Testing Algorithm at defect probability `p`. -/
noncomputable def ptaAsymptoticMean (p : ℝ) : ℝ :=
  (2 - (1 - p) ^ 2) / (1 + (1 - p))

lemma ptaAsymptoticMean_def (p : ℝ) :
    ptaAsymptoticMean p = (2 - (1 - p) ^ 2) / (1 + (1 - p)) := rfl

/-- For every `p ∈ [0, 1]`, the asymptotic mean `ptaAsymptoticMean p` is strictly positive. -/
theorem ptaAsymptoticMean_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < ptaAsymptoticMean p := by
  rw [ptaAsymptoticMean_def]
  exact div_pos (by nlinarith) (by linarith)

/-- Exact evaluation `ptaAsymptoticMean (1 / 3) = 14 / 15`. -/
theorem ptaAsymptoticMean_one_third : ptaAsymptoticMean (1 / 3) = 14 / 15 := by
  rw [ptaAsymptoticMean_def]; norm_num

/-- Asymptotic per-item variance of the Pairwise Testing Algorithm test count at defect
probability `p`. -/
noncomputable def ptaAsymptoticVar (p : ℝ) : ℝ :=
  (1 - p) * (1 - (1 - p)) * ((1 - p) ^ 3 + 3 * (1 - p) ^ 2 + 5 * (1 - p) + 4) /
    ((1 - p) + 1) ^ 3

lemma ptaAsymptoticVar_def (p : ℝ) :
    ptaAsymptoticVar p =
      (1 - p) * (1 - (1 - p)) * ((1 - p) ^ 3 + 3 * (1 - p) ^ 2 + 5 * (1 - p) + 4) /
        ((1 - p) + 1) ^ 3 := rfl

/-- For every `p ∈ (0, 1)`, the asymptotic variance `ptaAsymptoticVar p` is strictly positive. -/
theorem ptaAsymptoticVar_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ptaAsymptoticVar p := by
  rw [ptaAsymptoticVar_def]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hp : 0 < 1 - (1 - p) := by linarith
  positivity

/-- For every `p ∈ [0, 1]`, the asymptotic variance `ptaAsymptoticVar p` is nonnegative. -/
theorem ptaAsymptoticVar_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ ptaAsymptoticVar p := by
  rw [ptaAsymptoticVar_def]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hp : 0 ≤ 1 - (1 - p) := by linarith
  positivity

/-- Exact evaluation `ptaAsymptoticVar (1 / 3) = 484 / 1125`. -/
theorem ptaAsymptoticVar_one_third : ptaAsymptoticVar (1 / 3) = 484 / 1125 := by
  rw [ptaAsymptoticVar_def]; norm_num

/-- Limiting scaled cumulant-generating function `l ↦ Real.log (ptaAlpha0 p l)` of the Pairwise
Testing Algorithm test count. -/
noncomputable def ptaLogAlpha0 (p l : ℝ) : ℝ :=
  Real.log (ptaAlpha0 p l)

lemma ptaLogAlpha0_def (p l : ℝ) : ptaLogAlpha0 p l = Real.log (ptaAlpha0 p l) := rfl

/-- At `l = 0`, `ptaLogAlpha0 p 0 = 0` whenever `p ≤ 1`. -/
theorem ptaLogAlpha0_zero {p : ℝ} (hp1 : p ≤ 1) : ptaLogAlpha0 p 0 = 0 := by
  rw [ptaLogAlpha0_def, ptaAlpha0_zero hp1, Real.log_one]

private noncomputable def ptaDiscDeriv (p l : ℝ) : ℝ :=
  4 * p ^ 2 * Real.exp (4 * l) + 4 * (1 - p) ^ 2 * Real.exp l +
    8 * (1 - p) * p * Real.exp (2 * l)

private noncomputable def ptaAlpha0Deriv (p l : ℝ) : ℝ :=
  p * Real.exp (2 * l) + ptaDiscDeriv p l / (4 * Real.sqrt (ptaDiscriminant p l))

private lemma hasDerivAt_exp_const_mul (c l : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * l)) l := by
  have h : HasDerivAt (fun t : ℝ ↦ c * t) c l := by
    have h' := (hasDerivAt_id l).const_mul c
    simpa only [id_eq, mul_one] using h'
  simpa only [mul_comm] using h.exp

private lemma hasDerivAt_ptaDiscriminant (p l : ℝ) :
    HasDerivAt (ptaDiscriminant p) (ptaDiscDeriv p l) l := by
  have heq : ptaDiscriminant p = fun t : ℝ ↦
      p ^ 2 * Real.exp (4 * t) + 4 * (1 - p) ^ 2 * Real.exp t +
        4 * (1 - p) * p * Real.exp (2 * t) := funext fun t ↦ by
    rw [ptaDiscriminant_def, show 2 * t = t + t by ring, Real.exp_add]; ring
  rw [heq]
  convert (((hasDerivAt_exp_const_mul 4 l).const_mul (p ^ 2)).add
    ((Real.hasDerivAt_exp l).const_mul (4 * (1 - p) ^ 2))).add
    ((hasDerivAt_exp_const_mul 2 l).const_mul (4 * (1 - p) * p)) using 1
  dsimp only [ptaDiscDeriv]; ring

private lemma hasDerivAt_ptaDiscDeriv_zero (p : ℝ) :
    HasDerivAt (ptaDiscDeriv p) (4 * (2 - (1 - p)) ^ 2) 0 := by
  change HasDerivAt (fun t ↦ 4 * p ^ 2 * Real.exp (4 * t) + 4 * (1 - p) ^ 2 * Real.exp t +
    8 * (1 - p) * p * Real.exp (2 * t)) _ 0
  convert (((hasDerivAt_exp_const_mul 4 0).const_mul (4 * p ^ 2)).add
    ((Real.hasDerivAt_exp 0).const_mul (4 * (1 - p) ^ 2))).add
    ((hasDerivAt_exp_const_mul 2 0).const_mul (8 * (1 - p) * p)) using 1
  simp only [mul_zero, Real.exp_zero]; ring

private lemma hasDerivAt_sqrt_ptaDiscriminant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (ptaDiscriminant p t))
      (ptaDiscDeriv p l / (2 * Real.sqrt (ptaDiscriminant p l))) l :=
  (hasDerivAt_ptaDiscriminant p l).sqrt (ptaDiscriminant_pos hp0 hp1 l).ne'

private lemma hasDerivAt_ptaAlpha0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    HasDerivAt (ptaAlpha0 p) (ptaAlpha0Deriv p l) l := by
  rw [show ptaAlpha0 p = fun t ↦ (p * Real.exp (2 * t) + Real.sqrt (ptaDiscriminant p t)) / 2 from
    funext fun t ↦ ptaAlpha0_def p t]
  convert (((hasDerivAt_exp_const_mul 2 l).const_mul p).add
    (hasDerivAt_sqrt_ptaDiscriminant hp0 hp1 l)).div_const 2 using 1
  dsimp only [ptaAlpha0Deriv]; ring

private lemma hasDerivAt_ptaLogAlpha0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    HasDerivAt (ptaLogAlpha0 p) (ptaAlpha0Deriv p l / ptaAlpha0 p l) l := by
  rw [show ptaLogAlpha0 p = fun t ↦ Real.log (ptaAlpha0 p t) from
    funext fun t ↦ ptaLogAlpha0_def p t]
  exact (hasDerivAt_ptaAlpha0 hp0 hp1 l).log (ptaAlpha0_pos hp0 hp1 l).ne'

/-- For every `p ∈ [0, 1]`, the limiting scaled CGF `ptaLogAlpha0 p` is differentiable everywhere
on `ℝ`. -/
theorem differentiable_ptaLogAlpha0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Differentiable ℝ (ptaLogAlpha0 p) := fun l ↦
  (hasDerivAt_ptaLogAlpha0 hp0 hp1 l).differentiableAt

/-- For every `p ∈ [0, 1]`, the derivative of `ptaLogAlpha0 p` at `0` equals
`ptaAsymptoticMean p`. -/
theorem hasDerivAt_ptaLogAlpha0_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasDerivAt (ptaLogAlpha0 p) (ptaAsymptoticMean p) 0 := by
  have hq : 0 < 1 + (1 - p) := by linarith
  convert hasDerivAt_ptaLogAlpha0 hp0 hp1 0 using 1
  rw [ptaAlpha0_zero hp1, div_one, ptaAsymptoticMean_def]
  dsimp only [ptaAlpha0Deriv, ptaDiscDeriv]
  rw [ptaDiscriminant_zero, Real.sqrt_sq hq.le]
  simp only [mul_zero, Real.exp_zero]; field_simp [hq.ne']; ring

/-- For every `p ∈ [0, 1]`, the second derivative of `ptaLogAlpha0 p` at `0` equals
`ptaAsymptoticVar p`. -/
theorem hasDerivAt_deriv_ptaLogAlpha0_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasDerivAt (deriv (ptaLogAlpha0 p)) (ptaAsymptoticVar p) 0 := by
  have hq : 0 < 1 + (1 - p) := by linarith
  rw [show deriv (ptaLogAlpha0 p) = fun t ↦ ptaAlpha0Deriv p t / ptaAlpha0 p t from
    funext fun t ↦ (hasDerivAt_ptaLogAlpha0 hp0 hp1 t).deriv]
  have hS0 : Real.sqrt (ptaDiscriminant p 0) = 1 + (1 - p) := by
    rw [ptaDiscriminant_zero, Real.sqrt_sq hq.le]
  have hD'0 : ptaDiscDeriv p 0 = 4 := by
    dsimp only [ptaDiscDeriv]; simp only [mul_zero, Real.exp_zero]; ring
  have hden0 : HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt (ptaDiscriminant p t))
      (8 / (1 + (1 - p))) 0 := by
    convert (hasDerivAt_sqrt_ptaDiscriminant hp0 hp1 0).const_mul 4 using 1
    rw [hD'0, hS0]; field_simp [hq.ne']; ring
  have hfrac0 : HasDerivAt (fun t : ℝ ↦ ptaDiscDeriv p t / (4 * Real.sqrt (ptaDiscriminant p t)))
      ((2 - (1 - p)) ^ 2 / (1 + (1 - p)) - 2 / (1 + (1 - p)) ^ 3) 0 := by
    have h4S_ne : 4 * Real.sqrt (ptaDiscriminant p 0) ≠ 0 := by rw [hS0]; positivity
    convert (hasDerivAt_ptaDiscDeriv_zero p).div hden0 h4S_ne using 1
    rw [hD'0, hS0]; field_simp [hq.ne']; ring
  have hα0'_deriv0 : HasDerivAt (ptaAlpha0Deriv p)
      (2 * p + (2 - (1 - p)) ^ 2 / (1 + (1 - p)) - 2 / (1 + (1 - p)) ^ 3) 0 := by
    change HasDerivAt (fun t ↦ p * Real.exp (2 * t) +
      ptaDiscDeriv p t / (4 * Real.sqrt (ptaDiscriminant p t))) _ 0
    convert ((hasDerivAt_exp_const_mul 2 0).const_mul p).add hfrac0 using 1
    simp only [mul_zero, Real.exp_zero]; ring
  have hα0'0 : ptaAlpha0Deriv p 0 = ptaAsymptoticMean p := by
    have h := (hasDerivAt_ptaLogAlpha0 hp0 hp1 0).unique (hasDerivAt_ptaLogAlpha0_zero hp0 hp1)
    rwa [ptaAlpha0_zero hp1, div_one] at h
  have hα0_deriv0 : HasDerivAt (ptaAlpha0 p) (ptaAsymptoticMean p) 0 :=
    hα0'0 ▸ hasDerivAt_ptaAlpha0 hp0 hp1 0
  convert hα0'_deriv0.div hα0_deriv0 (ptaAlpha0_pos hp0 hp1 0).ne' using 1
  rw [ptaAlpha0_zero hp1, hα0'0, ptaAsymptoticMean_def, ptaAsymptoticVar_def]
  have hq' : (1 - p) + 1 ≠ 0 := by linarith
  field_simp [hq.ne', hq']; ring

/-- Legendre–Fenchel large-deviation rate function `gartnerEllisRate (ptaLogAlpha0 p)` of the
normalized Pairwise Testing Algorithm test count. -/
noncomputable def ptaRateFunction (p x : ℝ) : ℝ≥0∞ :=
  gartnerEllisRate (ptaLogAlpha0 p) x

lemma ptaRateFunction_def (p x : ℝ) :
    ptaRateFunction p x = gartnerEllisRate (ptaLogAlpha0 p) x := rfl

/-- Pointwise Legendre–Fenchel lower bound for `ptaRateFunction`. -/
theorem le_ptaRateFunction (p t x : ℝ) :
    ENNReal.ofReal (t * x - ptaLogAlpha0 p t) ≤ ptaRateFunction p x :=
  le_gartnerEllisRate (ptaLogAlpha0 p) t x

/-- Characterization of upper bounds on `ptaRateFunction p x`. -/
theorem ptaRateFunction_le_iff {p x : ℝ} {α : ℝ≥0∞} :
    ptaRateFunction p x ≤ α ↔ ∀ t : ℝ, ENNReal.ofReal (t * x - ptaLogAlpha0 p t) ≤ α :=
  gartnerEllisRate_le_iff

/-- For every `p : ℝ`, `ptaRateFunction p` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_ptaRateFunction (p : ℝ) :
    IsGoodRateFunction (ptaRateFunction p) :=
  isGoodRateFunction_gartnerEllisRate (ptaLogAlpha0 p)

end ConstantsAndCGF

/-! ### Canonical Infinite Bernoulli Sequence -/

section CanonicalBernoulliSeq

/-- Canonical infinite product probability measure of mutually independent
`Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)` item status indicators indexed by `↥(Set.Ici (1 : ℕ))`. -/
noncomputable def ptaBernoulliSeqMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (↥(Set.Ici (1 : ℕ)) → ℝ) :=
  Measure.infinitePi (fun _ : ↥(Set.Ici (1 : ℕ)) ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩))

lemma ptaBernoulliSeqMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ptaBernoulliSeqMeasure p hp0 hp1 =
      Measure.infinitePi (fun _ : ↥(Set.Ici (1 : ℕ)) ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)) := rfl

/-- `ptaBernoulliSeqMeasure p hp0 hp1` is a probability measure. -/
instance instIsProbabilityMeasurePtaBernoulliSeqMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (ptaBernoulliSeqMeasure p hp0 hp1) := by
  rw [ptaBernoulliSeqMeasure_def]; infer_instance

/-- Named theorem form of `IsProbabilityMeasure (ptaBernoulliSeqMeasure p hp0 hp1)`. -/
theorem isProbabilityMeasure_ptaBernoulliSeqMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (ptaBernoulliSeqMeasure p hp0 hp1) := inferInstance

/-- Canonical `ℕ`-indexed item-status variable on `↥(Set.Ici (1 : ℕ)) → ℝ`, reading coordinate
`i` for `1 ≤ i` and returning `0` at index `0`. -/
def ptaBernoulliSeqVar (i : ℕ) (ω : ↥(Set.Ici (1 : ℕ)) → ℝ) : ℝ :=
  if hi : 1 ≤ i then ω ⟨i, hi⟩ else 0

lemma ptaBernoulliSeqVar_def (i : ℕ) (ω : ↥(Set.Ici (1 : ℕ)) → ℝ) :
    ptaBernoulliSeqVar i ω = if hi : 1 ≤ i then ω ⟨i, hi⟩ else 0 := rfl

@[simp, grind =] lemma ptaBernoulliSeqVar_of_one_le {i : ℕ} (hi : 1 ≤ i)
    (ω : ↥(Set.Ici (1 : ℕ)) → ℝ) : ptaBernoulliSeqVar i ω = ω ⟨i, hi⟩ := by
  simp [ptaBernoulliSeqVar_def, hi]

@[simp, grind =] lemma ptaBernoulliSeqVar_zero (ω : ↥(Set.Ici (1 : ℕ)) → ℝ) :
    ptaBernoulliSeqVar 0 ω = 0 := by
  simp [ptaBernoulliSeqVar_def]

/-- Each coordinate `ptaBernoulliSeqVar i` (`1 ≤ i`) has law `Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)`
under `ptaBernoulliSeqMeasure p hp0 hp1`. -/
theorem hasLaw_ptaBernoulliSeqVar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    HasLaw (ptaBernoulliSeqVar i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)
      (ptaBernoulliSeqMeasure p hp0 hp1) := by
  rw [ptaBernoulliSeqMeasure_def, show ptaBernoulliSeqVar i = Function.eval ⟨i, hi⟩ from
    funext fun ω ↦ ptaBernoulliSeqVar_of_one_le hi ω]
  exact (measurePreserving_eval_infinitePi
    (fun _ : ↥(Set.Ici (1 : ℕ)) ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)) ⟨i, hi⟩).hasLaw

/-- The item-status variables `ptaBernoulliSeqVar i` (`1 ≤ i`) are mutually independent under
`ptaBernoulliSeqMeasure p hp0 hp1`. -/
theorem iIndepFun_ptaBernoulliSeqVar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ ptaBernoulliSeqVar i.1)
      (ptaBernoulliSeqMeasure p hp0 hp1) := by
  rw [ptaBernoulliSeqMeasure_def,
    show (fun i : ↥(Set.Ici (1 : ℕ)) ↦ ptaBernoulliSeqVar i.1) = fun i ↦ Function.eval i from
      funext fun i ↦ funext fun ω ↦ ptaBernoulliSeqVar_of_one_le i.2 ω,
    iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  congr; funext i
  exact (measurePreserving_eval_infinitePi
    (fun _ : ↥(Set.Ici (1 : ℕ)) ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)) i).map_eq.symm

end CanonicalBernoulliSeq

/-! ### `L²` Law of Large Numbers -/

section L2LLN

private lemma aemeasurable_ptaCost_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : ℕ → Ω → ℝ}
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ ptaCost X n ω / (n : ℝ)) P :=
  (aemeasurable_ptaCost hp0 hp1 fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1).div_const _

private lemma integral_sq_div_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    ∫ ω, (Y ω / (n : ℝ) - μ) ^ 2 ∂P =
      (variance Y P + (∫ ω, Y ω ∂P - (n : ℝ) * μ) ^ 2) / (n : ℝ) ^ 2 := by
  set m : ℝ := ∫ ω, Y ω ∂P
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hY1 : Integrable Y P := hY.integrable one_le_two
  have hYm2 : Integrable (fun ω ↦ (Y ω - m) ^ 2) P := (hY.sub (memLp_const m)).integrable_sq
  have hYm1 : Integrable (fun ω ↦ 2 * (m - (n : ℝ) * μ) * (Y ω - m)) P :=
    (hY1.sub (integrable_const m)).const_mul _
  have hYm12 : Integrable (fun ω ↦ (Y ω - m) ^ 2 + 2 * (m - (n : ℝ) * μ) * (Y ω - m)) P :=
    hYm2.add hYm1
  have hrew : (fun ω ↦ (Y ω / (n : ℝ) - μ) ^ 2) =
      fun ω ↦ (((Y ω - m) ^ 2 + 2 * (m - (n : ℝ) * μ) * (Y ω - m)) +
        (m - (n : ℝ) * μ) ^ 2) / (n : ℝ) ^ 2 := funext fun ω ↦ by field_simp [hnR]; ring
  have hzero : ∫ ω, (Y ω - m) ∂P = 0 := by
    rw [integral_sub hY1 (integrable_const m), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  rw [hrew, integral_div, integral_add hYm12 (integrable_const _), integral_add hYm2 hYm1,
    integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← variance_eq_integral hY.aestronglyMeasurable.aemeasurable]

/-- Mean-square convergence (`L²` law of large numbers) of the normalized Pairwise Testing
Algorithm test count `ptaCost X n / n` to `ptaAsymptoticMean p`. -/
theorem tendsto_integral_sq_ptaCost_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) ^ 2 ∂P)
      atTop (𝓝 0) := by
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hr_lim : Tendsto (fun n : ℕ ↦ (-q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_neg, abs_of_pos hq0]; exact hq1)
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv_lim.pow 2
  let A : ℕ → ℝ := fun n ↦ ((1 - q) / (q + 1) ^ 3) *
    (q * (q ^ 3 + 3 * q ^ 2 + 5 * q + 4) + (-q) ^ n * (2 * q + 4) * (q ^ 2 + q - 1))
  let B : ℕ → ℝ := fun n ↦ ((1 - (-q) ^ n) / (q + 1) ^ 4) *
    (q * (5 * q ^ 2 + 3 * q - 7) + (-q) ^ n * (q ^ 2 + q - 1) ^ 2)
  let D : ℕ → ℝ := fun n ↦ ((q ^ 2 + q - 1) / (1 + q) ^ 2 * (1 - (-q) ^ n)) ^ 2
  have hA_lim : Tendsto A atTop
      (𝓝 (((1 - q) / (q + 1) ^ 3) * (q * (q ^ 3 + 3 * q ^ 2 + 5 * q + 4)))) := by
    simpa [A] using (((hr_lim.mul_const (2 * q + 4)).mul_const (q ^ 2 + q - 1)).const_add
      (q * (q ^ 3 + 3 * q ^ 2 + 5 * q + 4))).const_mul ((1 - q) / (q + 1) ^ 3)
  have hB_lim : Tendsto B atTop (𝓝 ((1 / (q + 1) ^ 4) * (q * (5 * q ^ 2 + 3 * q - 7)))) := by
    have hB1 : Tendsto (fun n : ℕ ↦ (1 - (-q) ^ n) / (q + 1) ^ 4) atTop
        (𝓝 (1 / (q + 1) ^ 4)) := by
      simpa using (hr_lim.const_sub 1).div_const ((q + 1) ^ 4)
    have hB2 : Tendsto (fun n : ℕ ↦ q * (5 * q ^ 2 + 3 * q - 7) +
        (-q) ^ n * (q ^ 2 + q - 1) ^ 2) atTop (𝓝 (q * (5 * q ^ 2 + 3 * q - 7))) := by
      simpa using (hr_lim.mul_const ((q ^ 2 + q - 1) ^ 2)).const_add (q * (5 * q ^ 2 + 3 * q - 7))
    exact hB1.mul hB2
  have hD_lim : Tendsto D atTop (𝓝 (((q ^ 2 + q - 1) / (1 + q) ^ 2) ^ 2)) := by
    have hD1 : Tendsto (fun n : ℕ ↦ (q ^ 2 + q - 1) / (1 + q) ^ 2 * (1 - (-q) ^ n)) atTop
        (𝓝 ((q ^ 2 + q - 1) / (1 + q) ^ 2)) := by
      simpa using (hr_lim.const_sub 1).const_mul ((q ^ 2 + q - 1) / (1 + q) ^ 2)
    exact hD1.pow 2
  have htot : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * A n + (((n : ℝ)) ^ 2)⁻¹ * (B n + D n))
      atTop (𝓝 0) := by
    simpa using (hinv_lim.mul hA_lim).add (hinv2_lim.mul (hB_lim.add hD_lim))
  refine htot.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  have hlaw_n : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P :=
    fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1
  have hind_n := iIndepFun_Icc_of_Ici hX_indep n
  rw [integral_sq_div_sub_eq (memLp_two_ptaCost hp0.le hp1.le hlaw_n) hn (ptaAsymptoticMean p),
    integral_ptaCost_eq hp0.le hp1.le hind_n hlaw_n,
    variance_ptaCost_eq hp0.le hp1.le hind_n hlaw_n, ptaAsymptoticMean_def]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  dsimp only [A, B, D, q]; field_simp [hnR]; ring

/-- `L²`-seminorm convergence (`eLpNorm ... 2 P → 0`) of the normalized Pairwise Testing
Algorithm test count `ptaCost X n / n` to `ptaAsymptoticMean p`. -/
theorem tendsto_eLpNorm_ptaCost_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) 2 P)
      atTop (𝓝 0) := by
  have hsq_ofReal : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (∫ ω, (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) ^ 2 ∂P))
      atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_integral_sq_ptaCost_div hp0 hp1 hX_indep hX_law)
  have hlim : Tendsto (fun n : ℕ ↦
      (ENNReal.ofReal (∫ ω, (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) ^ 2 ∂P)) ^
        (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq_ofReal
  refine hlim.congr fun n ↦ ?_
  have hlaw_n : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P :=
    fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1
  have hdiv : MemLp (fun ω ↦ ptaCost X n ω / (n : ℝ)) 2 P := by
    simpa only [div_eq_mul_inv] using (memLp_two_ptaCost hp0.le hp1.le hlaw_n).mul_const ((n : ℝ))⁻¹
  have hmem : MemLp (fun ω ↦ ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) 2 P :=
    hdiv.sub (memLp_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hmem.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (ae_of_all P fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end L2LLN

/-! ### Scaled CGF Convergence, Large Deviation Principle, and Unique Rate Zero -/

section ScaledCGFAndLDP

private noncomputable def ptaC1 (p l : ℝ) : ℝ :=
  (1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
    (1 - p) * (1 - (1 - p)) ^ 2 * Real.exp (2 * l) +
    (1 - p) * (1 - (1 - p) ^ 2) * Real.exp l + (1 - p) ^ 2

private noncomputable def ptaC2 (p l : ℝ) : ℝ :=
  (1 - p) * ((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
    (1 - p) * (1 - (1 - p)) * (2 - (1 - p)) * Real.exp (2 * l) +
    2 * (1 - p) ^ 2 * (1 - (1 - p)) * Real.exp l + (1 - p) ^ 3)

private noncomputable def ptaMgfRatio (p : ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  Real.exp (2 * l) / (ptaAlpha0 p l - ptaAlpha1 p l) *
    (ptaC1 p l / ptaAlpha0 p l ^ 2 * (1 - (ptaAlpha1 p l / ptaAlpha0 p l) ^ (n - 2)) +
      ptaC2 p l / ptaAlpha0 p l ^ 3 * (1 - (ptaAlpha1 p l / ptaAlpha0 p l) ^ (n - 3)))

private lemma ptaC1_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (l : ℝ) : 0 < ptaC1 p l := by
  dsimp only [ptaC1]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - (1 - p) := by linarith
  have h1q2 : 0 < 1 - (1 - p) ^ 2 := by nlinarith
  positivity

private lemma ptaC2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (l : ℝ) : 0 < ptaC2 p l := by
  dsimp only [ptaC2]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - (1 - p) := by linarith
  have h2q : 0 < 2 - (1 - p) := by linarith
  positivity

private lemma ptaC1_zero (p : ℝ) : ptaC1 p 0 = 1 := by
  dsimp only [ptaC1]; simp only [mul_zero, Real.exp_zero]; ring

private lemma ptaC2_zero (p : ℝ) : ptaC2 p 0 = 1 - p := by
  dsimp only [ptaC2]; simp only [mul_zero, Real.exp_zero]; ring

private lemma mgf_ptaCost_eq_alpha0_pow_mul_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) (l : ℝ) :
    mgf (ptaCost X n) P l = ptaAlpha0 p l ^ n * ptaMgfRatio p n l := by
  have hα0 : ptaAlpha0 p l ≠ 0 := (ptaAlpha0_pos hp0 hp1 l).ne'
  have hgap : ptaAlpha0 p l - ptaAlpha1 p l ≠ 0 := (ptaAlpha0_sub_ptaAlpha1_pos hp0 hp1 l).ne'
  have hpow : ∀ k : ℕ, k ≤ n →
      ptaAlpha0 p l ^ n / ptaAlpha0 p l ^ k *
        (1 - (ptaAlpha1 p l / ptaAlpha0 p l) ^ (n - k)) =
      ptaAlpha0 p l ^ (n - k) - ptaAlpha1 p l ^ (n - k) := fun k hkn ↦ by
    have hsplit : ptaAlpha0 p l ^ n = ptaAlpha0 p l ^ (n - k) * ptaAlpha0 p l ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero k hα0), div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero (n - k) hα0)]
  rw [mgf_ptaCost_eq hp0 hp1 hn hX_indep hX_law l, ptaKappa_def, ptaKappa_def]
  dsimp only [ptaMgfRatio, ptaC1, ptaC2]
  have h2 := hpow 2 (by omega)
  have h3 := hpow 3 hn
  calc
    Real.exp (2 * l) *
        (ptaC1 p l * ((ptaAlpha0 p l ^ (n - 2) - ptaAlpha1 p l ^ (n - 2)) /
            (ptaAlpha0 p l - ptaAlpha1 p l)) +
          ptaC2 p l * ((ptaAlpha0 p l ^ (n - 3) - ptaAlpha1 p l ^ (n - 3)) /
            (ptaAlpha0 p l - ptaAlpha1 p l)))
      = Real.exp (2 * l) / (ptaAlpha0 p l - ptaAlpha1 p l) *
          (ptaC1 p l * (ptaAlpha0 p l ^ (n - 2) - ptaAlpha1 p l ^ (n - 2)) +
            ptaC2 p l * (ptaAlpha0 p l ^ (n - 3) - ptaAlpha1 p l ^ (n - 3))) := by
          field_simp [hgap]
    _ = ptaAlpha0 p l ^ n * (Real.exp (2 * l) / (ptaAlpha0 p l - ptaAlpha1 p l) *
          (ptaC1 p l / ptaAlpha0 p l ^ 2 * (1 - (ptaAlpha1 p l / ptaAlpha0 p l) ^ (n - 2)) +
            ptaC2 p l / ptaAlpha0 p l ^ 3 *
              (1 - (ptaAlpha1 p l / ptaAlpha0 p l) ^ (n - 3)))) := by
          rw [← h2, ← h3]; ring

/-- Scaled cumulant-generating function convergence: for every `l : ℝ`,
`n⁻¹ * cgf (ptaCost X n) P l → ptaLogAlpha0 p l` as `n → ∞`. -/
theorem tendsto_scaled_cgf_ptaCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) (l : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * cgf (ptaCost X n) P l) atTop (𝓝 (ptaLogAlpha0 p l)) := by
  have hα0_pos : 0 < ptaAlpha0 p l := ptaAlpha0_pos hp0.le hp1.le l
  have hgap_pos : 0 < ptaAlpha0 p l - ptaAlpha1 p l := ptaAlpha0_sub_ptaAlpha1_pos hp0.le hp1.le l
  have hr_lt : |ptaAlpha1 p l / ptaAlpha0 p l| < 1 := by
    rw [abs_div, abs_of_pos hα0_pos, div_lt_one hα0_pos]
    exact abs_ptaAlpha1_lt_ptaAlpha0 hp0 hp1 l
  have hr_pow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_lt
  let K : ℝ := Real.exp (2 * l) / (ptaAlpha0 p l - ptaAlpha1 p l) *
    (ptaC1 p l / ptaAlpha0 p l ^ 2 + ptaC2 p l / ptaAlpha0 p l ^ 3)
  have hK_pos : 0 < K := by
    have hc1 := ptaC1_pos hp0 hp1 l; have hc2 := ptaC2_pos hp0 hp1 l
    have hexp := Real.exp_pos (2 * l); positivity
  have hratio_lim : Tendsto (fun n : ℕ ↦ ptaMgfRatio p n l) atTop (𝓝 K) := by
    have h1 := ((hr_pow.comp (tendsto_sub_atTop_nat 2)).const_sub 1).const_mul
      (ptaC1 p l / ptaAlpha0 p l ^ 2)
    have h2 := ((hr_pow.comp (tendsto_sub_atTop_nat 3)).const_sub 1).const_mul
      (ptaC2 p l / ptaAlpha0 p l ^ 3)
    simpa [ptaMgfRatio, K, Function.comp_def] using (h1.add h2).const_mul
      (Real.exp (2 * l) / (ptaAlpha0 p l - ptaAlpha1 p l))
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (ptaMgfRatio p n l)) atTop (𝓝 (Real.log K)) :=
    (Real.continuousAt_log hK_pos.ne').tendsto.comp hratio_lim
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦ ptaLogAlpha0 p l + ((n : ℝ))⁻¹ * Real.log (ptaMgfRatio p n l))
      atTop (𝓝 (ptaLogAlpha0 p l)) := by
    simpa using (hinv_lim.mul hlog_ratio).const_add (ptaLogAlpha0 p l)
  refine hsum.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ ?_)
  dsimp only
  have hlaw_n : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P :=
    fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1
  have hmgf_pos : 0 < mgf (ptaCost X n) P l :=
    mgf_pos (integrable_exp_mul_ptaCost hp0.le hp1.le hlaw_n l)
  have heq := mgf_ptaCost_eq_alpha0_pow_mul_ratio hp0.le hp1.le hn
    (iIndepFun_Icc_of_Ici hX_indep n) hlaw_n l
  have hratio_pos : 0 < ptaMgfRatio p n l :=
    pos_of_mul_pos_right (heq ▸ hmgf_pos) (pow_pos hα0_pos n).le
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [cgf, heq, Real.log_mul (pow_pos hα0_pos n).ne' hratio_pos.ne', Real.log_pow,
    ← ptaLogAlpha0_def, mul_add, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]

private lemma ptaCost_div_gartnerEllis_hyp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    (∀ n : ℕ, IsProbabilityMeasure (P.map (fun ω ↦ ptaCost X n ω / (n : ℝ)))) ∧
      (∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ≥0))⁻¹) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 0) ∧
      (∀ t : ℝ, ∀ᶠ n : ℕ in atTop,
        Integrable (fun x : ℝ ↦ Real.exp ((t / ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) * x))
          (P.map (fun ω ↦ ptaCost X n ω / (n : ℝ)))) ∧
      (∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          cgf id (P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) (t / ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
        atTop (𝓝 (ptaLogAlpha0 p t))) := by
  have hmeas := aemeasurable_ptaCost_div hp0.le hp1.le hX_law
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hmeas n)).mpr inferInstance
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ≥0))⁻¹ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hε_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have harg : ∀ (t : ℝ) {n : ℕ}, 1 ≤ n → ∀ ω : Ω,
      (t / ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) * (ptaCost X n ω / (n : ℝ)) = t * ptaCost X n ω := by
    intro t n hn ω; have hnR : (n : ℝ) ≠ 0 := by positivity
    simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]; field_simp [hnR]
  refine ⟨hprob, hε_pos, hε_tendsto, fun t ↦ (eventually_ge_atTop 1).mono fun n hn ↦ ?_,
    fun t ↦ (tendsto_scaled_cgf_ptaCost hp0 hp1 hX_indep hX_law t).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)⟩
  · rw [integrable_map_measure (by fun_prop) (hmeas n)]
    simpa only [Function.comp_def, harg t hn] using
      integrable_exp_mul_ptaCost hp0.le hp1.le (fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1) t
  · dsimp only; simp only [NNReal.coe_inv, NNReal.coe_natCast]
    congr 1; rw [cgf, cgf, mgf_id_map (hmeas n), mgf, mgf]
    congr 1
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hnR : (n : ℝ) ≠ 0 := by positivity
    simp only [div_inv_eq_mul]
    congr 1
    field_simp [hnR]

/-- Large Deviation Principle for the normalized Pairwise Testing Algorithm test count
`ptaCost X n / n` at speed `n⁻¹` with good rate function `ptaRateFunction p`. -/
theorem hasLDP_ptaCost_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) (ptaRateFunction p) := by
  obtain ⟨_, hε_pos, hε_tendsto, hint, hcgf⟩ := ptaCost_div_gartnerEllis_hyp hp0 hp1 hX_indep hX_law
  exact hasLDP_of_tendsto_cgf hε_pos hε_tendsto (differentiable_ptaLogAlpha0 hp0.le hp1.le)
    hint hcgf

/-- Closed-set large deviation upper bound for `ptaCost X n / n`. -/
theorem ptaCost_div_ldp_closed_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P)
    {C : Set ℝ} (hC : IsClosed C) :
    limsup (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ptaCost X n ω / (n : ℝ) ∈ C})) atTop ≤
      -(↑(sInf (ptaRateFunction p '' C)) : EReal) := by
  have hub := (hasLDP_iff_sInf_image.mp (hasLDP_ptaCost_div hp0 hp1 hX_indep hX_law)).2.2 C hC
  have hmeas := aemeasurable_ptaCost_div hp0.le hp1.le hX_law
  have heq : (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ptaCost X n ω / (n : ℝ) ∈ C})) =
      fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log ((P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) C) := funext fun n ↦ by
    rw [Measure.map_apply_of_aemeasurable (hmeas n) hC.measurableSet]; rfl
  rw [heq]; exact hub

/-- Open-set large deviation lower bound for `ptaCost X n / n`. -/
theorem ptaCost_div_ldp_open_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P)
    {O : Set ℝ} (hO : IsOpen O) :
    -(↑(sInf (ptaRateFunction p '' O)) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ptaCost X n ω / (n : ℝ) ∈ O})) atTop := by
  have hlb := (hasLDP_iff_sInf_image.mp (hasLDP_ptaCost_div hp0 hp1 hX_indep hX_law)).2.1 O hO
  have hmeas := aemeasurable_ptaCost_div hp0.le hp1.le hX_law
  have heq : (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ptaCost X n ω / (n : ℝ) ∈ O})) =
      fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log ((P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) O) := funext fun n ↦ by
    rw [Measure.map_apply_of_aemeasurable (hmeas n) hO.measurableSet]; rfl
  rw [heq]; exact hlb

private lemma convexOn_ptaLogAlpha0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ConvexOn ℝ univ (ptaLogAlpha0 p) := by
  obtain ⟨_, hε_pos, _, hint, hcgf⟩ := ptaCost_div_gartnerEllis_hyp hp0 hp1
    (iIndepFun_ptaBernoulliSeqVar p hp0.le hp1.le)
    (fun _ hi ↦ hasLaw_ptaBernoulliSeqVar p hp0.le hp1.le hi)
  exact convexOn_of_tendsto_cgf hε_pos hint hcgf

/-- For every `p ∈ (0, 1)`, `ptaRateFunction p x = 0` if and only if `x = ptaAsymptoticMean p`. -/
theorem ptaRateFunction_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    ptaRateFunction p x = 0 ↔ x = ptaAsymptoticMean p := by
  constructor
  · intro hx; by_contra hne
    let h : ℝ → ℝ := fun t ↦ t * x - ptaLogAlpha0 p t
    have h0 : h 0 = 0 := by simp [h, ptaLogAlpha0_zero hp1.le]
    have hd : HasDerivAt h (x - ptaAsymptoticMean p) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * x) x 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const x
      exact hlin.sub (hasDerivAt_ptaLogAlpha0_zero hp0.le hp1.le)
    have hpos_ex : ∃ t : ℝ, 0 < h t := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
      · obtain ⟨r, hr, hr_spec⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp (hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hneg)))
        have ht_neg : -(r / 2) < 0 := neg_lt_zero.mpr (half_pos hr)
        have hslope := hr_spec (y := -(r / 2))
          (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
          ht_neg
        rw [smul_eq_mul, zero_add, h0, sub_zero] at hslope
        exact ⟨-(r / 2), by nlinarith [inv_lt_zero.mpr ht_neg]⟩
      · obtain ⟨r, hr, hr_spec⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp (hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)))
        have ht_pos : 0 < r / 2 := half_pos hr
        have hslope := hr_spec (y := r / 2)
          (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hr) ht_pos
        rw [smul_eq_mul, zero_add, h0, sub_zero] at hslope
        exact ⟨r / 2, by nlinarith [inv_pos.mpr ht_pos]⟩
    obtain ⟨t, ht⟩ := hpos_ex
    exact ((ENNReal.ofReal_pos.mpr ht).trans_le (le_ptaRateFunction p t x)).ne' hx
  · rintro rfl
    rw [ptaRateFunction_def, ← (hasDerivAt_ptaLogAlpha0_zero hp0.le hp1.le).deriv]
    exact gartnerEllisRate_deriv_zero_eq_zero (convexOn_ptaLogAlpha0 hp0 hp1)
      (ptaLogAlpha0_zero hp1.le) (differentiable_ptaLogAlpha0 hp0.le hp1.le 0)

end ScaledCGFAndLDP

/-! ### Borel–Cantelli Tail Summability and Almost-Sure Law of Large Numbers -/

section AlmostSureLLN

private lemma hasLDP_ptaCost_div_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    let Y : ℕ → Ω → ℝ := fun k ↦
      (aemeasurable_ptaCost_div hp0.le hp1.le hX_law (k + 1)).mk
        (fun ω ↦ ptaCost X (k + 1) ω / ((k + 1 : ℕ) : ℝ))
    (∀ k : ℕ, Measurable (Y k)) ∧
      (∀ k : ℕ, (fun ω ↦ ptaCost X (k + 1) ω / ((k + 1 : ℕ) : ℝ)) =ᵐ[P] Y k) ∧
      HasLDP atTop (fun k : ℕ ↦ ((k + 1 : ℝ≥0))⁻¹) (fun k ↦ P.map (Y k)) (ptaRateFunction p) := by
  intro Y
  have hmeas := aemeasurable_ptaCost_div hp0.le hp1.le hX_law
  have hY_ae : ∀ k : ℕ, (fun ω ↦ ptaCost X (k + 1) ω / ((k + 1 : ℕ) : ℝ)) =ᵐ[P] Y k :=
    fun k ↦ (hmeas (k + 1)).ae_eq_mk
  have hldp := hasLDP_ptaCost_div hp0 hp1 hX_indep hX_law
  have hmap_eq : ∀ k : ℕ, P.map (Y k) = P.map (fun ω ↦ ptaCost X (k + 1) ω / ((k + 1 : ℕ) : ℝ)) :=
    fun k ↦ (Measure.map_congr (hY_ae k)).symm
  have hfn : ∀ S : Set ℝ,
      (fun k : ℕ ↦ ((((k + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (P.map (Y k) S) : ℕ → EReal) =
        (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (P.map (fun ω ↦ ptaCost X n ω / (n : ℝ)) S) : ℕ → EReal) ∘ (· + 1) := by
    intro S; funext k; simp [hmap_eq]
  refine ⟨fun k ↦ (hmeas (k + 1)).measurable_mk, hY_ae, hldp.lowerSemicontinuous,
    fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [hfn G, Filter.liminf_comp, Filter.map_add_atTop_eq_nat 1]
    exact hldp.lower_bound G hG
  · rw [hfn F, Filter.limsup_comp, Filter.map_add_atTop_eq_nat 1]
    exact hldp.upper_bound F hF

/-- Borel–Cantelli exponential tail summability for deviations of `ptaCost X n / n` from
`ptaAsymptoticMean p`. -/
theorem summable_probReal_abs_ptaCost_div_sub_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦
      P.real {ω | ε < |ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p|}) := by
  obtain ⟨hY_meas, hY_ae, hY_ldp⟩ := hasLDP_ptaCost_div_shift hp0 hp1 hX_indep hX_law
  have hc := sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_ptaRateFunction p)
    (ptaRateFunction_eq_zero_iff hp0 hp1) hε
  have hsum_Y := summable_measureReal_dist_ge_of_hasLDP hY_meas hY_ldp hc
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hsum_Y
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hY_ae k] with ω hω hlt
  change ε ≤ dist _ (ptaAsymptoticMean p)
  rw [Real.dist_eq, ← hω]
  exact hlt.le

/-- Almost-sure law of large numbers: `ptaCost X n ω / n → ptaAsymptoticMean p` almost surely as
`n → ∞`. -/
theorem ae_tendsto_ptaCost_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ptaCost X n ω / (n : ℝ)) atTop (𝓝 (ptaAsymptoticMean p)) := by
  obtain ⟨hY_meas, hY_ae, hY_ldp⟩ := hasLDP_ptaCost_div_shift hp0 hp1 hX_indep hX_law
  have hY_tend := ae_tendsto_of_hasLDP_of_unique_zero hY_meas hY_ldp
    (isGoodRateFunction_ptaRateFunction p) (ptaRateFunction_eq_zero_iff hp0 hp1)
  filter_upwards [hY_tend, ae_all_iff.mpr hY_ae] with ω hω heq
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [heq] using hω)

end AlmostSureLLN

/-! ### Standardized MGF Convergence, Gaussian CLT, and Combined Asymptotic Bundle -/

section CentralLimitTheorem

private lemma tendsto_div_sq_zero_of_hasDerivAt_zero {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 = 0) (hg'0 : deriv g 0 = 0) (hg''0 : HasDerivAt (deriv g) 0 0) :
    Tendsto (fun u : ℝ ↦ g u / u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg''0.tendsto_slope_zero ε hε
  refine ⟨δ, hδ, fun u hu_ne hu_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu_dist ⊢
  have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
  have hmvt : ∃ c : ℝ, 0 < |c| ∧ |c| < |u| ∧ deriv g c = g u / u := by
    rcases lt_or_gt_of_ne hu_ne with hu_lt | hu_gt
    · obtain ⟨c, hc, hslope_c⟩ := exists_deriv_eq_slope g hu_lt
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
      refine ⟨c, abs_pos.mpr hc.2.ne, ?_, ?_⟩
      · rw [abs_of_neg hc.2, abs_of_neg hu_lt]; linarith [hc.1]
      · rw [hslope_c, hg0, zero_sub, zero_sub, neg_div_neg_eq]
    · obtain ⟨c, hc, hslope_c⟩ := exists_deriv_eq_slope g hu_gt
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
      refine ⟨c, abs_pos.mpr hc.1.ne', ?_, ?_⟩
      · rw [abs_of_pos hc.1, abs_of_pos hu_gt]; exact hc.2
      · rw [hslope_c, hg0, sub_zero, sub_zero]
  obtain ⟨c, hc_pos, hc_lt, hc_eq⟩ := hmvt
  have hc_bound := hδ_spec (abs_pos.mp hc_pos)
    (by rw [Real.dist_eq, sub_zero]; exact hc_lt.trans hu_dist)
  rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add, hg'0, sub_zero, abs_mul, abs_inv] at hc_bound
  have hderiv_lt : |deriv g c| < ε * |c| := by rwa [inv_mul_lt_iff₀ hc_pos, mul_comm] at hc_bound
  calc |g u / u ^ 2| = |g u / u| / |u| := by rw [sq, ← div_div, abs_div]
    _ = |deriv g c| / |u| := by rw [hc_eq]
    _ < (ε * |c|) / |u| := div_lt_div_of_pos_right hderiv_lt hu_pos
    _ < (ε * |u|) / |u| := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc_lt hε) hu_pos
    _ = ε := mul_div_cancel_right₀ ε hu_pos.ne'

private lemma continuous_ptaDiscriminant (p : ℝ) : Continuous (ptaDiscriminant p) := by
  rw [show ptaDiscriminant p = fun l ↦ p ^ 2 * Real.exp (4 * l) +
      4 * (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) from
    funext fun l ↦ ptaDiscriminant_def p l]
  fun_prop

private lemma tendsto_ptaMgfRatio_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ptaMgfRatio p n (t / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq_pos : 0 < 1 + q := by linarith
  let l : ℕ → ℝ := fun n ↦ t / Real.sqrt (n : ℝ)
  have hl_zero : Tendsto l atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [l, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hsqrt).const_mul t
  have hD_cont := continuous_ptaDiscriminant p
  have hα0_cont : Continuous (ptaAlpha0 p) := by
    rw [show ptaAlpha0 p = fun u ↦ (p * Real.exp (2 * u) + Real.sqrt (ptaDiscriminant p u)) / 2
      from funext fun u ↦ ptaAlpha0_def p u]; fun_prop
  have hα1_cont : Continuous (ptaAlpha1 p) := by
    rw [show ptaAlpha1 p = fun u ↦ (p * Real.exp (2 * u) - Real.sqrt (ptaDiscriminant p u)) / 2
      from funext fun u ↦ ptaAlpha1_def p u]; fun_prop
  have hα0_lim : Tendsto (fun n : ℕ ↦ ptaAlpha0 p (l n)) atTop (𝓝 1) := by
    simpa [ptaAlpha0_zero hp1.le, Function.comp_def] using (hα0_cont.tendsto 0).comp hl_zero
  have hα1_lim : Tendsto (fun n : ℕ ↦ ptaAlpha1 p (l n)) atTop (𝓝 (-q)) := by
    simpa [ptaAlpha1_zero hp1.le, q, Function.comp_def] using (hα1_cont.tendsto 0).comp hl_zero
  have hr_lim : Tendsto (fun n : ℕ ↦ ptaAlpha1 p (l n) / ptaAlpha0 p (l n)) atTop (𝓝 (-q)) := by
    simpa [Pi.div_def] using hα1_lim.div hα0_lim one_ne_zero
  let ρ : ℝ := (1 + q) / 2
  have hr_abs_ev : ∀ᶠ n : ℕ in atTop, |ptaAlpha1 p (l n) / ptaAlpha0 p (l n)| ≤ ρ := by
    have habs : Tendsto (fun n : ℕ ↦ |ptaAlpha1 p (l n) / ptaAlpha0 p (l n)|) atTop (𝓝 q) := by
      simpa [abs_neg, abs_of_pos hq0] using hr_lim.abs
    exact (habs.eventually (gt_mem_nhds (by dsimp only [ρ, q]; linarith : q < ρ))).mono
      fun _ h ↦ h.le
  have hr_pow_sub : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (ptaAlpha1 p (l n) / ptaAlpha0 p (l n)) ^ (n - k)) atTop (𝓝 0) :=
    fun k ↦ squeeze_zero_norm' (hr_abs_ev.mono fun n hn ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hn (n - k))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp only [ρ]; linarith)
        (by dsimp only [ρ, q]; linarith)).comp (tendsto_sub_atTop_nat k))
  have hc1_lim : Tendsto (fun n : ℕ ↦ ptaC1 p (l n)) atTop (𝓝 1) := by
    have hcont : Continuous (ptaC1 p) := by
      change Continuous fun u ↦ (1 - (1 - p)) ^ 2 * Real.exp (3 * u) +
        (1 - p) * (1 - (1 - p)) ^ 2 * Real.exp (2 * u) +
        (1 - p) * (1 - (1 - p) ^ 2) * Real.exp u + (1 - p) ^ 2
      fun_prop
    simpa [ptaC1_zero, Function.comp_def] using (hcont.tendsto 0).comp hl_zero
  have hc2_lim : Tendsto (fun n : ℕ ↦ ptaC2 p (l n)) atTop (𝓝 q) := by
    have hcont : Continuous (ptaC2 p) := by
      change Continuous fun u ↦ (1 - p) * ((1 - (1 - p)) ^ 2 * Real.exp (3 * u) +
        (1 - p) * (1 - (1 - p)) * (2 - (1 - p)) * Real.exp (2 * u) +
        2 * (1 - p) ^ 2 * (1 - (1 - p)) * Real.exp u + (1 - p) ^ 3)
      fun_prop
    simpa [ptaC2_zero, q, Function.comp_def] using (hcont.tendsto 0).comp hl_zero
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (2 * l n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (by simpa using hl_zero.const_mul 2)
  have hpref : Tendsto (fun n : ℕ ↦ Real.exp (2 * l n) / (ptaAlpha0 p (l n) - ptaAlpha1 p (l n)))
      atTop (𝓝 (1 / (1 + q))) :=
    hexp_lim.div (by simpa [sub_neg_eq_add] using hα0_lim.sub hα1_lim) hq_pos.ne'
  have hterm1 : Tendsto (fun n : ℕ ↦ ptaC1 p (l n) / ptaAlpha0 p (l n) ^ 2 *
      (1 - (ptaAlpha1 p (l n) / ptaAlpha0 p (l n)) ^ (n - 2))) atTop (𝓝 1) := by
    simpa using (hc1_lim.div (hα0_lim.pow 2) (by norm_num)).mul ((hr_pow_sub 2).const_sub 1)
  have hterm2 : Tendsto (fun n : ℕ ↦ ptaC2 p (l n) / ptaAlpha0 p (l n) ^ 3 *
      (1 - (ptaAlpha1 p (l n) / ptaAlpha0 p (l n)) ^ (n - 3))) atTop (𝓝 q) := by
    simpa using (hc2_lim.div (hα0_lim.pow 3) (by norm_num)).mul ((hr_pow_sub 3).const_sub 1)
  simpa [ptaMgfRatio, l, inv_mul_cancel₀ hq_pos.ne'] using hpref.mul (hterm1.add hterm2)

private lemma tendsto_exp_ptaLogAlpha0_quad {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * ptaLogAlpha0 p (t / Real.sqrt (n : ℝ)) -
        t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p))
      atTop (𝓝 (Real.exp (ptaAsymptoticVar p * t ^ 2 / 2))) := by
  refine (Real.continuous_exp.tendsto _).comp ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ptaLogAlpha0_zero hp1]
  · let g : ℝ → ℝ := fun u ↦
      ptaLogAlpha0 p u - u * ptaAsymptoticMean p - ptaAsymptoticVar p * u ^ 2 / 2
    have hg_diff : Differentiable ℝ g :=
      ((differentiable_ptaLogAlpha0 hp0 hp1).sub (differentiable_id.mul_const _)).sub
        (((differentiable_id.pow 2).const_mul _).div_const 2)
    have hg0 : g 0 = 0 := by simp [g, ptaLogAlpha0_zero hp1]
    have hg_deriv : deriv g = fun u ↦
        deriv (ptaLogAlpha0 p) u - ptaAsymptoticMean p - ptaAsymptoticVar p * u := funext fun u ↦ by
      have hd1 := ((differentiable_ptaLogAlpha0 hp0 hp1 u).hasDerivAt).sub
        (by simpa using (hasDerivAt_id u).mul_const (ptaAsymptoticMean p))
      have hd2 : HasDerivAt (fun v : ℝ ↦ ptaAsymptoticVar p * v ^ 2 / 2)
          (ptaAsymptoticVar p * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (ptaAsymptoticVar p)).div_const 2 using 1; ring
      exact (hd1.sub hd2).deriv
    have hg'0 : deriv g 0 = 0 := by
      rw [hg_deriv]; dsimp only
      rw [(hasDerivAt_ptaLogAlpha0_zero hp0 hp1).deriv]; ring
    have hg''0 : HasDerivAt (deriv g) 0 0 := by
      rw [hg_deriv]
      have h1 : HasDerivAt (fun u : ℝ ↦ deriv (ptaLogAlpha0 p) u - ptaAsymptoticMean p)
          (ptaAsymptoticVar p) 0 :=
        (hasDerivAt_deriv_ptaLogAlpha0_zero hp0 hp1).sub_const (ptaAsymptoticMean p)
      have h2 : HasDerivAt (fun u : ℝ ↦ ptaAsymptoticVar p * u) (ptaAsymptoticVar p) 0 := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (ptaAsymptoticVar p)
      have hsub := HasDerivAt.fun_sub h1 h2
      simpa only [sub_self] using hsub
    have hrem := tendsto_div_sq_zero_of_hasDerivAt_zero hg_diff hg0 hg'0 hg''0
    have hl_nhds : Tendsto (fun n : ℕ ↦ t / Real.sqrt (n : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, (eventually_ge_atTop 1).mono fun n hn ↦
        div_ne_zero ht (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'⟩
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hsqrt).const_mul t
    have hlim : Tendsto (fun n : ℕ ↦ ptaAsymptoticVar p * t ^ 2 / 2 +
        t ^ 2 * (g (t / Real.sqrt (n : ℝ)) / (t / Real.sqrt (n : ℝ)) ^ 2))
        atTop (𝓝 (ptaAsymptoticVar p * t ^ 2 / 2)) := by
      simpa [Function.comp_def] using
        ((hrem.comp hl_nhds).const_mul (t ^ 2)).const_add (ptaAsymptoticVar p * t ^ 2 / 2)
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only [g]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hmul : (n : ℝ) * (t / Real.sqrt (n : ℝ)) = t * Real.sqrt (n : ℝ) := by
      rw [← mul_div_assoc, div_eq_iff hsq_ne, mul_assoc, ← sq, hsq, mul_comm]
    rw [div_pow, hsq, div_div_eq_mul_div]
    calc ptaAsymptoticVar p * t ^ 2 / 2 +
          t ^ 2 * ((ptaLogAlpha0 p (t / Real.sqrt (n : ℝ)) -
            t / Real.sqrt (n : ℝ) * ptaAsymptoticMean p -
            ptaAsymptoticVar p * (t ^ 2 / (n : ℝ)) / 2) * (n : ℝ) / t ^ 2)
        = ptaAsymptoticVar p * t ^ 2 / 2 +
            (ptaLogAlpha0 p (t / Real.sqrt (n : ℝ)) -
              t / Real.sqrt (n : ℝ) * ptaAsymptoticMean p -
              ptaAsymptoticVar p * (t ^ 2 / (n : ℝ)) / 2) * (n : ℝ) := by
          rw [mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
      _ = (n : ℝ) * ptaLogAlpha0 p (t / Real.sqrt (n : ℝ)) -
            (n : ℝ) * (t / Real.sqrt (n : ℝ)) * ptaAsymptoticMean p +
            (ptaAsymptoticVar p * t ^ 2 / 2 -
              ptaAsymptoticVar p * (t ^ 2 / (n : ℝ)) / 2 * (n : ℝ)) := by ring
      _ = (n : ℝ) * ptaLogAlpha0 p (t / Real.sqrt (n : ℝ)) -
            t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p := by
          rw [hmul]; field_simp [hn_pos.ne']; ring

/-- Pointwise convergence of the moment generating functions of the standardized Pairwise Testing
Algorithm test count `√n * (ptaCost X n / n - ptaAsymptoticMean p)` to the centered Gaussian MGF
`exp (ptaAsymptoticVar p * t ^ 2 / 2)`. -/
theorem tendsto_mgf_ptaCost_standardized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
        mgf (fun ω ↦ Real.sqrt (n : ℝ) * (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p)) P t)
      atTop (𝓝 (Real.exp (ptaAsymptoticVar p * t ^ 2 / 2))) := by
  have hprod := (tendsto_ptaMgfRatio_one hp0 hp1 t).mul
    (tendsto_exp_ptaLogAlpha0_quad hp0.le hp1.le t)
  rw [one_mul] at hprod
  refine hprod.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hlaw_n : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P :=
    fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1
  have hrew : (fun ω ↦ Real.exp (t * (Real.sqrt (n : ℝ) *
        (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p)))) =
      fun ω ↦ Real.exp (-(t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p)) *
        Real.exp ((t / Real.sqrt (n : ℝ)) * ptaCost X n ω) := funext fun ω ↦ by
    rw [← Real.exp_add]; congr 1
    have hratio : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
      field_simp [hsq_ne, hn_pos.ne']; exact hsq
    calc t * (Real.sqrt (n : ℝ) * (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p))
        = t * (Real.sqrt (n : ℝ) / (n : ℝ)) * ptaCost X n ω -
            t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p := by ring
      _ = -(t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p) +
            t / Real.sqrt (n : ℝ) * ptaCost X n ω := by rw [hratio, div_eq_mul_inv]; ring
  have hmgf_eq :
      mgf (fun ω ↦ Real.sqrt (n : ℝ) * (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p)) P t =
        Real.exp (-(t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p)) *
          mgf (ptaCost X n) P (t / Real.sqrt (n : ℝ)) := by
    rw [mgf, mgf, hrew, integral_const_mul]
  have hpow_exp : ptaAlpha0 p (t / Real.sqrt (n : ℝ)) ^ n =
      Real.exp ((n : ℝ) * ptaLogAlpha0 p (t / Real.sqrt (n : ℝ))) := by
    rw [ptaLogAlpha0_def, Real.exp_nat_mul, Real.exp_log (ptaAlpha0_pos hp0.le hp1.le _)]
  rw [hmgf_eq, mgf_ptaCost_eq_alpha0_pow_mul_ratio hp0.le hp1.le hn
      (iIndepFun_Icc_of_Ici hX_indep n) hlaw_n,
    hpow_exp, ← mul_assoc, mul_comm (Real.exp _) (Real.exp _), mul_assoc, ← Real.exp_add]
  ring_nf

/-- Central Limit Theorem: the standardized Pairwise Testing Algorithm test count
`√n * (ptaCost X n / n - ptaAsymptoticMean p)` converges in distribution to the centered
Gaussian distribution with variance `ptaAsymptoticVar p`. -/
theorem tendstoInDistribution_ptaCost_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (ptaAsymptoticVar p) (ptaAsymptoticVar_pos hp0 hp1).le)) := by
  refine tendstoInDistribution_of_tendsto_mgf (δ := 1)
    (fun n ↦ ((aemeasurable_ptaCost_div hp0.le hp1.le hX_law n).sub_const _).const_mul _)
    aemeasurable_id zero_lt_one (fun t _ ↦ integrable_exp_mul_gaussianReal t)
    (fun t _ ↦ Eventually.of_forall fun n ↦ ?_) (fun t _ ↦ ?_)
  · have hrew : (fun ω ↦ Real.exp (t * (Real.sqrt (n : ℝ) *
          (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p)))) =
        fun ω ↦ Real.exp (-(t * Real.sqrt (n : ℝ) * ptaAsymptoticMean p)) *
          Real.exp ((t * Real.sqrt (n : ℝ) / (n : ℝ)) * ptaCost X n ω) := funext fun ω ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (integrable_exp_mul_ptaCost hp0.le hp1.le
      (fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1) _).const_mul _
  · have hgauss : mgf id
        (gaussianReal 0 (NNReal.mk (ptaAsymptoticVar p) (ptaAsymptoticVar_pos hp0 hp1).le)) t =
        Real.exp (ptaAsymptoticVar p * t ^ 2 / 2) := by
      simpa using congrFun (mgf_id_gaussianReal (μ := 0)
        (v := NNReal.mk (ptaAsymptoticVar p) (ptaAsymptoticVar_pos hp0 hp1).le)) t
    rw [hgauss]
    exact tendsto_mgf_ptaCost_standardized hp0 hp1 hX_indep hX_law t

/-- Combined asymptotic limit laws for the Pairwise Testing Algorithm test count: `L²`-LLN,
almost-sure LLN, Gaussian CLT, good rate function, and full Large Deviation Principle. -/
theorem ptaCost_asymptotic_results {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p) 2 P)
        atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ptaCost X n ω / (n : ℝ)) atTop (𝓝 (ptaAsymptoticMean p))) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (ptaCost X n ω / (n : ℝ) - ptaAsymptoticMean p))
        atTop id (fun _ ↦ P)
        (gaussianReal 0 (NNReal.mk (ptaAsymptoticVar p) (ptaAsymptoticVar_pos hp0 hp1).le)) ∧
      IsGoodRateFunction (ptaRateFunction p) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) (ptaRateFunction p) :=
  ⟨tendsto_integral_sq_ptaCost_div hp0 hp1 hX_indep hX_law,
    tendsto_eLpNorm_ptaCost_div hp0 hp1 hX_indep hX_law,
    ae_tendsto_ptaCost_div hp0 hp1 hX_indep hX_law,
    tendstoInDistribution_ptaCost_clt hp0 hp1 hX_indep hX_law,
    isGoodRateFunction_ptaRateFunction p,
    hasLDP_ptaCost_div hp0 hp1 hX_indep hX_law⟩

end CentralLimitTheorem

/-! ### Intended-Domain Joint Non-Vacuity Benchmark (`p = 1 / 3`) -/

section IntendedDomainBenchmark

/-- Intended-domain joint non-vacuity benchmark at `p = 1 / 3` on the genuine infinite Bernoulli
product probability space `(↥(Set.Ici 1) → ℝ, ptaBernoulliSeqMeasure (1 / 3) ...)`: `1 / 3` lies
strictly inside `((2 - √2) / 2, (3 - √5) / 2)`, `ptaAsymptoticMean (1 / 3) = 14 / 15`,
`ptaAsymptoticVar (1 / 3) = 484 / 1125 > 0`, and unique nested-algorithm optimality, the explicit
matrix-product formula (`n ≥ 4`), the exact MGF (`n ≥ 3`), the exact mean and variance, and all
asymptotic laws (`L²`-LLN, a.s.-LLN, Gaussian CLT with variance `484 / 1125`, good rate function,
and full LDP) hold simultaneously. -/
theorem pta_intended_domain_joint_witness_one_third :
    let p : ℝ := 1 / 3
    let P := ptaBernoulliSeqMeasure p (by norm_num) (by norm_num)
    let X := ptaBernoulliSeqVar
    ((2 - Real.sqrt 2) / 2 < p ∧ p < (3 - Real.sqrt 5) / 2) ∧
      ptaAsymptoticMean p = 14 / 15 ∧
      ptaAsymptoticVar p = 484 / 1125 ∧
      0 < ptaAsymptoticVar p ∧
      (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)),
        IsNestedAlgorithm (Finset.Icc 1 n) T →
          (∫ ω, ptaCost X n ω ∂P ≤
            ∫ ω, (T.cost (groupOracle fun x ↦
              if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P) ∧
          (∫ ω, (T.cost (groupOracle fun x ↦
              if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P =
            ∫ ω, ptaCost X n ω ∂P → IsPTA (Finset.Icc 1 n) T)) ∧
      (∀ n : ℕ, 4 ≤ n → ∀ᵐ ω ∂P,
        ptaCost X n ω =
          1 + X n ω * ((1 - X (n - 1) ω) * X (n - 2) ω + 2) + X (n - 1) ω +
            (∑ j ∈ Finset.Icc 3 (n - 1),
              ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
                (X j ω + (1 - X j ω) *
                  ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n (j + 1) ω))) +
            X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n 3 ω)) ∧
      (∀ (n : ℕ) (_ : 3 ≤ n) (l : ℝ),
        mgf (ptaCost X n) P l =
          Real.exp (2 * l) *
            (((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
                (1 - p) * (1 - (1 - p)) ^ 2 * Real.exp (2 * l) +
                (1 - p) * (1 - (1 - p) ^ 2) * Real.exp l + (1 - p) ^ 2) * ptaKappa p (n - 2) l +
              (1 - p) *
                ((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
                  (1 - p) * (1 - (1 - p)) * (2 - (1 - p)) * Real.exp (2 * l) +
                  2 * (1 - p) ^ 2 * (1 - (1 - p)) * Real.exp l + (1 - p) ^ 3) *
                ptaKappa p (n - 3) l)) ∧
      (∀ n : ℕ,
        ∫ ω, ptaCost X n ω ∂P =
          (n : ℝ) * ((2 - (1 - p) ^ 2) / (1 + (1 - p))) +
            ((1 - p) ^ 2 + (1 - p) - 1) / (1 + (1 - p)) ^ 2 * (1 - (-(1 - p)) ^ n)) ∧
      (∀ n : ℕ,
        variance (ptaCost X n) P =
          (n : ℝ) * ((1 - (1 - p)) / ((1 - p) + 1) ^ 3) *
              ((1 - p) * ((1 - p) ^ 3 + 3 * (1 - p) ^ 2 + 5 * (1 - p) + 4) +
                (-(1 - p)) ^ n * (2 * (1 - p) + 4) * ((1 - p) ^ 2 + (1 - p) - 1)) +
            ((1 - (-(1 - p)) ^ n) / ((1 - p) + 1) ^ 4) *
              ((1 - p) * (5 * (1 - p) ^ 2 + 3 * (1 - p) - 7) +
                (-(1 - p)) ^ n * ((1 - p) ^ 2 + (1 - p) - 1) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, (ptaCost X n ω / (n : ℝ) - 14 / 15) ^ 2 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ptaCost X n ω / (n : ℝ) - 14 / 15) 2 P)
        atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ptaCost X n ω / (n : ℝ)) atTop (𝓝 (14 / 15))) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (ptaCost X n ω / (n : ℝ) - 14 / 15))
        atTop id (fun _ ↦ P) (gaussianReal 0 (484 / 1125 : ℝ≥0)) ∧
      IsGoodRateFunction (ptaRateFunction p) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ ptaCost X n ω / (n : ℝ))) (ptaRateFunction p) := by
  intro p P X
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hpL : (2 - Real.sqrt 2) / 2 < p := by
    have hsq2 : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [p]; linarith
  have hpR : p < (3 - Real.sqrt 5) / 2 := by
    have hsq5 : Real.sqrt 5 < (7 / 3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [p]; linarith
  have hind : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P :=
    iIndepFun_ptaBernoulliSeqVar p hp0.le hp1.le
  have hlaw : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P :=
    fun _ hi ↦ hasLaw_ptaBernoulliSeqVar p hp0.le hp1.le hi
  have hlawIcc : ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
      HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P :=
    fun _ i hi ↦ hlaw i (Finset.mem_Icc.mp hi).1
  obtain ⟨hl2_int, hl2_norm, has_lln, hclt, hgood, hldp⟩ :=
    ptaCost_asymptotic_results hp0 hp1 hind hlaw
  rw [ptaAsymptoticMean_one_third] at hl2_int hl2_norm has_lln hclt
  have hv_eq : NNReal.mk (ptaAsymptoticVar p) (ptaAsymptoticVar_pos hp0 hp1).le =
      (484 / 1125 : ℝ≥0) := by
    ext; simpa [p] using ptaAsymptoticVar_one_third
  rw [hv_eq] at hclt
  refine ⟨⟨hpL, hpR⟩, ptaAsymptoticMean_one_third, ptaAsymptoticVar_one_third,
    ptaAsymptoticVar_pos hp0 hp1, ?_, ?_, ?_, ?_, ?_, hl2_int, hl2_norm, has_lln, hclt,
    hgood, hldp⟩
  · intro n T hT
    exact ⟨integral_ptaCost_le_of_isNestedAlgorithm hp0.le hp1.le
        (iIndepFun_Icc_of_Ici hind n) (hlawIcc n) hT hpL.le hpR.le,
      fun heq ↦ isPTA_of_integral_cost_eq_ptaCost hp0.le hp1.le
        (iIndepFun_Icc_of_Ici hind n) (hlawIcc n) hT hpL hpR heq⟩
  · exact fun n hn ↦ ptaCost_explicit_ae hn hp0.le hp1.le (hlawIcc n)
  · exact fun n hn l ↦ mgf_ptaCost_eq hp0.le hp1.le hn (iIndepFun_Icc_of_Ici hind n) (hlawIcc n) l
  · exact fun n ↦ integral_ptaCost_eq hp0.le hp1.le (iIndepFun_Icc_of_Ici hind n) (hlawIcc n)
  · exact fun n ↦ variance_ptaCost_eq hp0.le hp1.le (iIndepFun_Icc_of_Ici hind n) (hlawIcc n)

end IntendedDomainBenchmark

end Papers.arxiv_2207_10331
