module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pelamatti, Rodolphe Le Riche, Céline
   Helbert, Christophette Blanchet-Scalliet, "Coupling and selecting constraints in Bayesian
   optimization under uncertainties", arXiv:2204.00527, https://arxiv.org/abs/2204.00527.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Chance-Constrained Problem Formulation and Analytical Test Cases

Formalization under standard Lean axioms of the joint chance-constrained optimization problem
reformulation, the factorization of joint feasibility probability under mutual independence (and
its failure under correlation), the exact analytical properties of the 2-dimensional and
4-dimensional benchmark test cases, and the 27-dimensional rotor chance-constrained problem
formulation in Pelamatti, Le Riche, Helbert, and Blanchet-Scalliet, *Coupling and selecting
constraints in Bayesian optimization under uncertainties* (`arXiv:2204.00527v2`).

## Main declarations

- **Problem formulation (`ProbForm`, `PBDef`, `newproblem`)**:
  `expectedObjective`, `jointFeasibilityProb`, `chanceConstraintMargin`,
  `jointFeasibilityProb_eq_integral_indicator`, `jointFeasibilityProb_mem_Icc`,
  `chanceConstraintMargin_nonpos_iff`, `isMinOn_pbDef_iff_newProblem`,
  `jointFeasibilityProb_eq_prod_of_iIndepSet`,
  `exists_correlated_jointFeasibilityProb_ne_prod`.
- **2-dimensional analytical test case (`eq:2danalytic`)**:
  `analytic2dObj`, `analytic2dConstraint`, `analytic2dObj_expected`,
  `analytic2dObj_expected_strictMono`, `analytic2dConstraint_add`,
  `cov_analytic2dConstraint_eq`, `cov_analytic2dConstraint_neg`,
  `analytic2d_feasible_28`, `analytic2d_infeasible_20`,
  `analytic2d_jointFeasibilityProb_lt_prod_20`.
- **4-dimensional analytical test case (`eq:4d_analytic`)**:
  `uniformBox4d`, `isProbabilityMeasure_uniformBox4d`, `analytic4dObj`,
  `analytic4dConstraint`, `analytic4dConstraint_coupling`, `analytic4dObj_expected`,
  `jointFeasibilityProb_analytic4d_feasible_witness`, `analytic4d_feasible_witness`,
  `jointFeasibilityProb_analytic4d_infeasible_witness`, `analytic4d_infeasible_witness`.
- **27-dimensional rotor chance-constrained formulation (Section 7.4, line 1052)**:
  `uniformBoxRotor`, `isProbabilityMeasure_uniformBoxRotor`, `IsRotorChanceFeasible`,
  `isRotorChanceFeasible_iff_margin_nonpos`, `isMinOn_rotor_iff_margin`.

## Source correspondence

- `article.tex` Section 3 (, Eqs. `\eqref{PBDef}`,
  `\eqref{newproblem}`) and Section 4 introduction (lines 304–311): `expectedObjective`,
  `jointFeasibilityProb`, `chanceConstraintMargin`, `jointFeasibilityProb_eq_integral_indicator`,
  `jointFeasibilityProb_mem_Icc`, `chanceConstraintMargin_nonpos_iff`,
  `isMinOn_pbDef_iff_newProblem`, `jointFeasibilityProb_eq_prod_of_iIndepSet`,
  `exists_correlated_jointFeasibilityProb_ne_prod`.
- `article.tex` Section 7.2 (`\eqref{eq:2danalytic}`):
  `analytic2dObj`, `analytic2dConstraint`, `analytic2dObj_expected`,
  `analytic2dObj_expected_strictMono`, `analytic2dConstraint_add`,
  `cov_analytic2dConstraint_eq`, `cov_analytic2dConstraint_neg`, `analytic2d_feasible_28`,
  `analytic2d_infeasible_20`, `analytic2d_jointFeasibilityProb_lt_prod_20`.
- `article.tex` Section 4.3 & Section 7.3
  (`\eqref{eq:4d_analytic}`): `uniformBox4d`, `isProbabilityMeasure_uniformBox4d`, `analytic4dObj`,
  `analytic4dConstraint`, `analytic4dConstraint_coupling`, `analytic4dObj_expected`,
  `jointFeasibilityProb_analytic4d_feasible_witness`, `analytic4d_feasible_witness`,
  `jointFeasibilityProb_analytic4d_infeasible_witness`, `analytic4d_infeasible_witness`.
- `article.tex` Section 7.4 (Eq. at line 1052):
  `uniformBoxRotor`, `isProbabilityMeasure_uniformBoxRotor`, `IsRotorChanceFeasible`,
  `isRotorChanceFeasible_iff_margin_nonpos`, `isMinOn_rotor_iff_margin`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set ChanceConstrained
open scoped ENNReal

namespace Papers.arxiv_2204_00527

/-! ### Chance-constrained optimization problem reformulation -/

section ProblemFormulation

variable {X U : Type*} [MeasurableSpace U] {l : ℕ}

/-- Expected objective `z(x) = ∫ u, f x u ∂μ` with respect to the uncertainty measure `μ`. -/
noncomputable def expectedObjective (μ : Measure U) (f : X → U → ℝ) (x : X) : ℝ :=
  ∫ u, f x u ∂μ

theorem expectedObjective_def (μ : Measure U) (f : X → U → ℝ) :
    expectedObjective μ f = fun x ↦ ∫ u, f x u ∂μ := by rfl

@[simp, grind =]
theorem expectedObjective_apply (μ : Measure U) (f : X → U → ℝ) (x : X) :
    expectedObjective μ f x = ∫ u, f x u ∂μ := by rfl

/-- Joint feasibility probability `μ.real {u | ∀ p, g p x u ≤ 0}` at design point `x`. -/
noncomputable def jointFeasibilityProb (μ : Measure U) (g : Fin l → X → U → ℝ) (x : X) : ℝ :=
  μ.real (jointSatisfiedEvent g x)

theorem jointFeasibilityProb_def (μ : Measure U) (g : Fin l → X → U → ℝ) :
    jointFeasibilityProb μ g = fun x ↦ μ.real (jointSatisfiedEvent g x) := by rfl

@[simp, grind =]
theorem jointFeasibilityProb_apply (μ : Measure U) (g : Fin l → X → U → ℝ) (x : X) :
    jointFeasibilityProb μ g x = μ.real (jointSatisfiedEvent g x) := by rfl

/-- Reformulated chance-constraint margin `c(x) = 1 - α - jointFeasibilityProb μ g x`. -/
noncomputable def chanceConstraintMargin (μ : Measure U) (g : Fin l → X → U → ℝ)
    (α : ℝ) (x : X) : ℝ :=
  1 - α - jointFeasibilityProb μ g x

theorem chanceConstraintMargin_def (μ : Measure U) (g : Fin l → X → U → ℝ) (α : ℝ) :
    chanceConstraintMargin μ g α = fun x ↦ 1 - α - jointFeasibilityProb μ g x := by rfl

@[simp, grind =]
theorem chanceConstraintMargin_apply (μ : Measure U) (g : Fin l → X → U → ℝ) (α : ℝ) (x : X) :
    chanceConstraintMargin μ g α x = 1 - α - jointFeasibilityProb μ g x := by rfl

/-- Expressing the joint feasibility probability as the expectation of the Bernoulli indicator
of `jointSatisfiedEvent g x`, assuming measurability of the joint satisfaction event. -/
theorem jointFeasibilityProb_eq_integral_indicator (μ : Measure U) (g : Fin l → X → U → ℝ)
    (x : X) (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    jointFeasibilityProb μ g x =
      ∫ u, (jointSatisfiedEvent g x).indicator (fun _ ↦ (1 : ℝ)) u ∂μ := by
  rw [jointFeasibilityProb_apply, ← integral_indicator_one (μ := μ) hm]
  rfl

/-- Under a probability measure `μ`, the joint feasibility probability lies in `[0, 1]`. -/
theorem jointFeasibilityProb_mem_Icc (μ : Measure U) [IsProbabilityMeasure μ]
    (g : Fin l → X → U → ℝ) (x : X) :
    jointFeasibilityProb μ g x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- Nonpositivity of `chanceConstraintMargin μ g α x` is equivalent to measure-theoretic joint
chance-constraint feasibility `IsMeasureJCCFeasible μ g α x`. -/
theorem chanceConstraintMargin_nonpos_iff (μ : Measure U) (g : Fin l → X → U → ℝ)
    (α : ℝ) (x : X) :
    chanceConstraintMargin μ g α x ≤ 0 ↔ IsMeasureJCCFeasible μ g α x := by
  simp [chanceConstraintMargin_apply, jointFeasibilityProb_apply, isMeasureJCCFeasible_iff]

/-- Equivalence of constrained minimizers (`IsMinOn`) between the direct joint chance-constrained
formulation and the margin-inequality reformulation `c(x) ≤ 0` on any design domain `S_X`. -/
theorem isMinOn_pbDef_iff_newProblem (μ : Measure U) (f : X → U → ℝ)
    (g : Fin l → X → U → ℝ) (α : ℝ) (S_X : Set X) (x : X) :
    IsMinOn (expectedObjective μ f) {y ∈ S_X | IsMeasureJCCFeasible μ g α y} x ↔
      IsMinOn (expectedObjective μ f) {y ∈ S_X | chanceConstraintMargin μ g α y ≤ 0} x := by
  have hset : {y ∈ S_X | IsMeasureJCCFeasible μ g α y} =
      {y ∈ S_X | chanceConstraintMargin μ g α y ≤ 0} := by
    ext y
    simp
  rw [hset]

/-- When the individual constraint satisfaction events `{u | g p x u ≤ 0}` are mutually
independent under `μ`, the joint feasibility probability factors as the product of the individual
feasibility probabilities. -/
theorem jointFeasibilityProb_eq_prod_of_iIndepSet {μ : Measure U} {g : Fin l → X → U → ℝ}
    {x : X} (hindep : iIndepSet (fun p : Fin l ↦ {u | g p x u ≤ 0}) μ) :
    jointFeasibilityProb μ g x = ∏ p : Fin l, μ.real {u | g p x u ≤ 0} := by
  have hmeas : μ (jointSatisfiedEvent g x) = ∏ p : Fin l, μ {u | g p x u ≤ 0} := by
    rw [jointSatisfiedEvent_eq_iInter]
    have h := (iIndepSet_iff _ _).mp hindep Finset.univ
      (fun p _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
    simpa using h
  rw [jointFeasibilityProb_apply, Measure.real, hmeas, ENNReal.toReal_prod]
  rfl

end ProblemFormulation

/-! ### Private integration helpers for uniform interval measures -/

section UniformHelpers

private lemma integral_sub_pow_uniformMeasure {a b c : ℝ} (hab : a < b) (n : ℕ) :
    ∫ u, (u - c) ^ n ∂TauCeti.Probability.uniformMeasure a b =
      ((b - c) ^ (n + 1) - (a - c) ^ (n + 1)) / ((n + 1 : ℝ) * (b - a)) := by
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ n) c, integral_pow]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma memLp_two_uniformMeasure_of_continuous {a b : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) :
    MemLp h 2 (TauCeti.Probability.uniformMeasure a b) := by
  have hbdd : ∃ C : ℝ, ∀ u ∈ Set.Icc a b, ‖h u‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, hC⟩
  rcases hbdd with ⟨C, hC⟩
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b)] with u hu
  exact hC u (Set.Ioc_subset_Icc_self hu)

private lemma uniformMeasure_real_Ioc_subset {a b c d : ℝ} (hab : a < b) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) :
    (TauCeti.Probability.uniformMeasure a b).real (Set.Ioc c d) = (d - c) / (b - a) := by
  have hinter : Set.Ioc c d ∩ Set.Ioc a b = Set.Ioc c d :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hac hdb)
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), inv_mul_eq_div]

end UniformHelpers

/-! ### 2-dimensional analytical test case -/

section Analytic2D

/-- Objective function `f(x, u) = (x - 10)^3 + (u - 20)^3` of the 2-dimensional analytical test
case. -/
def analytic2dObj (x u : ℝ) : ℝ := (x - 10) ^ 3 + (u - 20) ^ 3

theorem analytic2dObj_def : analytic2dObj = fun x u ↦ (x - 10) ^ 3 + (u - 20) ^ 3 := by rfl

@[simp, grind =]
theorem analytic2dObj_apply (x u : ℝ) : analytic2dObj x u = (x - 10) ^ 3 + (u - 20) ^ 3 := by rfl

/-- Constraint functions `g_0(x, u) = -(x - 5)^2 - (u - 5)^2 + 500` and
`g_1(x, u) = (x - 6)^2 + (u - 5)^2 - 9000` of the 2-dimensional analytical test case. -/
def analytic2dConstraint (p : Fin 2) (x u : ℝ) : ℝ :=
  match p with
  | 0 => -(x - 5) ^ 2 - (u - 5) ^ 2 + 500
  | 1 => (x - 6) ^ 2 + (u - 5) ^ 2 - 9000

theorem analytic2dConstraint_def (p : Fin 2) (x u : ℝ) :
    analytic2dConstraint p x u = match p with
      | 0 => -(x - 5) ^ 2 - (u - 5) ^ 2 + 500
      | 1 => (x - 6) ^ 2 + (u - 5) ^ 2 - 9000 := by rfl

@[simp, grind =]
theorem analytic2dConstraint_zero (x u : ℝ) :
    analytic2dConstraint 0 x u = -(x - 5) ^ 2 - (u - 5) ^ 2 + 500 := by rfl

@[simp, grind =]
theorem analytic2dConstraint_one (x u : ℝ) :
    analytic2dConstraint 1 x u = (x - 6) ^ 2 + (u - 5) ^ 2 - 9000 := by rfl

/-- Closed-form expected objective `z(x) = (x - 10)^3 + 102000` for the 2-dimensional analytical
test case under `U ~ Uniform(0, 100)`. -/
theorem analytic2dObj_expected (x : ℝ) :
    expectedObjective (TauCeti.Probability.uniformMeasure 0 100) analytic2dObj x =
      (x - 10) ^ 3 + 102000 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 100) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hint : Integrable (fun u : ℝ ↦ (u - 20) ^ 3) (TauCeti.Probability.uniformMeasure 0 100) :=
    (memLp_two_uniformMeasure_of_continuous (by fun_prop)).integrable one_le_two
  rw [expectedObjective_apply]
  simp only [analytic2dObj_apply]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_sub_pow_uniformMeasure (by norm_num : (0 : ℝ) < 100) 3]
  norm_num

/-- Strict monotonicity of the expected objective in the 2-dimensional analytical test case. -/
theorem analytic2dObj_expected_strictMono :
    StrictMono (expectedObjective (TauCeti.Probability.uniformMeasure 0 100) analytic2dObj) := by
  intro x y hxy
  rw [analytic2dObj_expected, analytic2dObj_expected]
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hpow : (x - 10) ^ 3 < (y - 10) ^ 3 := hodd.strictMono_pow (sub_lt_sub_right hxy 10)
  linarith

/-- Exact linear anti-correlation identity `g_0(x, u) + g_1(x, u) = -2x - 8489`, independent of
the random variable `u`. -/
theorem analytic2dConstraint_add (x u : ℝ) :
    analytic2dConstraint 0 x u + analytic2dConstraint 1 x u = -2 * x - 8489 := by
  simp only [analytic2dConstraint_zero, analytic2dConstraint_one]
  ring

/-- Exact covariance `-65750000 / 9` between the two constraints of the 2-dimensional analytical
test case under `U ~ Uniform(0, 100)`, independent of `x`. -/
theorem cov_analytic2dConstraint_eq (x : ℝ) :
    cov[analytic2dConstraint 0 x, analytic2dConstraint 1 x;
      TauCeti.Probability.uniformMeasure 0 100] = -65750000 / 9 := by
  let μ := TauCeti.Probability.uniformMeasure 0 100
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let h : ℝ → ℝ := fun u ↦ (u - 5) ^ 2
  have hmem : MemLp h 2 μ := memLp_two_uniformMeasure_of_continuous (by fun_prop)
  have hint : Integrable h μ := hmem.integrable one_le_two
  have hg0 : analytic2dConstraint 0 x = fun u ↦ (500 - (x - 5) ^ 2) - h u := by
    ext u; simp [h]; ring
  have hg1 : analytic2dConstraint 1 x = fun u ↦ ((x - 6) ^ 2 - 9000) + h u := by
    ext u; simp [h]; ring
  have hcov : cov[analytic2dConstraint 0 x, analytic2dConstraint 1 x; μ] = -cov[h, h; μ] := by
    rw [hg0, hg1, covariance_const_sub_left hint, covariance_const_add_right hint]
  have hsq : cov[h, h; μ] = μ[h * h] - μ[h] * μ[h] := covariance_eq_sub hmem hmem
  have hmul : (h * h) = fun u ↦ (u - 5) ^ 4 := by ext u; simp [h]; ring
  have hE2 : μ[h] = 8575 / 3 := by
    change ∫ u, (u - 5) ^ 2 ∂μ = 8575 / 3
    rw [integral_sub_pow_uniformMeasure (by norm_num : (0 : ℝ) < 100) 2]
    norm_num
  have hE4 : μ[h * h] = 15475625 := by
    rw [hmul]
    change ∫ u, (u - 5) ^ 4 ∂μ = 15475625
    rw [integral_sub_pow_uniformMeasure (by norm_num : (0 : ℝ) < 100) 4]
    norm_num
  rw [hcov, hsq, hE2, hE4]
  norm_num

/-- Negative covariance between the two constraints of the 2-dimensional analytical test case
under `U ~ Uniform(0, 100)`. -/
theorem cov_analytic2dConstraint_neg (x : ℝ) :
    cov[analytic2dConstraint 0 x, analytic2dConstraint 1 x;
      TauCeti.Probability.uniformMeasure 0 100] < 0 := by
  rw [cov_analytic2dConstraint_eq]
  norm_num

/-- Design point `x = 28 ∈ [13, 100]` is feasible for the 2-dimensional analytical test case at
risk level `α = 1 / 20` (`1 - α = 0.95`). -/
theorem analytic2d_feasible_28 :
    (28 : ℝ) ∈ Set.Icc (13 : ℝ) 100 ∧
      IsMeasureJCCFeasible (TauCeti.Probability.uniformMeasure 0 100)
        analytic2dConstraint (1 / 20) 28 := by
  refine ⟨by norm_num, ?_⟩
  rw [isMeasureJCCFeasible_iff]
  have hsub : Set.Ioc (0 : ℝ) 97 ⊆ jointSatisfiedEvent analytic2dConstraint 28 := by
    intro u hu p
    fin_cases p
    · change analytic2dConstraint 0 28 u ≤ 0
      simp only [analytic2dConstraint_zero]
      nlinarith
    · change analytic2dConstraint 1 28 u ≤ 0
      simp only [analytic2dConstraint_one]
      have hlo : -5 ≤ u - 5 := by linarith [hu.1]
      have hhi : u - 5 ≤ 92 := by linarith [hu.2]
      nlinarith
  have hle : (TauCeti.Probability.uniformMeasure 0 100).real (Set.Ioc 0 97) ≤
      (TauCeti.Probability.uniformMeasure 0 100).real
        (jointSatisfiedEvent analytic2dConstraint 28) :=
    measureReal_mono hsub
  rw [uniformMeasure_real_Ioc_subset (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at hle
  linarith

/-- Design point `x = 20 ∈ [13, 100]` is infeasible for the 2-dimensional analytical test case at
risk level `α = 1 / 20` (`1 - α = 0.95`). -/
theorem analytic2d_infeasible_20 :
    (20 : ℝ) ∈ Set.Icc (13 : ℝ) 100 ∧
      ¬ IsMeasureJCCFeasible (TauCeti.Probability.uniformMeasure 0 100)
        analytic2dConstraint (1 / 20) 20 := by
  refine ⟨by norm_num, ?_⟩
  rw [isMeasureJCCFeasible_iff]
  have hsub : jointSatisfiedEvent analytic2dConstraint 20 ∩ Set.Ioc 0 100 ⊆ Set.Ioc 21 100 := by
    rintro u ⟨hjs, hu0, hu100⟩
    refine ⟨?_, hu100⟩
    have hg0 : analytic2dConstraint 0 20 u ≤ 0 := hjs 0
    simp only [analytic2dConstraint_zero] at hg0
    by_contra hle
    push Not at hle
    nlinarith
  have hbound : (TauCeti.Probability.uniformMeasure 0 100).real
      (jointSatisfiedEvent analytic2dConstraint 20) ≤ 79 / 100 := by
    have hμ : TauCeti.Probability.uniformMeasure 0 100
        (jointSatisfiedEvent analytic2dConstraint 20) ≤
        TauCeti.Probability.uniformMeasure 0 100 (Set.Ioc 21 100) := by
      rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
      exact mul_le_mul_right (measure_mono (Set.subset_inter hsub Set.inter_subset_right)) _
    have hreal : (TauCeti.Probability.uniformMeasure 0 100).real
        (jointSatisfiedEvent analytic2dConstraint 20) ≤
        (TauCeti.Probability.uniformMeasure 0 100).real (Set.Ioc 21 100) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hμ
    rw [uniformMeasure_real_Ioc_subset (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)] at hreal
    linarith
  linarith

/-- At `x = 20`, the negatively correlated constraints of the 2-dimensional analytical test case
satisfy `jointFeasibilityProb < ∏ p, μ.real {u | g p 20 u ≤ 0}`. -/
theorem analytic2d_jointFeasibilityProb_lt_prod_20 :
    jointFeasibilityProb (TauCeti.Probability.uniformMeasure 0 100) analytic2dConstraint 20 <
      ∏ p : Fin 2, (TauCeti.Probability.uniformMeasure 0 100).real
        {u | analytic2dConstraint p 20 u ≤ 0} := by
  let μ := TauCeti.Probability.uniformMeasure 0 100
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let A : Set ℝ := {u | analytic2dConstraint 0 20 u ≤ 0}
  let B : Set ℝ := {u | analytic2dConstraint 1 20 u ≤ 0}
  have hBmeas : MeasurableSet B := by
    have hEq : B = {u : ℝ | ((20 : ℝ) - 6) ^ 2 + (u - 5) ^ 2 - 9000 ≤ 0} := by rfl
    rw [hEq]
    exact measurableSet_le (by fun_prop) measurable_const
  have hinter : jointSatisfiedEvent analytic2dConstraint 20 = A ∩ B := by
    ext u
    simp only [mem_jointSatisfiedEvent_iff, jointSatisfied_iff, Fin.forall_fin_two,
      Set.mem_inter_iff, Set.mem_ofPred_eq, A, B]
  have hunion : A ∪ B = Set.univ := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A, B]
    by_contra h
    push Not at h
    have hsum := analytic2dConstraint_add 20 u
    linarith [h.1, h.2]
  have hie : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B :=
    measureReal_union_add_inter hBmeas
  rw [hunion, probReal_univ] at hie
  have hA_lt : μ.real A < 1 := by
    have hsub : A ∩ Set.Ioc 0 100 ⊆ Set.Ioc 21 100 := by
      rintro u ⟨huA, hu0, hu100⟩
      refine ⟨?_, hu100⟩
      simp only [Set.mem_ofPred_eq, analytic2dConstraint_zero, A] at huA
      by_contra hle
      push Not at hle
      nlinarith
    have hμ : μ A ≤ μ (Set.Ioc 21 100) := by
      rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
      exact mul_le_mul_right (measure_mono (Set.subset_inter hsub Set.inter_subset_right)) _
    have hreal : μ.real A ≤ μ.real (Set.Ioc 21 100) := ENNReal.toReal_mono (measure_ne_top _ _) hμ
    rw [uniformMeasure_real_Ioc_subset (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)] at hreal
    linarith
  have hB_lt : μ.real B < 1 := by
    have hsub : B ∩ Set.Ioc 0 100 ⊆ Set.Ioc 0 99 := by
      rintro u ⟨huB, hu0, hu100⟩
      refine ⟨hu0, ?_⟩
      simp only [Set.mem_ofPred_eq, analytic2dConstraint_one, B] at huB
      by_contra hlt
      push Not at hlt
      nlinarith
    have hμ : μ B ≤ μ (Set.Ioc 0 99) := by
      rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
      exact mul_le_mul_right (measure_mono (Set.subset_inter hsub Set.inter_subset_right)) _
    have hreal : μ.real B ≤ μ.real (Set.Ioc 0 99) := ENNReal.toReal_mono (measure_ne_top _ _) hμ
    rw [uniformMeasure_real_Ioc_subset (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)] at hreal
    linarith
  rw [jointFeasibilityProb_apply, hinter, Fin.prod_univ_two]
  change μ.real (A ∩ B) < μ.real A * μ.real B
  nlinarith

/-- Witness that correlated constraints on a genuine probability space need not have joint
feasibility probability equal to the product of the marginal feasibility probabilities. -/
theorem exists_correlated_jointFeasibilityProb_ne_prod :
    ∃ (μ : Measure ℝ) (g : Fin 2 → ℝ → ℝ → ℝ) (x : ℝ),
      IsProbabilityMeasure μ ∧
        jointFeasibilityProb μ g x ≠ ∏ p : Fin 2, μ.real {u | g p x u ≤ 0} :=
  ⟨TauCeti.Probability.uniformMeasure 0 100, analytic2dConstraint, 20,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num),
    ne_of_lt analytic2d_jointFeasibilityProb_lt_prod_20⟩

end Analytic2D

/-! ### 4-dimensional analytical test case -/

section Analytic4D

/-- Product uniform probability measure `U ~ Uniform([-5, 5]^2)` on `Fin 2 → ℝ` for the
4-dimensional analytical test case. -/
noncomputable def uniformBox4d : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (-5) 5

theorem uniformBox4d_def :
    uniformBox4d = Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (-5) 5 := by rfl

/-- `uniformBox4d` is a probability measure on `Fin 2 → ℝ`. -/
instance isProbabilityMeasure_uniformBox4d : IsProbabilityMeasure uniformBox4d := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-5) 5) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [uniformBox4d_def]
  infer_instance

/-- Objective function of the 4-dimensional analytical test case. -/
def analytic4dObj (x u : Fin 2 → ℝ) : ℝ :=
  5 * (x 0 ^ 2 + x 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) +
    x 0 * (u 1 - u 0 + 5) + x 1 * (u 0 - u 1 + 3)

theorem analytic4dObj_def : analytic4dObj = fun x u ↦
    5 * (x 0 ^ 2 + x 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) +
      x 0 * (u 1 - u 0 + 5) + x 1 * (u 0 - u 1 + 3) := by rfl

@[simp, grind =]
theorem analytic4dObj_apply (x u : Fin 2 → ℝ) :
    analytic4dObj x u =
      5 * (x 0 ^ 2 + x 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) +
        x 0 * (u 1 - u 0 + 5) + x 1 * (u 0 - u 1 + 3) := by rfl

/-- Coupled constraint functions of the 4-dimensional analytical test case. -/
noncomputable def analytic4dConstraint (p : Fin 2) (x u : Fin 2 → ℝ) : ℝ :=
  match p with
  | 0 => -x 0 ^ 2 + 5 * x 1 - u 0 + u 1 ^ 2 - 1
  | 1 => (-x 0 ^ 2 + 5 * x 1 - u 0 + u 1 ^ 2 - 1) * (x 0 + 5) / 5 - u 0 - 1

theorem analytic4dConstraint_def (p : Fin 2) (x u : Fin 2 → ℝ) :
    analytic4dConstraint p x u = match p with
      | 0 => -x 0 ^ 2 + 5 * x 1 - u 0 + u 1 ^ 2 - 1
      | 1 => (-x 0 ^ 2 + 5 * x 1 - u 0 + u 1 ^ 2 - 1) * (x 0 + 5) / 5 - u 0 - 1 := by rfl

@[simp, grind =]
theorem analytic4dConstraint_zero (x u : Fin 2 → ℝ) :
    analytic4dConstraint 0 x u = -x 0 ^ 2 + 5 * x 1 - u 0 + u 1 ^ 2 - 1 := by rfl

@[simp, grind =]
theorem analytic4dConstraint_one (x u : Fin 2 → ℝ) :
    analytic4dConstraint 1 x u =
      (-x 0 ^ 2 + 5 * x 1 - u 0 + u 1 ^ 2 - 1) * (x 0 + 5) / 5 - u 0 - 1 := by rfl

/-- Explicit coupling relation expressing the second constraint of the 4-dimensional analytical
test case as an affine transformation of the first constraint. -/
theorem analytic4dConstraint_coupling (x u : Fin 2 → ℝ) :
    analytic4dConstraint 1 x u = analytic4dConstraint 0 x u * (x 0 + 5) / 5 - u 0 - 1 := by rfl

private lemma integral_coord_uniformBox4d {g : ℝ → ℝ} (hc : Continuous g) (i : Fin 2) :
    ∫ u, g (u i) ∂uniformBox4d = ∫ t, g t ∂TauCeti.Probability.uniformMeasure (-5) 5 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-5) 5) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [uniformBox4d_def]
  exact integral_comp_eval (i := i) hc.aestronglyMeasurable

private lemma integrable_coord_uniformBox4d {g : ℝ → ℝ} (hc : Continuous g) (i : Fin 2) :
    Integrable (fun u : Fin 2 → ℝ ↦ g (u i)) uniformBox4d := by
  rw [uniformBox4d_def]
  exact integrable_comp_eval (i := i)
    ((memLp_two_uniformMeasure_of_continuous hc).integrable one_le_two)

/-- Closed-form expected objective `z(x) = 5(x_0^2 + x_1^2) + 5 x_0 + 3 x_1 - 50 / 3` for the
4-dimensional analytical test case under `U ~ Uniform([-5, 5]^2)`. -/
theorem analytic4dObj_expected (x : Fin 2 → ℝ) :
    expectedObjective uniformBox4d analytic4dObj x =
      5 * (x 0 ^ 2 + x 1 ^ 2) + 5 * x 0 + 3 * x 1 - 50 / 3 := by
  let ν := TauCeti.Probability.uniformMeasure (-5) 5
  have hE1 : ∫ t : ℝ, t ∂ν = 0 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  have hE2 : ∫ t : ℝ, t ^ 2 ∂ν = 25 / 3 := by
    have h := integral_sub_pow_uniformMeasure (a := -5) (b := 5) (c := 0) (by norm_num) 2
    simpa using h.trans (by norm_num)
  have hi0 : Integrable (fun u : Fin 2 → ℝ ↦ u 0) uniformBox4d :=
    integrable_coord_uniformBox4d continuous_id 0
  have hi1 : Integrable (fun u : Fin 2 → ℝ ↦ u 1) uniformBox4d :=
    integrable_coord_uniformBox4d continuous_id 1
  have hi0sq : Integrable (fun u : Fin 2 → ℝ ↦ u 0 ^ 2) uniformBox4d :=
    integrable_coord_uniformBox4d (continuous_pow 2) 0
  have hi1sq : Integrable (fun u : Fin 2 → ℝ ↦ u 1 ^ 2) uniformBox4d :=
    integrable_coord_uniformBox4d (continuous_pow 2) 1
  let c : ℝ := 5 * (x 0 ^ 2 + x 1 ^ 2) + 5 * x 0 + 3 * x 1
  have hrewrite : (fun u : Fin 2 → ℝ ↦ analytic4dObj x u) =
      fun u ↦ (c - (u 0 ^ 2 + u 1 ^ 2)) + ((x 1 - x 0) * u 0 + (x 0 - x 1) * u 1) := by
    ext u; simp only [analytic4dObj_apply, c]; ring
  have h1 : ∫ u : Fin 2 → ℝ,
      ((c - (u 0 ^ 2 + u 1 ^ 2)) + ((x 1 - x 0) * u 0 + (x 0 - x 1) * u 1)) ∂uniformBox4d =
      ∫ u : Fin 2 → ℝ, (c - (u 0 ^ 2 + u 1 ^ 2)) ∂uniformBox4d +
        ∫ u : Fin 2 → ℝ, ((x 1 - x 0) * u 0 + (x 0 - x 1) * u 1) ∂uniformBox4d :=
    integral_add ((integrable_const c).sub (hi0sq.add hi1sq))
      ((hi0.const_mul (x 1 - x 0)).add (hi1.const_mul (x 0 - x 1)))
  have h2 : ∫ u : Fin 2 → ℝ, (c - (u 0 ^ 2 + u 1 ^ 2)) ∂uniformBox4d =
      ∫ _ : Fin 2 → ℝ, c ∂uniformBox4d -
        (∫ u : Fin 2 → ℝ, u 0 ^ 2 ∂uniformBox4d + ∫ u : Fin 2 → ℝ, u 1 ^ 2 ∂uniformBox4d) := by
    have hsub := integral_sub (integrable_const c) (hi0sq.add hi1sq)
    have hadd := integral_add hi0sq hi1sq
    exact hsub.trans (by rw [← hadd]; rfl)
  have h3 : ∫ u : Fin 2 → ℝ, ((x 1 - x 0) * u 0 + (x 0 - x 1) * u 1) ∂uniformBox4d =
      (x 1 - x 0) * ∫ u : Fin 2 → ℝ, u 0 ∂uniformBox4d +
        (x 0 - x 1) * ∫ u : Fin 2 → ℝ, u 1 ∂uniformBox4d := by
    rw [integral_add (hi0.const_mul (x 1 - x 0)) (hi1.const_mul (x 0 - x 1)),
      integral_const_mul, integral_const_mul]
  have hI0 : ∫ u : Fin 2 → ℝ, u 0 ∂uniformBox4d = ∫ t : ℝ, t ∂ν :=
    integral_coord_uniformBox4d continuous_id 0
  have hI1 : ∫ u : Fin 2 → ℝ, u 1 ∂uniformBox4d = ∫ t : ℝ, t ∂ν :=
    integral_coord_uniformBox4d continuous_id 1
  rw [expectedObjective_apply, hrewrite, h1, h2, h3, integral_const, probReal_univ, one_smul,
    integral_coord_uniformBox4d (continuous_pow 2) 0,
    integral_coord_uniformBox4d (continuous_pow 2) 1, hI0, hI1]
  change (c - (∫ t : ℝ, t ^ 2 ∂ν + ∫ t : ℝ, t ^ 2 ∂ν)) +
      ((x 1 - x 0) * ∫ t : ℝ, t ∂ν + (x 0 - x 1) * ∫ t : ℝ, t ∂ν) =
    5 * (x 0 ^ 2 + x 1 ^ 2) + 5 * x 0 + 3 * x 1 - 50 / 3
  rw [hE1, hE2]
  simp only [c]
  ring

private lemma uniformBox4d_box_eq_one :
    uniformBox4d (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-5 : ℝ) 5) = 1 := by
  rw [uniformBox4d_def, Measure.pi_pi, Fin.prod_univ_two]
  have h1 : TauCeti.Probability.uniformMeasure (-5) 5 (Set.Ioc (-5 : ℝ) 5) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  rw [h1, mul_one]

/-- At `x = ![5, -5]`, all realizations in `(-5, 5]^2` jointly satisfy both constraints of the
4-dimensional analytical test case, so `jointFeasibilityProb = 1`. -/
theorem jointFeasibilityProb_analytic4d_feasible_witness :
    jointFeasibilityProb uniformBox4d analytic4dConstraint ![5, -5] = 1 := by
  have hsub : (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-5 : ℝ) 5) ⊆
      jointSatisfiedEvent analytic4dConstraint ![5, -5] := by
    intro u hu p
    have hu0 : u 0 ∈ Set.Ioc (-5 : ℝ) 5 := hu 0 (Set.mem_univ 0)
    have hu1 : u 1 ∈ Set.Ioc (-5 : ℝ) 5 := hu 1 (Set.mem_univ 1)
    have hsq : u 1 ^ 2 ≤ 25 := by nlinarith [hu1.1, hu1.2]
    fin_cases p
    · change analytic4dConstraint 0 ![5, -5] u ≤ 0
      simp only [analytic4dConstraint_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith [hu0.1]
    · change analytic4dConstraint 1 ![5, -5] u ≤ 0
      simp only [analytic4dConstraint_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith [hu0.1]
  refine le_antisymm (jointFeasibilityProb_mem_Icc uniformBox4d analytic4dConstraint ![5, -5]).2 ?_
  rw [jointFeasibilityProb_apply]
  have hle : uniformBox4d.real (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-5 : ℝ) 5) ≤
      uniformBox4d.real (jointSatisfiedEvent analytic4dConstraint ![5, -5]) :=
    measureReal_mono hsub
  rw [Measure.real, uniformBox4d_box_eq_one, ENNReal.toReal_one] at hle
  exact hle

/-- Design point `x = ![5, -5] ∈ [-5, 5]^2` is feasible for the 4-dimensional analytical test case
at risk level `α = 1 / 20` (`1 - α = 0.95`). -/
theorem analytic4d_feasible_witness :
    (∀ i : Fin 2, (![5, -5] : Fin 2 → ℝ) i ∈ Set.Icc (-5 : ℝ) 5) ∧
      IsMeasureJCCFeasible uniformBox4d analytic4dConstraint (1 / 20) ![5, -5] := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [isMeasureJCCFeasible_iff, ← jointFeasibilityProb_apply,
      jointFeasibilityProb_analytic4d_feasible_witness]
    norm_num

/-- At `x = ![0, 5]`, no realization in `(-5, 5]^2` satisfies the first constraint of the
4-dimensional analytical test case, so `jointFeasibilityProb = 0`. -/
theorem jointFeasibilityProb_analytic4d_infeasible_witness :
    jointFeasibilityProb uniformBox4d analytic4dConstraint ![0, 5] = 0 := by
  let B : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-5 : ℝ) 5
  have hBmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hsub : jointSatisfiedEvent analytic4dConstraint ![0, 5] ⊆ Bᶜ := by
    intro u hu hB
    have hu0 : u 0 ∈ Set.Ioc (-5 : ℝ) 5 := hB 0 (Set.mem_univ 0)
    have hg0 : analytic4dConstraint 0 ![0, 5] u ≤ 0 := hu 0
    simp only [analytic4dConstraint_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hg0
    nlinarith [hu0.2]
  have hcompl : uniformBox4d.real Bᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hBmeas, Measure.real, uniformBox4d_box_eq_one,
      ENNReal.toReal_one, sub_self]
  refine le_antisymm ?_ measureReal_nonneg
  rw [jointFeasibilityProb_apply]
  exact (measureReal_mono hsub).trans_eq hcompl

/-- Design point `x = ![0, 5] ∈ [-5, 5]^2` is infeasible for the 4-dimensional analytical test case
at risk level `α = 1 / 20` (`1 - α = 0.95`). -/
theorem analytic4d_infeasible_witness :
    (∀ i : Fin 2, (![0, 5] : Fin 2 → ℝ) i ∈ Set.Icc (-5 : ℝ) 5) ∧
      ¬ IsMeasureJCCFeasible uniformBox4d analytic4dConstraint (1 / 20) ![0, 5] := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [isMeasureJCCFeasible_iff, ← jointFeasibilityProb_apply,
      jointFeasibilityProb_analytic4d_infeasible_witness]
    norm_num

end Analytic4D

/-! ### 27-dimensional rotor chance-constrained formulation (`d = 20, m = 7, l = 5, α = 0.1`) -/

section RotorFormulation

/-- Product uniform probability measure `U ~ Uniform(∏ i, [lb i, ub i])` on `Fin 7 → ℝ` for the
7 uncertain manufacturing, inflow, and operational parameters in the rotor design problem. -/
noncomputable def uniformBoxRotor (lb ub : Fin 7 → ℝ) : Measure (Fin 7 → ℝ) :=
  Measure.pi fun i : Fin 7 ↦ TauCeti.Probability.uniformMeasure (lb i) (ub i)

theorem uniformBoxRotor_def (lb ub : Fin 7 → ℝ) :
    uniformBoxRotor lb ub =
      Measure.pi fun i : Fin 7 ↦ TauCeti.Probability.uniformMeasure (lb i) (ub i) := by rfl

/-- When `lb i < ub i` for every `i : Fin 7`, `uniformBoxRotor lb ub` is a probability measure. -/
theorem isProbabilityMeasure_uniformBoxRotor {lb ub : Fin 7 → ℝ}
    (hlu : ∀ i : Fin 7, lb i < ub i) :
    IsProbabilityMeasure (uniformBoxRotor lb ub) := by
  have hcoord : ∀ i : Fin 7,
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (lb i) (ub i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hlu i)
  rw [uniformBoxRotor_def]
  infer_instance

/-- Joint 90%-reliability feasibility (`ℙ(g_p(x, U) ≤ 0, p = 1, ..., 5) ≥ 9 / 10`, i.e., `α = 1/10`)
for a 20-variable rotor design `x : Fin 20 → ℝ` and 5 aerodynamic constraints. -/
def IsRotorChanceFeasible (lb ub : Fin 7 → ℝ)
    (g : Fin 5 → (Fin 20 → ℝ) → (Fin 7 → ℝ) → ℝ) (x : Fin 20 → ℝ) : Prop :=
  IsMeasureJCCFeasible (uniformBoxRotor lb ub) g (1 / 10) x

theorem isRotorChanceFeasible_def (lb ub : Fin 7 → ℝ)
    (g : Fin 5 → (Fin 20 → ℝ) → (Fin 7 → ℝ) → ℝ) (x : Fin 20 → ℝ) :
    IsRotorChanceFeasible lb ub g x ↔
      IsMeasureJCCFeasible (uniformBoxRotor lb ub) g (1 / 10) x := by rfl

@[simp, grind =]
theorem isRotorChanceFeasible_iff_margin_nonpos (lb ub : Fin 7 → ℝ)
    (g : Fin 5 → (Fin 20 → ℝ) → (Fin 7 → ℝ) → ℝ) (x : Fin 20 → ℝ) :
    IsRotorChanceFeasible lb ub g x ↔
      chanceConstraintMargin (uniformBoxRotor lb ub) g (1 / 10) x ≤ 0 := by
  rw [isRotorChanceFeasible_def, chanceConstraintMargin_nonpos_iff]

/-- Equivalence between constrained minimizers of the 27-dimensional rotor chance-constrained
problem and its deterministic margin reformulation `c(x) ≤ 0` over `S_X : Set (Fin 20 → ℝ)`. -/
theorem isMinOn_rotor_iff_margin (lb ub : Fin 7 → ℝ)
    (f : (Fin 20 → ℝ) → (Fin 7 → ℝ) → ℝ)
    (g : Fin 5 → (Fin 20 → ℝ) → (Fin 7 → ℝ) → ℝ)
    (S_X : Set (Fin 20 → ℝ)) (x : Fin 20 → ℝ) :
    IsMinOn (expectedObjective (uniformBoxRotor lb ub) f)
        {y ∈ S_X | IsRotorChanceFeasible lb ub g y} x ↔
      IsMinOn (expectedObjective (uniformBoxRotor lb ub) f)
        {y ∈ S_X | chanceConstraintMargin (uniformBoxRotor lb ub) g (1 / 10) y ≤ 0} x :=
  isMinOn_pbDef_iff_newProblem (uniformBoxRotor lb ub) f g (1 / 10) S_X x

end RotorFormulation

end Papers.arxiv_2204_00527
