module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Jiao-Jiao Gu, Kang Wang, "The
   expected values and limiting behaviours for the Gutman index, Schultz index, multiplicative
   degree-Kirchhoff index and additive degree-kirchhoff index of a random cyclooctane chain",
   arXiv:2203.12923, https://arxiv.org/abs/2203.12923. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12923.CyclooctaneChain

/-!
# Multiplicative and Additive Degree-Kirchhoff Indices of Random Cyclooctane Chains

This module formalizes under standard Lean axioms Section 4 of `arXiv:2203.12923v1`, establishing
the exact stochastic recurrences, expected values, explicit quintic variance formulas, and
asymptotic normality (in distribution and in uniform Kolmogorov–Smirnov supremum norm) for the
multiplicative degree-Kirchhoff index `Kf*(COC_n)` and the additive degree-Kirchhoff index
`Kf+(COC_n)` of a random cyclooctane chain.

## Main declarations

* `Papers.arxiv_2203_12923.mulDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.addDegreeKirchhoffChain`: random multiplicative and additive
  degree-Kirchhoff index observables on `cyclooctaneChain ξ n ω`, with base values at `n = 0, 1, 2`.
* `Papers.arxiv_2203_12923.mulKirchhoffAuxP`, `Papers.arxiv_2203_12923.addKirchhoffAuxQ`:
  attachment-rooted resistance auxiliary processes `P_n` and `Q_n`, vertex-sum forms, and `n = 1`
  base values (`378` and `357`).
* `Papers.arxiv_2203_12923.mulKirchhoffWeightU`, `Papers.arxiv_2203_12923.mulKirchhoffWeightV`,
  `Papers.arxiv_2203_12923.mulKirchhoffStepU`, `Papers.arxiv_2203_12923.mulKirchhoffStepV`,
  `Papers.arxiv_2203_12923.addKirchhoffWeightU`, `Papers.arxiv_2203_12923.addKirchhoffWeightV`,
  `Papers.arxiv_2203_12923.addKirchhoffStepU`, `Papers.arxiv_2203_12923.addKirchhoffStepV`:
  four-way step weight vectors and linear combinations in `choiceIndicator`.
* `Papers.arxiv_2203_12923.mulDegreeKirchhoffChain_succ`,
  `Papers.arxiv_2203_12923.mulKirchhoffAuxP_mul_choiceIndicator_zero`,
  `Papers.arxiv_2203_12923.mulKirchhoffAuxP_mul_choiceIndicator_one`,
  `Papers.arxiv_2203_12923.mulKirchhoffAuxP_mul_choiceIndicator_two`,
  `Papers.arxiv_2203_12923.mulKirchhoffAuxP_mul_choiceIndicator_three`,
  `Papers.arxiv_2203_12923.mulKirchhoffAuxP_step`,
  `Papers.arxiv_2203_12923.mulDegreeKirchhoffChain_eq_doubleSum`,
  `Papers.arxiv_2203_12923.expected_mulDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.mulKirchhoffSigmaSq`,
  `Papers.arxiv_2203_12923.mulKirchhoffSigmaTildeSq`,
  `Papers.arxiv_2203_12923.mulKirchhoffCovR`,
  `Papers.arxiv_2203_12923.variance_mulDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.variance_mulDegreeKirchhoffChain_pos`,
  `Papers.arxiv_2203_12923.tendstoInDistribution_mulDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.asymptoticNormality_mulDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.mulDegreeKirchhoffChain_variance_and_asymptoticNormality`: recurrences,
  cubic expectation, step moments, quintic variance, strict positivity, and asymptotic normality for
  `Kf*(COC_n)`.
* `Papers.arxiv_2203_12923.addDegreeKirchhoffChain_succ`,
  `Papers.arxiv_2203_12923.addKirchhoffAuxQ_mul_choiceIndicator_zero`,
  `Papers.arxiv_2203_12923.addKirchhoffAuxQ_mul_choiceIndicator_one`,
  `Papers.arxiv_2203_12923.addKirchhoffAuxQ_mul_choiceIndicator_two`,
  `Papers.arxiv_2203_12923.addKirchhoffAuxQ_mul_choiceIndicator_three`,
  `Papers.arxiv_2203_12923.addKirchhoffAuxQ_step`,
  `Papers.arxiv_2203_12923.addDegreeKirchhoffChain_eq_doubleSum`,
  `Papers.arxiv_2203_12923.expected_addDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.addKirchhoffSigmaSq`,
  `Papers.arxiv_2203_12923.addKirchhoffSigmaTildeSq`,
  `Papers.arxiv_2203_12923.addKirchhoffCovR`,
  `Papers.arxiv_2203_12923.variance_addDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.variance_addDegreeKirchhoffChain_pos`,
  `Papers.arxiv_2203_12923.tendstoInDistribution_addDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.asymptoticNormality_addDegreeKirchhoffChain`,
  `Papers.arxiv_2203_12923.addDegreeKirchhoffChain_variance_and_asymptoticNormality`: recurrences,
  cubic expectation, step moments, quintic variance, strict positivity, and asymptotic normality for
  `Kf+(COC_n)`.
* `Papers.arxiv_2203_12923.degree_kirchhoff_quarter_nonvacuity`: simultaneous intended-domain
  instantiation of all expectations, variances, strict variance positivity at `n = 3`, and
  Kolmogorov–Smirnov normal limits on `canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) _`.

## Source correspondence

* `Manuscript.tex`, Section 4 (lines 677–681): cited `[a29,
  Theorem 3]` proved directly as `expected_mulDegreeKirchhoffChain` and
  `expected_mulDegreeKirchhoffChain_of_hypothesis1`.
* `Manuscript.tex`, Section 4, Theorem 4.1 & proof (lines 687–775):
  Eq. (4.22) (`mulDegreeKirchhoffChain_succ`), Facts 4.1.1–4.1.4
  (`mulKirchhoffAuxP_mul_choiceIndicator_zero` through `_three`), step recurrence
  (`mulKirchhoffAuxP_step`), Eq. (4.23) (`mulDegreeKirchhoffChain_eq_doubleSum`), step moments
  (`variance_mulKirchhoffStepU`, `variance_mulKirchhoffStepV`,
  `covariance_mulKirchhoffStepU_mulKirchhoffStepV`), `variance_mulDegreeKirchhoffChain`,
  `asymptoticNormality_mulDegreeKirchhoffChain`, and
  `mulDegreeKirchhoffChain_variance_and_asymptoticNormality`.
* `Manuscript.tex`, Section 4 (lines 776–780): cited `[a29,
  Theorem 5]` proved directly as `expected_addDegreeKirchhoffChain` and
  `expected_addDegreeKirchhoffChain_of_hypothesis1`.
* `Manuscript.tex`, Section 4, Theorem 4.2 & proof (lines 784–866):
  Eq. (4.24) (`addDegreeKirchhoffChain_succ`), Facts 4.2.1–4.2.4
  (`addKirchhoffAuxQ_mul_choiceIndicator_zero` through `_three`), step recurrence
  (`addKirchhoffAuxQ_step`), Eq. (4.25) (`addDegreeKirchhoffChain_eq_doubleSum`), step moments
  (`variance_addKirchhoffStepU`, `variance_addKirchhoffStepV`,
  `covariance_addKirchhoffStepU_addKirchhoffStepV`), `variance_addDegreeKirchhoffChain`,
  `asymptoticNormality_addDegreeKirchhoffChain`, and
  `addDegreeKirchhoffChain_variance_and_asymptoticNormality`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2203_12923

/-! ### 1. Random Degree-Kirchhoff Observables, Auxiliary Processes, and Step Weights -/

section ObservablesAndStepWeights

/-- Multiplicative degree-Kirchhoff index `Kf*(COC_n(ω))` of the random cyclooctane chain of `n`
octagons driven by `ξ : ℕ → Ω → Fin 4`. -/
noncomputable def mulDegreeKirchhoffChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  mulDegreeKirchhoffIndex (cyclooctaneChain ξ n ω)

/-- Definitional unfolding of `mulDegreeKirchhoffChain`. -/
theorem mulDegreeKirchhoffChain_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    mulDegreeKirchhoffChain ξ n ω = mulDegreeKirchhoffIndex (cyclooctaneChain ξ n ω) := by rfl

/-- `mulDegreeKirchhoffChain` vanishes on the empty `0`-octagon chain. -/
@[simp, grind =] theorem mulDegreeKirchhoffChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulDegreeKirchhoffChain ξ 0 ω = 0 := by
  rw [mulDegreeKirchhoffChain_def, mulDegreeKirchhoffIndex_cyclooctaneChain_zero]

/-- Deterministic base value `mulDegreeKirchhoffChain ξ 1 ω = 168` on a single octagon `COC_1`. -/
theorem mulDegreeKirchhoffChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulDegreeKirchhoffChain ξ 1 ω = 168 := by
  rw [mulDegreeKirchhoffChain_def, mulDegreeKirchhoffIndex_cyclooctaneChain_one]

/-- Deterministic value `mulDegreeKirchhoffChain ξ 2 ω = 1381` on `COC_2`. -/
theorem mulDegreeKirchhoffChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulDegreeKirchhoffChain ξ 2 ω = 1381 := by
  rw [mulDegreeKirchhoffChain_def, mulDegreeKirchhoffIndex_cyclooctaneChain_two]

/-- Additive degree-Kirchhoff index `Kf+(COC_n(ω))` of the random cyclooctane chain of `n`
octagons driven by `ξ : ℕ → Ω → Fin 4`. -/
noncomputable def addDegreeKirchhoffChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  addDegreeKirchhoffIndex (cyclooctaneChain ξ n ω)

/-- Definitional unfolding of `addDegreeKirchhoffChain`. -/
theorem addDegreeKirchhoffChain_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    addDegreeKirchhoffChain ξ n ω = addDegreeKirchhoffIndex (cyclooctaneChain ξ n ω) := by rfl

/-- `addDegreeKirchhoffChain` vanishes on the empty `0`-octagon chain. -/
@[simp, grind =] theorem addDegreeKirchhoffChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addDegreeKirchhoffChain ξ 0 ω = 0 := by
  rw [addDegreeKirchhoffChain_def, addDegreeKirchhoffIndex_cyclooctaneChain_zero]

/-- Deterministic base value `addDegreeKirchhoffChain ξ 1 ω = 168` on a single octagon `COC_1`. -/
theorem addDegreeKirchhoffChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addDegreeKirchhoffChain ξ 1 ω = 168 := by
  rw [addDegreeKirchhoffChain_def, addDegreeKirchhoffIndex_cyclooctaneChain_one]

/-- Deterministic value `addDegreeKirchhoffChain ξ 2 ω = 1322` on `COC_2`. -/
theorem addDegreeKirchhoffChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addDegreeKirchhoffChain ξ 2 ω = 1322 := by
  rw [addDegreeKirchhoffChain_def, addDegreeKirchhoffIndex_cyclooctaneChain_two]

/-- Attachment-rooted auxiliary process `P_n(ω) = 18 * ∑_{v ∈ V(COC_n)} deg(v) r(u_n, v)` for the
multiplicative degree-Kirchhoff index of `cyclooctaneChain ξ n ω`. -/
noncomputable def mulKirchhoffAuxP {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  18 * rootedDegResSum n (chainOffsets ξ ω)

/-- Definitional unfolding of `mulKirchhoffAuxP`. -/
theorem mulKirchhoffAuxP_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω = 18 * rootedDegResSum n (chainOffsets ξ ω) := by rfl

/-- `mulKirchhoffAuxP` vanishes at `n = 0`. -/
@[simp, grind =] theorem mulKirchhoffAuxP_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulKirchhoffAuxP ξ 0 ω = 0 := by rw [mulKirchhoffAuxP_def, rootedDegResSum_zero, mul_zero]

/-- Deterministic base value `mulKirchhoffAuxP ξ 1 ω = 378` on `COC_1`. -/
theorem mulKirchhoffAuxP_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulKirchhoffAuxP ξ 1 ω = 378 := by rw [mulKirchhoffAuxP_def, rootedDegResSum_one]; norm_num

/-- Vertex-sum representation of `mulKirchhoffAuxP ξ n ω` (`1 ≤ n`) via vertex degrees and unit
effective resistances to `attachVertex ξ n hn ω`. -/
theorem mulKirchhoffAuxP_eq_sum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω =
      18 * ∑ v : Fin n × Fin 8,
        ((cyclooctaneChain ξ n ω).degree v : ℝ) *
          (cyclooctaneChain ξ n ω).effectiveResistance 1 v (attachVertex ξ n hn ω) := by
  rw [mulKirchhoffAuxP_def, rootedDegResSum_eq_sum hn]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.ncard_neighborSet, cyclooctaneChain_def, attachVertex_def]

/-- Attachment-rooted auxiliary process `Q_n(ω) = ∑_{v ∈ V(COC_n)} (18 + 8 deg(v)) r(u_n, v)` for
the additive degree-Kirchhoff index of `cyclooctaneChain ξ n ω`. -/
noncomputable def addKirchhoffAuxQ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  8 * rootedDegResSum n (chainOffsets ξ ω) + 18 * rootedResSum n (chainOffsets ξ ω)

/-- Definitional unfolding of `addKirchhoffAuxQ`. -/
theorem addKirchhoffAuxQ_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω =
      8 * rootedDegResSum n (chainOffsets ξ ω) + 18 * rootedResSum n (chainOffsets ξ ω) := by rfl

/-- `addKirchhoffAuxQ` vanishes at `n = 0`. -/
@[simp, grind =] theorem addKirchhoffAuxQ_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addKirchhoffAuxQ ξ 0 ω = 0 := by
  rw [addKirchhoffAuxQ_def, rootedDegResSum_zero, rootedResSum_zero]; norm_num

/-- Deterministic base value `addKirchhoffAuxQ ξ 1 ω = 357` on `COC_1`. -/
theorem addKirchhoffAuxQ_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addKirchhoffAuxQ ξ 1 ω = 357 := by
  rw [addKirchhoffAuxQ_def, rootedDegResSum_one, rootedResSum_one]; norm_num

/-- Vertex-sum representation of `addKirchhoffAuxQ ξ n ω` (`1 ≤ n`) via `(18 + 8 deg(v))` and unit
effective resistances to `attachVertex ξ n hn ω`. -/
theorem addKirchhoffAuxQ_eq_sum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω =
      ∑ v : Fin n × Fin 8,
        (18 + 8 * ((cyclooctaneChain ξ n ω).degree v : ℝ)) *
          (cyclooctaneChain ξ n ω).effectiveResistance 1 v (attachVertex ξ n hn ω) := by
  rw [addKirchhoffAuxQ_def, rootedDegResSum_eq_sum hn, rootedResSum_eq_sum hn,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.ncard_neighborSet, cyclooctaneChain_def, attachVertex_def]; ring

/-- Four-way leading step-weight vector `(1215 / 2, 810, 1863 / 2, 972)` for `mulKirchhoffAuxP`. -/
noncomputable def mulKirchhoffWeightU : Fin 4 → ℝ
  | 0 => 1215 / 2 | 1 => 810 | 2 => 1863 / 2 | 3 => 972

/-- Definitional unfolding of `mulKirchhoffWeightU`. -/
theorem mulKirchhoffWeightU_def (i : Fin 4) :
    mulKirchhoffWeightU i =
      match i with | 0 => 1215 / 2 | 1 => 810 | 2 => 1863 / 2 | 3 => 972 := by rfl

/-- Evaluation of `mulKirchhoffWeightU` at `0`. -/
@[simp, grind =] theorem mulKirchhoffWeightU_zero : mulKirchhoffWeightU 0 = 1215 / 2 := by rfl
/-- Evaluation of `mulKirchhoffWeightU` at `1`. -/
@[simp, grind =] theorem mulKirchhoffWeightU_one : mulKirchhoffWeightU 1 = 810 := by rfl
/-- Evaluation of `mulKirchhoffWeightU` at `2`. -/
@[simp, grind =] theorem mulKirchhoffWeightU_two : mulKirchhoffWeightU 2 = 1863 / 2 := by rfl
/-- Evaluation of `mulKirchhoffWeightU` at `3`. -/
@[simp, grind =] theorem mulKirchhoffWeightU_three : mulKirchhoffWeightU 3 = 972 := by rfl

/-- Four-way offset step-weight vector `(495 / 2, 450, 1143 / 2, 612)` for `mulKirchhoffAuxP`. -/
noncomputable def mulKirchhoffWeightV : Fin 4 → ℝ
  | 0 => 495 / 2 | 1 => 450 | 2 => 1143 / 2 | 3 => 612

/-- Definitional unfolding of `mulKirchhoffWeightV`. -/
theorem mulKirchhoffWeightV_def (i : Fin 4) :
    mulKirchhoffWeightV i =
      match i with | 0 => 495 / 2 | 1 => 450 | 2 => 1143 / 2 | 3 => 612 := by rfl

/-- Evaluation of `mulKirchhoffWeightV` at `0`. -/
@[simp, grind =] theorem mulKirchhoffWeightV_zero : mulKirchhoffWeightV 0 = 495 / 2 := by rfl
/-- Evaluation of `mulKirchhoffWeightV` at `1`. -/
@[simp, grind =] theorem mulKirchhoffWeightV_one : mulKirchhoffWeightV 1 = 450 := by rfl
/-- Evaluation of `mulKirchhoffWeightV` at `2`. -/
@[simp, grind =] theorem mulKirchhoffWeightV_two : mulKirchhoffWeightV 2 = 1143 / 2 := by rfl
/-- Evaluation of `mulKirchhoffWeightV` at `3`. -/
@[simp, grind =] theorem mulKirchhoffWeightV_three : mulKirchhoffWeightV 3 = 612 := by rfl

/-- Multiplicative degree-Kirchhoff leading step linear combination `Û_n(ω)` at step `n`. -/
noncomputable def mulKirchhoffStepU {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ mulKirchhoffWeightU n ω

/-- Definitional unfolding of `mulKirchhoffStepU`. -/
theorem mulKirchhoffStepU_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    mulKirchhoffStepU ξ n ω = stepLinComb ξ mulKirchhoffWeightU n ω := by rfl

/-- Explicit expansion of `mulKirchhoffStepU ξ n ω` in `choiceIndicator ξ n i ω`. -/
theorem mulKirchhoffStepU_eq_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    mulKirchhoffStepU ξ n ω =
      (1215 / 2 : ℝ) * choiceIndicator ξ n 0 ω + 810 * choiceIndicator ξ n 1 ω +
        (1863 / 2 : ℝ) * choiceIndicator ξ n 2 ω + 972 * choiceIndicator ξ n 3 ω := by
  rw [mulKirchhoffStepU_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [mulKirchhoffWeightU_zero, mulKirchhoffWeightU_one, mulKirchhoffWeightU_two,
    mulKirchhoffWeightU_three]

/-- Multiplicative degree-Kirchhoff offset step linear combination `V̂_n(ω)` at step `n`. -/
noncomputable def mulKirchhoffStepV {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ mulKirchhoffWeightV n ω

/-- Definitional unfolding of `mulKirchhoffStepV`. -/
theorem mulKirchhoffStepV_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    mulKirchhoffStepV ξ n ω = stepLinComb ξ mulKirchhoffWeightV n ω := by rfl

/-- Explicit expansion of `mulKirchhoffStepV ξ n ω` in `choiceIndicator ξ n i ω`. -/
theorem mulKirchhoffStepV_eq_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    mulKirchhoffStepV ξ n ω =
      (495 / 2 : ℝ) * choiceIndicator ξ n 0 ω + 450 * choiceIndicator ξ n 1 ω +
        (1143 / 2 : ℝ) * choiceIndicator ξ n 2 ω + 612 * choiceIndicator ξ n 3 ω := by
  rw [mulKirchhoffStepV_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [mulKirchhoffWeightV_zero, mulKirchhoffWeightV_one, mulKirchhoffWeightV_two,
    mulKirchhoffWeightV_three]

/-- Four-way leading step-weight vector `(540, 720, 828, 864)` for `addKirchhoffAuxQ`. -/
def addKirchhoffWeightU : Fin 4 → ℝ | 0 => 540 | 1 => 720 | 2 => 828 | 3 => 864

/-- Definitional unfolding of `addKirchhoffWeightU`. -/
theorem addKirchhoffWeightU_def (i : Fin 4) :
    addKirchhoffWeightU i = match i with | 0 => 540 | 1 => 720 | 2 => 828 | 3 => 864 := by rfl

/-- Evaluation of `addKirchhoffWeightU` at `0`. -/
@[simp, grind =] theorem addKirchhoffWeightU_zero : addKirchhoffWeightU 0 = 540 := by rfl
/-- Evaluation of `addKirchhoffWeightU` at `1`. -/
@[simp, grind =] theorem addKirchhoffWeightU_one : addKirchhoffWeightU 1 = 720 := by rfl
/-- Evaluation of `addKirchhoffWeightU` at `2`. -/
@[simp, grind =] theorem addKirchhoffWeightU_two : addKirchhoffWeightU 2 = 828 := by rfl
/-- Evaluation of `addKirchhoffWeightU` at `3`. -/
@[simp, grind =] theorem addKirchhoffWeightU_three : addKirchhoffWeightU 3 = 864 := by rfl

/-- Four-way offset step-weight vector `(191, 371, 479, 515)` for `addKirchhoffAuxQ`. -/
def addKirchhoffWeightV : Fin 4 → ℝ | 0 => 191 | 1 => 371 | 2 => 479 | 3 => 515

/-- Definitional unfolding of `addKirchhoffWeightV`. -/
theorem addKirchhoffWeightV_def (i : Fin 4) :
    addKirchhoffWeightV i = match i with | 0 => 191 | 1 => 371 | 2 => 479 | 3 => 515 := by rfl

/-- Evaluation of `addKirchhoffWeightV` at `0`. -/
@[simp, grind =] theorem addKirchhoffWeightV_zero : addKirchhoffWeightV 0 = 191 := by rfl
/-- Evaluation of `addKirchhoffWeightV` at `1`. -/
@[simp, grind =] theorem addKirchhoffWeightV_one : addKirchhoffWeightV 1 = 371 := by rfl
/-- Evaluation of `addKirchhoffWeightV` at `2`. -/
@[simp, grind =] theorem addKirchhoffWeightV_two : addKirchhoffWeightV 2 = 479 := by rfl
/-- Evaluation of `addKirchhoffWeightV` at `3`. -/
@[simp, grind =] theorem addKirchhoffWeightV_three : addKirchhoffWeightV 3 = 515 := by rfl

/-- Additive degree-Kirchhoff leading step linear combination `Ũ_n(ω)` at step `n`. -/
def addKirchhoffStepU {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ addKirchhoffWeightU n ω

/-- Definitional unfolding of `addKirchhoffStepU`. -/
theorem addKirchhoffStepU_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    addKirchhoffStepU ξ n ω = stepLinComb ξ addKirchhoffWeightU n ω := by rfl

/-- Explicit expansion of `addKirchhoffStepU ξ n ω` in `choiceIndicator ξ n i ω`. -/
theorem addKirchhoffStepU_eq_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    addKirchhoffStepU ξ n ω =
      540 * choiceIndicator ξ n 0 ω + 720 * choiceIndicator ξ n 1 ω +
        828 * choiceIndicator ξ n 2 ω + 864 * choiceIndicator ξ n 3 ω := by
  rw [addKirchhoffStepU_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [addKirchhoffWeightU_zero, addKirchhoffWeightU_one, addKirchhoffWeightU_two,
    addKirchhoffWeightU_three]

/-- Additive degree-Kirchhoff offset step linear combination `Ṽ_n(ω)` at step `n`. -/
def addKirchhoffStepV {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ addKirchhoffWeightV n ω

/-- Definitional unfolding of `addKirchhoffStepV`. -/
theorem addKirchhoffStepV_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    addKirchhoffStepV ξ n ω = stepLinComb ξ addKirchhoffWeightV n ω := by rfl

/-- Explicit expansion of `addKirchhoffStepV ξ n ω` in `choiceIndicator ξ n i ω`. -/
theorem addKirchhoffStepV_eq_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    addKirchhoffStepV ξ n ω =
      191 * choiceIndicator ξ n 0 ω + 371 * choiceIndicator ξ n 1 ω +
        479 * choiceIndicator ξ n 2 ω + 515 * choiceIndicator ξ n 3 ω := by
  rw [addKirchhoffStepV_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [addKirchhoffWeightV_zero, addKirchhoffWeightV_one, addKirchhoffWeightV_two,
    addKirchhoffWeightV_three]

private lemma sum_Icc_one_pred_succ_real (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ b ∈ Finset.Icc 1 n, f b = (∑ b ∈ Finset.Icc 1 (n - 1), f b) + f n := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; lia
  rw [hIcc, Finset.sum_insert hnot, add_comm]

private lemma doubleSum_Icc_eq_weightedSum (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 (a - 1), g b) =
      ∑ b ∈ Finset.Icc 1 (n - 2), ((n : ℝ) - (b : ℝ) - 1) * g b := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · simp
  · rw [Nat.add_sub_cancel, sum_Icc_one_pred_succ_real _ hm, ih]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · have hm1 : 1 ≤ m - 1 := by lia
      have htop : m + 1 - 2 = m - 1 := by lia
      have hsub : m - 1 - 1 = m - 2 := by lia
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm
      have hsplit : ∑ b ∈ Finset.Icc 1 (m - 1), g b =
          (∑ b ∈ Finset.Icc 1 (m - 2), g b) + g (m - 1) := by
        simpa only [hsub] using sum_Icc_one_pred_succ_real g hm1
      rw [hsplit, htop, sum_Icc_one_pred_succ_real _ hm1, hsub, ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        push_cast; ring
      · rw [hcast]; push_cast; ring

end ObservablesAndStepWeights

/-! ### 2. Multiplicative Degree-Kirchhoff Index (`Kf*(COC_n)`) -/

section MultiplicativeDegreeKirchhoff

/-- One-step recurrence `Kf*(COC_{n+1}) = Kf*(COC_n) + P_n + 684 n + 151` (`1 ≤ n`). -/
theorem mulDegreeKirchhoffChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    mulDegreeKirchhoffChain ξ (n + 1) ω =
      mulDegreeKirchhoffChain ξ n ω + mulKirchhoffAuxP ξ n ω + 684 * (n : ℝ) + 151 := by
  rw [mulDegreeKirchhoffChain_def, mulDegreeKirchhoffChain_def, mulKirchhoffAuxP_def,
    mulDegreeKirchhoffIndex_cyclooctaneChain_succ ξ hn ω]

private lemma mulKirchhoffAuxP_mul_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (i : Fin 4) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω * choiceIndicator ξ n i ω =
      (mulKirchhoffAuxP ξ (n - 1) ω + mulKirchhoffWeightU i * (n : ℝ) -
        mulKirchhoffWeightV i) * choiceIndicator ξ n i ω := by
  by_cases h : ξ n ω = i
  · rw [choiceIndicator_of_eq h, mul_one, mul_one, mulKirchhoffAuxP_def, mulKirchhoffAuxP_def,
      rootedDegResSum_chainOffsets_step ξ hn ω, h]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_zero,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_one,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_two,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_three,
        mulKirchhoffWeightU_zero, mulKirchhoffWeightU_one, mulKirchhoffWeightU_two,
        mulKirchhoffWeightU_three, mulKirchhoffWeightV_zero, mulKirchhoffWeightV_one,
        mulKirchhoffWeightV_two, mulKirchhoffWeightV_three] <;> ring
  · rw [choiceIndicator_of_ne h, mul_zero, mul_zero]

/-- Branch identity `P_n Z_n^1 = (P_{n-1} + (1215 / 2) n - 495 / 2) Z_n^1` (`2 ≤ n`). -/
theorem mulKirchhoffAuxP_mul_choiceIndicator_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω * choiceIndicator ξ n 0 ω =
      (mulKirchhoffAuxP ξ (n - 1) ω + (1215 / 2 : ℝ) * (n : ℝ) - 495 / 2) *
        choiceIndicator ξ n 0 ω := by
  simpa only [mulKirchhoffWeightU_zero, mulKirchhoffWeightV_zero] using
    mulKirchhoffAuxP_mul_choiceIndicator ξ hn 0 ω

/-- Branch identity `P_n Z_n^2 = (P_{n-1} + 810 n - 450) Z_n^2` (`2 ≤ n`). -/
theorem mulKirchhoffAuxP_mul_choiceIndicator_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω * choiceIndicator ξ n 1 ω =
      (mulKirchhoffAuxP ξ (n - 1) ω + 810 * (n : ℝ) - 450) * choiceIndicator ξ n 1 ω := by
  simpa only [mulKirchhoffWeightU_one, mulKirchhoffWeightV_one] using
    mulKirchhoffAuxP_mul_choiceIndicator ξ hn 1 ω

/-- Branch identity `P_n Z_n^3 = (P_{n-1} + (1863 / 2) n - 1143 / 2) Z_n^3` (`2 ≤ n`). -/
theorem mulKirchhoffAuxP_mul_choiceIndicator_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω * choiceIndicator ξ n 2 ω =
      (mulKirchhoffAuxP ξ (n - 1) ω + (1863 / 2 : ℝ) * (n : ℝ) - 1143 / 2) *
        choiceIndicator ξ n 2 ω := by
  simpa only [mulKirchhoffWeightU_two, mulKirchhoffWeightV_two] using
    mulKirchhoffAuxP_mul_choiceIndicator ξ hn 2 ω

/-- Branch identity `P_n Z_n^4 = (P_{n-1} + 972 n - 612) Z_n^4` (`2 ≤ n`). -/
theorem mulKirchhoffAuxP_mul_choiceIndicator_three {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω * choiceIndicator ξ n 3 ω =
      (mulKirchhoffAuxP ξ (n - 1) ω + 972 * (n : ℝ) - 612) * choiceIndicator ξ n 3 ω := by
  simpa only [mulKirchhoffWeightU_three, mulKirchhoffWeightV_three] using
    mulKirchhoffAuxP_mul_choiceIndicator ξ hn 3 ω

/-- First-order difference equation `P_n = P_{n-1} + n Û_n - V̂_n` (`2 ≤ n`). -/
theorem mulKirchhoffAuxP_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    mulKirchhoffAuxP ξ n ω =
      mulKirchhoffAuxP ξ (n - 1) ω + (n : ℝ) * mulKirchhoffStepU ξ n ω -
        mulKirchhoffStepV ξ n ω := by
  have h1 := sum_choiceIndicator ξ n ω
  calc mulKirchhoffAuxP ξ n ω
      = mulKirchhoffAuxP ξ n ω * ∑ i : Fin 4, choiceIndicator ξ n i ω := by rw [h1, mul_one]
    _ = ∑ i : Fin 4, mulKirchhoffAuxP ξ n ω * choiceIndicator ξ n i ω := Finset.mul_sum _ _ _
    _ = ∑ i : Fin 4, (mulKirchhoffAuxP ξ (n - 1) ω + mulKirchhoffWeightU i * (n : ℝ) -
          mulKirchhoffWeightV i) * choiceIndicator ξ n i ω :=
        Finset.sum_congr rfl fun i _ ↦ mulKirchhoffAuxP_mul_choiceIndicator ξ hn i ω
    _ = mulKirchhoffAuxP ξ (n - 1) ω + (n : ℝ) * mulKirchhoffStepU ξ n ω -
          mulKirchhoffStepV ξ n ω := by
        rw [mulKirchhoffStepU_def, mulKirchhoffStepV_def, stepLinComb_def, stepLinComb_def]
        simp only [Fin.sum_univ_four] at h1 ⊢
        linear_combination mulKirchhoffAuxP ξ (n - 1) ω * h1

/-- Telescoping double-sum representation of `mulDegreeKirchhoffChain ξ n ω` (`1 ≤ n`). -/
theorem mulDegreeKirchhoffChain_eq_doubleSum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    mulDegreeKirchhoffChain ξ n ω =
      mulDegreeKirchhoffChain ξ 1 ω +
        (∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 (a - 1),
          (((b : ℝ) + 1) * mulKirchhoffStepU ξ (b + 1) ω - mulKirchhoffStepV ξ (b + 1) ω)) +
        ((n : ℝ) - 1) * mulKirchhoffAuxP ξ 1 ω +
        ∑ a ∈ Finset.Icc 1 (n - 1), (684 * (a : ℝ) + 151) := by
  have hrec := eq_doubleSum_of_chainRecurrence (mulDegreeKirchhoffChain_one ξ)
    (mulKirchhoffAuxP_one ξ) (fun m hm ↦ mulDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω' ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω') hn ω
  have hswap := doubleSum_Icc_eq_weightedSum
    (fun b ↦ ((b : ℝ) + 1) * stepLinComb ξ mulKirchhoffWeightU (b + 1) ω -
      stepLinComb ξ mulKirchhoffWeightV (b + 1) ω) hn
  simp only [mulKirchhoffStepU_def, mulKirchhoffStepV_def]
  rw [hrec, ← hswap, mulDegreeKirchhoffChain_one, mulKirchhoffAuxP_one]; ring

/-- Expected value of `mulKirchhoffAuxP ξ n` (`1 ≤ n`) under `HasStepDist`. -/
theorem expected_mulKirchhoffAuxP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, mulKirchhoffAuxP ξ n ω ∂P =
      18 * (27 - (81 / 8 : ℝ) * p₁ - (9 / 2 : ℝ) * p₂ - (9 / 8 : ℝ) * p₃) * (n : ℝ) ^ 2 +
        18 * ((81 / 8 : ℝ) * p₁ + (9 / 2 : ℝ) * p₂ + (9 / 8 : ℝ) * p₃ - 7) * (n : ℝ) + 18 := by
  rw [integral_aux_of_chainRecurrence hstep (mulKirchhoffAuxP_one ξ)
    (fun m hm ω ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω) hn, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    mulKirchhoffWeightU_zero, mulKirchhoffWeightU_one, mulKirchhoffWeightU_two,
    mulKirchhoffWeightU_three, mulKirchhoffWeightV_zero, mulKirchhoffWeightV_one,
    mulKirchhoffWeightV_two, mulKirchhoffWeightV_three]; ring

/-- Closed-form cubic expected value of `mulDegreeKirchhoffChain ξ n` (`1 ≤ n`) on a probability
space satisfying `HasStepDist P ξ p₁ p₂ p₃`. -/
theorem expected_mulDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, mulDegreeKirchhoffChain ξ n ω ∂P =
      6 * (27 - (81 / 8 : ℝ) * p₁ - (9 / 2 : ℝ) * p₂ - (9 / 8 : ℝ) * p₃) * (n : ℝ) ^ 3 +
        18 * (2 + (81 / 8 : ℝ) * p₁ + (9 / 2 : ℝ) * p₂ + (9 / 8 : ℝ) * p₃) * (n : ℝ) ^ 2 -
        12 * (29 / 12 + (81 / 8 : ℝ) * p₁ + (9 / 2 : ℝ) * p₂ + (9 / 8 : ℝ) * p₃) * (n : ℝ) -
        1 := by
  rw [integral_of_chainRecurrence hstep (mulDegreeKirchhoffChain_one ξ) (mulKirchhoffAuxP_one ξ)
    (fun m hm ↦ mulDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω) hn, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    mulKirchhoffWeightU_zero, mulKirchhoffWeightU_one, mulKirchhoffWeightU_two,
    mulKirchhoffWeightU_three, mulKirchhoffWeightV_zero, mulKirchhoffWeightV_one,
    mulKirchhoffWeightV_two, mulKirchhoffWeightV_three]; ring

/-- Expected value of `mulDegreeKirchhoffChain ξ n` (`1 ≤ n`) under `Hypothesis1`. -/
theorem expected_mulDegreeKirchhoffChain_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, mulDegreeKirchhoffChain ξ n ω ∂P =
      6 * (27 - (81 / 8 : ℝ) * p₁ - (9 / 2 : ℝ) * p₂ - (9 / 8 : ℝ) * p₃) * (n : ℝ) ^ 3 +
        18 * (2 + (81 / 8 : ℝ) * p₁ + (9 / 2 : ℝ) * p₂ + (9 / 8 : ℝ) * p₃) * (n : ℝ) ^ 2 -
        12 * (29 / 12 + (81 / 8 : ℝ) * p₁ + (9 / 2 : ℝ) * p₂ + (9 / 8 : ℝ) * p₃) * (n : ℝ) -
        1 :=
  expected_mulDegreeKirchhoffChain h1.hasStepDist hn

/-- Leading step variance parameter `σ_3^2` for the multiplicative degree-Kirchhoff index. -/
noncomputable def mulKirchhoffSigmaSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  (1215 / 2 : ℝ) ^ 2 * p₁ + 810 ^ 2 * p₂ + (1863 / 2 : ℝ) ^ 2 * p₃ +
    972 ^ 2 * (1 - p₁ - p₂ - p₃) -
    ((1215 / 2 : ℝ) * p₁ + 810 * p₂ + (1863 / 2 : ℝ) * p₃ + 972 * (1 - p₁ - p₂ - p₃)) ^ 2

/-- Definitional unfolding of `mulKirchhoffSigmaSq`. -/
theorem mulKirchhoffSigmaSq_def (p₁ p₂ p₃ : ℝ) :
    mulKirchhoffSigmaSq p₁ p₂ p₃ =
      (1215 / 2 : ℝ) ^ 2 * p₁ + 810 ^ 2 * p₂ + (1863 / 2 : ℝ) ^ 2 * p₃ +
        972 ^ 2 * (1 - p₁ - p₂ - p₃) -
        ((1215 / 2 : ℝ) * p₁ + 810 * p₂ + (1863 / 2 : ℝ) * p₃ +
          972 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl

/-- Identification of `mulKirchhoffSigmaSq` with `fourPointVar` of `mulKirchhoffWeightU`. -/
theorem mulKirchhoffSigmaSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    mulKirchhoffSigmaSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ mulKirchhoffWeightU := by
  rw [mulKirchhoffSigmaSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    mulKirchhoffWeightU_zero, mulKirchhoffWeightU_one, mulKirchhoffWeightU_two,
    mulKirchhoffWeightU_three]

/-- Offset step variance parameter `σ̃_3^2` for the multiplicative degree-Kirchhoff index. -/
noncomputable def mulKirchhoffSigmaTildeSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  (495 / 2 : ℝ) ^ 2 * p₁ + 450 ^ 2 * p₂ + (1143 / 2 : ℝ) ^ 2 * p₃ +
    612 ^ 2 * (1 - p₁ - p₂ - p₃) -
    ((495 / 2 : ℝ) * p₁ + 450 * p₂ + (1143 / 2 : ℝ) * p₃ + 612 * (1 - p₁ - p₂ - p₃)) ^ 2

/-- Definitional unfolding of `mulKirchhoffSigmaTildeSq`. -/
theorem mulKirchhoffSigmaTildeSq_def (p₁ p₂ p₃ : ℝ) :
    mulKirchhoffSigmaTildeSq p₁ p₂ p₃ =
      (495 / 2 : ℝ) ^ 2 * p₁ + 450 ^ 2 * p₂ + (1143 / 2 : ℝ) ^ 2 * p₃ +
        612 ^ 2 * (1 - p₁ - p₂ - p₃) -
        ((495 / 2 : ℝ) * p₁ + 450 * p₂ + (1143 / 2 : ℝ) * p₃ +
          612 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl

/-- Identification of `mulKirchhoffSigmaTildeSq` with `fourPointVar` of `mulKirchhoffWeightV`. -/
theorem mulKirchhoffSigmaTildeSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    mulKirchhoffSigmaTildeSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ mulKirchhoffWeightV := by
  rw [mulKirchhoffSigmaTildeSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    mulKirchhoffWeightV_zero, mulKirchhoffWeightV_one, mulKirchhoffWeightV_two,
    mulKirchhoffWeightV_three]

/-- Step covariance parameter `r_3` for the multiplicative degree-Kirchhoff index. -/
noncomputable def mulKirchhoffCovR (p₁ p₂ p₃ : ℝ) : ℝ :=
  -((1215 / 2 : ℝ) * p₁ + 810 * p₂ + (1863 / 2 : ℝ) * p₃ + 972 * (1 - p₁ - p₂ - p₃)) *
      ((495 / 2 : ℝ) * p₁ + 450 * p₂ + (1143 / 2 : ℝ) * p₃ + 612 * (1 - p₁ - p₂ - p₃)) +
    (1215 / 2 : ℝ) * (495 / 2 : ℝ) * p₁ + 810 * 450 * p₂ +
    (1863 / 2 : ℝ) * (1143 / 2 : ℝ) * p₃ + 972 * 612 * (1 - p₁ - p₂ - p₃)

/-- Definitional unfolding of `mulKirchhoffCovR`. -/
theorem mulKirchhoffCovR_def (p₁ p₂ p₃ : ℝ) :
    mulKirchhoffCovR p₁ p₂ p₃ =
      -((1215 / 2 : ℝ) * p₁ + 810 * p₂ + (1863 / 2 : ℝ) * p₃ + 972 * (1 - p₁ - p₂ - p₃)) *
          ((495 / 2 : ℝ) * p₁ + 450 * p₂ + (1143 / 2 : ℝ) * p₃ + 612 * (1 - p₁ - p₂ - p₃)) +
        (1215 / 2 : ℝ) * (495 / 2 : ℝ) * p₁ + 810 * 450 * p₂ +
        (1863 / 2 : ℝ) * (1143 / 2 : ℝ) * p₃ + 972 * 612 * (1 - p₁ - p₂ - p₃) := by rfl

/-- Identification of `mulKirchhoffCovR` with `fourPointCov` of `mulKirchhoffWeightU` and
`mulKirchhoffWeightV`. -/
theorem mulKirchhoffCovR_eq_fourPointCov (p₁ p₂ p₃ : ℝ) :
    mulKirchhoffCovR p₁ p₂ p₃ =
      fourPointCov p₁ p₂ p₃ mulKirchhoffWeightU mulKirchhoffWeightV := by
  rw [mulKirchhoffCovR_def, fourPointCov_def, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    mulKirchhoffWeightU_zero, mulKirchhoffWeightU_one, mulKirchhoffWeightU_two,
    mulKirchhoffWeightU_three, mulKirchhoffWeightV_zero, mulKirchhoffWeightV_one,
    mulKirchhoffWeightV_two, mulKirchhoffWeightV_three]; ring

/-- Strict positivity `0 < mulKirchhoffSigmaSq p₁ p₂ p₃` under `Hypothesis2`. -/
theorem mulKirchhoffSigmaSq_pos {p₁ p₂ p₃ : ℝ} (h2 : Hypothesis2 p₁ p₂ p₃) :
    0 < mulKirchhoffSigmaSq p₁ p₂ p₃ := by
  rw [mulKirchhoffSigmaSq_eq_fourPointVar]
  exact fourPointVar_pos_of_ne h2 (i := 0) (j := 1) (by norm_num)

/-- Variance of `mulKirchhoffStepU ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_mulKirchhoffStepU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (mulKirchhoffStepU ξ b) P = mulKirchhoffSigmaSq p₁ p₂ p₃ := by
  have heq : mulKirchhoffStepU ξ b = stepLinComb ξ mulKirchhoffWeightU b := rfl
  rw [heq, variance_stepLinComb hstep mulKirchhoffWeightU hb, mulKirchhoffSigmaSq_eq_fourPointVar]

/-- Variance of `mulKirchhoffStepV ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_mulKirchhoffStepV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (mulKirchhoffStepV ξ b) P = mulKirchhoffSigmaTildeSq p₁ p₂ p₃ := by
  have heq : mulKirchhoffStepV ξ b = stepLinComb ξ mulKirchhoffWeightV b := rfl
  rw [heq, variance_stepLinComb hstep mulKirchhoffWeightV hb,
    mulKirchhoffSigmaTildeSq_eq_fourPointVar]

/-- Covariance of `mulKirchhoffStepU ξ b` and `mulKirchhoffStepV ξ b` (`2 ≤ b`) under
`HasStepDist`. -/
theorem covariance_mulKirchhoffStepU_mulKirchhoffStepV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    covariance (mulKirchhoffStepU ξ b) (mulKirchhoffStepV ξ b) P = mulKirchhoffCovR p₁ p₂ p₃ := by
  have heqU : mulKirchhoffStepU ξ b = stepLinComb ξ mulKirchhoffWeightU b := rfl
  have heqV : mulKirchhoffStepV ξ b = stepLinComb ξ mulKirchhoffWeightV b := rfl
  rw [heqU, heqV, covariance_stepLinComb hstep mulKirchhoffWeightU mulKirchhoffWeightV hb,
    mulKirchhoffCovR_eq_fourPointCov]

/-- Closed-form quintic variance of `mulDegreeKirchhoffChain ξ n` (`1 ≤ n`) under `Hypothesis1`. -/
theorem variance_mulDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    variance (mulDegreeKirchhoffChain ξ n) P =
      (1 / 30 : ℝ) *
        (mulKirchhoffSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
          5 * mulKirchhoffCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 +
          10 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
          (65 * mulKirchhoffCovR p₁ p₂ p₃ - 30 * mulKirchhoffSigmaSq p₁ p₂ p₃ -
            45 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
          (59 * mulKirchhoffSigmaSq p₁ p₂ p₃ + 65 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃ -
            120 * mulKirchhoffCovR p₁ p₂ p₃) * (n : ℝ) +
          (60 * mulKirchhoffCovR p₁ p₂ p₃ - 30 * mulKirchhoffSigmaSq p₁ p₂ p₃ -
            30 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃)) := by
  rw [variance_of_chainRecurrence h1 (mulDegreeKirchhoffChain_one ξ) (mulKirchhoffAuxP_one ξ)
    (fun m hm ↦ mulDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω) hn,
    ← mulKirchhoffSigmaSq_eq_fourPointVar, ← mulKirchhoffSigmaTildeSq_eq_fourPointVar,
    ← mulKirchhoffCovR_eq_fourPointCov, varianceQuintic_def]

/-- Strict positivity of `variance (mulDegreeKirchhoffChain ξ n) P` for all `3 ≤ n` under
`Hypothesis1` and `Hypothesis2`. -/
theorem variance_mulDegreeKirchhoffChain_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) {n : ℕ} (hn : 3 ≤ n) :
    0 < variance (mulDegreeKirchhoffChain ξ n) P :=
  variance_pos_of_chainRecurrence (u := mulKirchhoffWeightU) (v := mulKirchhoffWeightV) h1 h2
    ⟨0, 1, by norm_num⟩ (mulDegreeKirchhoffChain_one ξ) (mulKirchhoffAuxP_one ξ)
    (fun m hm ↦ mulDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω) hn

/-- Convergence in distribution of the standardized multiplicative degree-Kirchhoff index to
`gaussianReal 0 1` under `Hypothesis1` and `Hypothesis2`. -/
theorem tendstoInDistribution_mulDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    TendstoInDistribution
      (fun n ω ↦ (mulDegreeKirchhoffChain ξ n ω - ∫ ω', mulDegreeKirchhoffChain ξ n ω' ∂P) /
        Real.sqrt (variance (mulDegreeKirchhoffChain ξ n) P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have h0 : AEMeasurable (mulDegreeKirchhoffChain ξ 0) P :=
    (funext (mulDegreeKirchhoffChain_zero ξ)) ▸ aemeasurable_const
  exact tendstoInDistribution_of_chainRecurrence_of_aemeasurable_zero
    (u := mulKirchhoffWeightU) (v := mulKirchhoffWeightV) h1 h2
    ⟨0, 1, by norm_num⟩ h0 (mulDegreeKirchhoffChain_one ξ) (mulKirchhoffAuxP_one ξ)
    (fun m hm ↦ mulDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω)

/-- Uniform Kolmogorov–Smirnov asymptotic normality of `mulDegreeKirchhoffChain ξ n` under
`Hypothesis1` and `Hypothesis2`. -/
theorem asymptoticNormality_mulDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω |
          (mulDegreeKirchhoffChain ξ n ω - ∫ ω', mulDegreeKirchhoffChain ξ n ω' ∂P) /
            Real.sqrt (variance (mulDegreeKirchhoffChain ξ n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) :=
  asymptoticNormality_of_chainRecurrence (u := mulKirchhoffWeightU) (v := mulKirchhoffWeightV)
    h1 h2 ⟨0, 1, by norm_num⟩ (mulDegreeKirchhoffChain_one ξ) (mulKirchhoffAuxP_one ξ)
    (fun m hm ↦ mulDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [mulKirchhoffStepU_def, mulKirchhoffStepV_def] using
        mulKirchhoffAuxP_step ξ hm ω)

/-- Combined quintic variance formula and uniform Kolmogorov–Smirnov asymptotic normality for
`mulDegreeKirchhoffChain` under `Hypothesis1` and `Hypothesis2`. -/
theorem mulDegreeKirchhoffChain_variance_and_asymptoticNormality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    (∀ n : ℕ, 1 ≤ n →
      variance (mulDegreeKirchhoffChain ξ n) P =
        (1 / 30 : ℝ) *
          (mulKirchhoffSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
            5 * mulKirchhoffCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 +
            10 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
            (65 * mulKirchhoffCovR p₁ p₂ p₃ - 30 * mulKirchhoffSigmaSq p₁ p₂ p₃ -
              45 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
            (59 * mulKirchhoffSigmaSq p₁ p₂ p₃ + 65 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃ -
              120 * mulKirchhoffCovR p₁ p₂ p₃) * (n : ℝ) +
            (60 * mulKirchhoffCovR p₁ p₂ p₃ - 30 * mulKirchhoffSigmaSq p₁ p₂ p₃ -
              30 * mulKirchhoffSigmaTildeSq p₁ p₂ p₃))) ∧
      Tendsto
        (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
          |P.real {ω |
            (mulDegreeKirchhoffChain ξ n ω - ∫ ω', mulDegreeKirchhoffChain ξ n ω' ∂P) /
              Real.sqrt (variance (mulDegreeKirchhoffChain ξ n) P) ≤ a} -
            ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
        atTop (𝓝 0) :=
  ⟨fun _ hn ↦ variance_mulDegreeKirchhoffChain h1 hn,
    asymptoticNormality_mulDegreeKirchhoffChain h1 h2⟩

end MultiplicativeDegreeKirchhoff

/-! ### 3. Additive Degree-Kirchhoff Index (`Kf+(COC_n)`) -/

section AdditiveDegreeKirchhoff

/-- One-step recurrence `Kf+(COC_{n+1}) = Kf+(COC_n) + Q_n + 637 n + 160` (`1 ≤ n`). -/
theorem addDegreeKirchhoffChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    addDegreeKirchhoffChain ξ (n + 1) ω =
      addDegreeKirchhoffChain ξ n ω + addKirchhoffAuxQ ξ n ω + 637 * (n : ℝ) + 160 := by
  rw [addDegreeKirchhoffChain_def, addDegreeKirchhoffChain_def, addKirchhoffAuxQ_def,
    addDegreeKirchhoffIndex_cyclooctaneChain_succ ξ hn ω]; ring

private lemma addKirchhoffAuxQ_mul_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (i : Fin 4) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω * choiceIndicator ξ n i ω =
      (addKirchhoffAuxQ ξ (n - 1) ω + addKirchhoffWeightU i * (n : ℝ) -
        addKirchhoffWeightV i) * choiceIndicator ξ n i ω := by
  by_cases h : ξ n ω = i
  · rw [choiceIndicator_of_eq h, mul_one, mul_one, addKirchhoffAuxQ_def, addKirchhoffAuxQ_def,
      rootedDegResSum_chainOffsets_step ξ hn ω, rootedResSum_chainOffsets_step ξ hn ω, h]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_zero,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_one,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_two,
        effectiveResistance_cycleGraph_eight_zero_choiceOffset_three,
        addKirchhoffWeightU_zero, addKirchhoffWeightU_one, addKirchhoffWeightU_two,
        addKirchhoffWeightU_three, addKirchhoffWeightV_zero, addKirchhoffWeightV_one,
        addKirchhoffWeightV_two, addKirchhoffWeightV_three] <;> ring
  · rw [choiceIndicator_of_ne h, mul_zero, mul_zero]

/-- Branch identity `Q_n Z_n^1 = (Q_{n-1} + 540 n - 191) Z_n^1` (`2 ≤ n`). -/
theorem addKirchhoffAuxQ_mul_choiceIndicator_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω * choiceIndicator ξ n 0 ω =
      (addKirchhoffAuxQ ξ (n - 1) ω + 540 * (n : ℝ) - 191) * choiceIndicator ξ n 0 ω := by
  simpa only [addKirchhoffWeightU_zero, addKirchhoffWeightV_zero] using
    addKirchhoffAuxQ_mul_choiceIndicator ξ hn 0 ω

/-- Branch identity `Q_n Z_n^2 = (Q_{n-1} + 720 n - 371) Z_n^2` (`2 ≤ n`). -/
theorem addKirchhoffAuxQ_mul_choiceIndicator_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω * choiceIndicator ξ n 1 ω =
      (addKirchhoffAuxQ ξ (n - 1) ω + 720 * (n : ℝ) - 371) * choiceIndicator ξ n 1 ω := by
  simpa only [addKirchhoffWeightU_one, addKirchhoffWeightV_one] using
    addKirchhoffAuxQ_mul_choiceIndicator ξ hn 1 ω

/-- Branch identity `Q_n Z_n^3 = (Q_{n-1} + 828 n - 479) Z_n^3` (`2 ≤ n`). -/
theorem addKirchhoffAuxQ_mul_choiceIndicator_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω * choiceIndicator ξ n 2 ω =
      (addKirchhoffAuxQ ξ (n - 1) ω + 828 * (n : ℝ) - 479) * choiceIndicator ξ n 2 ω := by
  simpa only [addKirchhoffWeightU_two, addKirchhoffWeightV_two] using
    addKirchhoffAuxQ_mul_choiceIndicator ξ hn 2 ω

/-- Branch identity `Q_n Z_n^4 = (Q_{n-1} + 864 n - 515) Z_n^4` (`2 ≤ n`). -/
theorem addKirchhoffAuxQ_mul_choiceIndicator_three {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω * choiceIndicator ξ n 3 ω =
      (addKirchhoffAuxQ ξ (n - 1) ω + 864 * (n : ℝ) - 515) * choiceIndicator ξ n 3 ω := by
  simpa only [addKirchhoffWeightU_three, addKirchhoffWeightV_three] using
    addKirchhoffAuxQ_mul_choiceIndicator ξ hn 3 ω

/-- First-order difference equation `Q_n = Q_{n-1} + n Ũ_n - Ṽ_n` (`2 ≤ n`). -/
theorem addKirchhoffAuxQ_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    addKirchhoffAuxQ ξ n ω =
      addKirchhoffAuxQ ξ (n - 1) ω + (n : ℝ) * addKirchhoffStepU ξ n ω -
        addKirchhoffStepV ξ n ω := by
  have h1 := sum_choiceIndicator ξ n ω
  calc addKirchhoffAuxQ ξ n ω
      = addKirchhoffAuxQ ξ n ω * ∑ i : Fin 4, choiceIndicator ξ n i ω := by rw [h1, mul_one]
    _ = ∑ i : Fin 4, addKirchhoffAuxQ ξ n ω * choiceIndicator ξ n i ω := Finset.mul_sum _ _ _
    _ = ∑ i : Fin 4, (addKirchhoffAuxQ ξ (n - 1) ω + addKirchhoffWeightU i * (n : ℝ) -
          addKirchhoffWeightV i) * choiceIndicator ξ n i ω :=
        Finset.sum_congr rfl fun i _ ↦ addKirchhoffAuxQ_mul_choiceIndicator ξ hn i ω
    _ = addKirchhoffAuxQ ξ (n - 1) ω + (n : ℝ) * addKirchhoffStepU ξ n ω -
          addKirchhoffStepV ξ n ω := by
        rw [addKirchhoffStepU_def, addKirchhoffStepV_def, stepLinComb_def, stepLinComb_def]
        simp only [Fin.sum_univ_four] at h1 ⊢
        linear_combination addKirchhoffAuxQ ξ (n - 1) ω * h1

/-- Telescoping double-sum representation of `addDegreeKirchhoffChain ξ n ω` (`1 ≤ n`). -/
theorem addDegreeKirchhoffChain_eq_doubleSum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    addDegreeKirchhoffChain ξ n ω =
      addDegreeKirchhoffChain ξ 1 ω +
        (∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 (a - 1),
          (((b : ℝ) + 1) * addKirchhoffStepU ξ (b + 1) ω - addKirchhoffStepV ξ (b + 1) ω)) +
        ((n : ℝ) - 1) * addKirchhoffAuxQ ξ 1 ω +
        ∑ a ∈ Finset.Icc 1 (n - 1), (637 * (a : ℝ) + 160) := by
  have hrec := eq_doubleSum_of_chainRecurrence (addDegreeKirchhoffChain_one ξ)
    (addKirchhoffAuxQ_one ξ) (fun m hm ↦ addDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω' ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω') hn ω
  have hswap := doubleSum_Icc_eq_weightedSum
    (fun b ↦ ((b : ℝ) + 1) * stepLinComb ξ addKirchhoffWeightU (b + 1) ω -
      stepLinComb ξ addKirchhoffWeightV (b + 1) ω) hn
  simp only [addKirchhoffStepU_def, addKirchhoffStepV_def]
  rw [hrec, ← hswap, addDegreeKirchhoffChain_one, addKirchhoffAuxQ_one]; ring

/-- Expected value of `addKirchhoffAuxQ ξ n` (`1 ≤ n`) under `HasStepDist`. -/
theorem expected_addKirchhoffAuxQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, addKirchhoffAuxQ ξ n ω ∂P =
      18 * (24 - 9 * p₁ - 4 * p₂ - p₃) * (n : ℝ) ^ 2 +
        (18 * (9 * p₁ + 4 * p₂ + p₃) - 83) * (n : ℝ) + 8 := by
  rw [integral_aux_of_chainRecurrence hstep (addKirchhoffAuxQ_one ξ)
    (fun m hm ω ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω) hn, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    addKirchhoffWeightU_zero, addKirchhoffWeightU_one, addKirchhoffWeightU_two,
    addKirchhoffWeightU_three, addKirchhoffWeightV_zero, addKirchhoffWeightV_one,
    addKirchhoffWeightV_two, addKirchhoffWeightV_three]; ring

/-- Closed-form cubic expected value of `addDegreeKirchhoffChain ξ n` (`1 ≤ n`) on a probability
space satisfying `HasStepDist P ξ p₁ p₂ p₃`. -/
theorem expected_addDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, addDegreeKirchhoffChain ξ n ω ∂P =
      6 * (24 - 9 * p₁ - 4 * p₂ - p₃) * (n : ℝ) ^ 3 +
        18 * (61 / 18 + 9 * p₁ + 4 * p₂ + p₃) * (n : ℝ) ^ 2 -
        12 * (37 / 12 + 9 * p₁ + 4 * p₂ + p₃) * (n : ℝ) := by
  rw [integral_of_chainRecurrence hstep (addDegreeKirchhoffChain_one ξ) (addKirchhoffAuxQ_one ξ)
    (fun m hm ↦ addDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω) hn, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    addKirchhoffWeightU_zero, addKirchhoffWeightU_one, addKirchhoffWeightU_two,
    addKirchhoffWeightU_three, addKirchhoffWeightV_zero, addKirchhoffWeightV_one,
    addKirchhoffWeightV_two, addKirchhoffWeightV_three]; ring

/-- Expected value of `addDegreeKirchhoffChain ξ n` (`1 ≤ n`) under `Hypothesis1`. -/
theorem expected_addDegreeKirchhoffChain_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, addDegreeKirchhoffChain ξ n ω ∂P =
      6 * (24 - 9 * p₁ - 4 * p₂ - p₃) * (n : ℝ) ^ 3 +
        18 * (61 / 18 + 9 * p₁ + 4 * p₂ + p₃) * (n : ℝ) ^ 2 -
        12 * (37 / 12 + 9 * p₁ + 4 * p₂ + p₃) * (n : ℝ) :=
  expected_addDegreeKirchhoffChain h1.hasStepDist hn

/-- Leading step variance parameter `σ_4^2` for the additive degree-Kirchhoff index. -/
def addKirchhoffSigmaSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  540 ^ 2 * p₁ + 720 ^ 2 * p₂ + 828 ^ 2 * p₃ + 864 ^ 2 * (1 - p₁ - p₂ - p₃) -
    (540 * p₁ + 720 * p₂ + 828 * p₃ + 864 * (1 - p₁ - p₂ - p₃)) ^ 2

/-- Definitional unfolding of `addKirchhoffSigmaSq`. -/
theorem addKirchhoffSigmaSq_def (p₁ p₂ p₃ : ℝ) :
    addKirchhoffSigmaSq p₁ p₂ p₃ =
      540 ^ 2 * p₁ + 720 ^ 2 * p₂ + 828 ^ 2 * p₃ + 864 ^ 2 * (1 - p₁ - p₂ - p₃) -
        (540 * p₁ + 720 * p₂ + 828 * p₃ + 864 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl

/-- Identification of `addKirchhoffSigmaSq` with `fourPointVar` of `addKirchhoffWeightU`. -/
theorem addKirchhoffSigmaSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    addKirchhoffSigmaSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ addKirchhoffWeightU := by
  rw [addKirchhoffSigmaSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    addKirchhoffWeightU_zero, addKirchhoffWeightU_one, addKirchhoffWeightU_two,
    addKirchhoffWeightU_three]

/-- Offset step variance parameter `σ̃_4^2` for the additive degree-Kirchhoff index. -/
def addKirchhoffSigmaTildeSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  191 ^ 2 * p₁ + 371 ^ 2 * p₂ + 479 ^ 2 * p₃ + 515 ^ 2 * (1 - p₁ - p₂ - p₃) -
    (191 * p₁ + 371 * p₂ + 479 * p₃ + 515 * (1 - p₁ - p₂ - p₃)) ^ 2

/-- Definitional unfolding of `addKirchhoffSigmaTildeSq`. -/
theorem addKirchhoffSigmaTildeSq_def (p₁ p₂ p₃ : ℝ) :
    addKirchhoffSigmaTildeSq p₁ p₂ p₃ =
      191 ^ 2 * p₁ + 371 ^ 2 * p₂ + 479 ^ 2 * p₃ + 515 ^ 2 * (1 - p₁ - p₂ - p₃) -
        (191 * p₁ + 371 * p₂ + 479 * p₃ + 515 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl

/-- Identification of `addKirchhoffSigmaTildeSq` with `fourPointVar` of `addKirchhoffWeightV`. -/
theorem addKirchhoffSigmaTildeSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    addKirchhoffSigmaTildeSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ addKirchhoffWeightV := by
  rw [addKirchhoffSigmaTildeSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    addKirchhoffWeightV_zero, addKirchhoffWeightV_one, addKirchhoffWeightV_two,
    addKirchhoffWeightV_three]

/-- Step covariance parameter `r_4` for the additive degree-Kirchhoff index. -/
def addKirchhoffCovR (p₁ p₂ p₃ : ℝ) : ℝ :=
  -(540 * p₁ + 720 * p₂ + 828 * p₃ + 864 * (1 - p₁ - p₂ - p₃)) *
      (191 * p₁ + 371 * p₂ + 479 * p₃ + 515 * (1 - p₁ - p₂ - p₃)) +
    540 * 191 * p₁ + 720 * 371 * p₂ + 828 * 479 * p₃ + 864 * 515 * (1 - p₁ - p₂ - p₃)

/-- Definitional unfolding of `addKirchhoffCovR`. -/
theorem addKirchhoffCovR_def (p₁ p₂ p₃ : ℝ) :
    addKirchhoffCovR p₁ p₂ p₃ =
      -(540 * p₁ + 720 * p₂ + 828 * p₃ + 864 * (1 - p₁ - p₂ - p₃)) *
          (191 * p₁ + 371 * p₂ + 479 * p₃ + 515 * (1 - p₁ - p₂ - p₃)) +
        540 * 191 * p₁ + 720 * 371 * p₂ + 828 * 479 * p₃ + 864 * 515 * (1 - p₁ - p₂ - p₃) := by rfl

/-- Identification of `addKirchhoffCovR` with `fourPointCov` of `addKirchhoffWeightU` and
`addKirchhoffWeightV`. -/
theorem addKirchhoffCovR_eq_fourPointCov (p₁ p₂ p₃ : ℝ) :
    addKirchhoffCovR p₁ p₂ p₃ =
      fourPointCov p₁ p₂ p₃ addKirchhoffWeightU addKirchhoffWeightV := by
  rw [addKirchhoffCovR_def, fourPointCov_def, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three,
    addKirchhoffWeightU_zero, addKirchhoffWeightU_one, addKirchhoffWeightU_two,
    addKirchhoffWeightU_three, addKirchhoffWeightV_zero, addKirchhoffWeightV_one,
    addKirchhoffWeightV_two, addKirchhoffWeightV_three]; ring

/-- Strict positivity `0 < addKirchhoffSigmaSq p₁ p₂ p₃` under `Hypothesis2`. -/
theorem addKirchhoffSigmaSq_pos {p₁ p₂ p₃ : ℝ} (h2 : Hypothesis2 p₁ p₂ p₃) :
    0 < addKirchhoffSigmaSq p₁ p₂ p₃ := by
  rw [addKirchhoffSigmaSq_eq_fourPointVar]
  exact fourPointVar_pos_of_ne h2 (i := 0) (j := 1) (by norm_num)

/-- Variance of `addKirchhoffStepU ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_addKirchhoffStepU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (addKirchhoffStepU ξ b) P = addKirchhoffSigmaSq p₁ p₂ p₃ := by
  have heq : addKirchhoffStepU ξ b = stepLinComb ξ addKirchhoffWeightU b := rfl
  rw [heq, variance_stepLinComb hstep addKirchhoffWeightU hb, addKirchhoffSigmaSq_eq_fourPointVar]

/-- Variance of `addKirchhoffStepV ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_addKirchhoffStepV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (addKirchhoffStepV ξ b) P = addKirchhoffSigmaTildeSq p₁ p₂ p₃ := by
  have heq : addKirchhoffStepV ξ b = stepLinComb ξ addKirchhoffWeightV b := rfl
  rw [heq, variance_stepLinComb hstep addKirchhoffWeightV hb,
    addKirchhoffSigmaTildeSq_eq_fourPointVar]

/-- Covariance of `addKirchhoffStepU ξ b` and `addKirchhoffStepV ξ b` (`2 ≤ b`) under
`HasStepDist`. -/
theorem covariance_addKirchhoffStepU_addKirchhoffStepV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    covariance (addKirchhoffStepU ξ b) (addKirchhoffStepV ξ b) P = addKirchhoffCovR p₁ p₂ p₃ := by
  have heqU : addKirchhoffStepU ξ b = stepLinComb ξ addKirchhoffWeightU b := rfl
  have heqV : addKirchhoffStepV ξ b = stepLinComb ξ addKirchhoffWeightV b := rfl
  rw [heqU, heqV, covariance_stepLinComb hstep addKirchhoffWeightU addKirchhoffWeightV hb,
    addKirchhoffCovR_eq_fourPointCov]

/-- Closed-form quintic variance of `addDegreeKirchhoffChain ξ n` (`1 ≤ n`) under `Hypothesis1`. -/
theorem variance_addDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    variance (addDegreeKirchhoffChain ξ n) P =
      (1 / 30 : ℝ) *
        (addKirchhoffSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
          5 * addKirchhoffCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 +
          10 * addKirchhoffSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
          (65 * addKirchhoffCovR p₁ p₂ p₃ - 30 * addKirchhoffSigmaSq p₁ p₂ p₃ -
            45 * addKirchhoffSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
          (59 * addKirchhoffSigmaSq p₁ p₂ p₃ + 65 * addKirchhoffSigmaTildeSq p₁ p₂ p₃ -
            120 * addKirchhoffCovR p₁ p₂ p₃) * (n : ℝ) +
          (60 * addKirchhoffCovR p₁ p₂ p₃ - 30 * addKirchhoffSigmaSq p₁ p₂ p₃ -
            30 * addKirchhoffSigmaTildeSq p₁ p₂ p₃)) := by
  rw [variance_of_chainRecurrence h1 (addDegreeKirchhoffChain_one ξ) (addKirchhoffAuxQ_one ξ)
    (fun m hm ↦ addDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω) hn,
    ← addKirchhoffSigmaSq_eq_fourPointVar, ← addKirchhoffSigmaTildeSq_eq_fourPointVar,
    ← addKirchhoffCovR_eq_fourPointCov, varianceQuintic_def]

/-- Strict positivity of `variance (addDegreeKirchhoffChain ξ n) P` for all `3 ≤ n` under
`Hypothesis1` and `Hypothesis2`. -/
theorem variance_addDegreeKirchhoffChain_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) {n : ℕ} (hn : 3 ≤ n) :
    0 < variance (addDegreeKirchhoffChain ξ n) P :=
  variance_pos_of_chainRecurrence (u := addKirchhoffWeightU) (v := addKirchhoffWeightV) h1 h2
    ⟨0, 1, by norm_num⟩ (addDegreeKirchhoffChain_one ξ) (addKirchhoffAuxQ_one ξ)
    (fun m hm ↦ addDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω) hn

/-- Convergence in distribution of the standardized additive degree-Kirchhoff index to
`gaussianReal 0 1` under `Hypothesis1` and `Hypothesis2`. -/
theorem tendstoInDistribution_addDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    TendstoInDistribution
      (fun n ω ↦ (addDegreeKirchhoffChain ξ n ω - ∫ ω', addDegreeKirchhoffChain ξ n ω' ∂P) /
        Real.sqrt (variance (addDegreeKirchhoffChain ξ n) P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have h0 : AEMeasurable (addDegreeKirchhoffChain ξ 0) P :=
    (funext (addDegreeKirchhoffChain_zero ξ)) ▸ aemeasurable_const
  exact tendstoInDistribution_of_chainRecurrence_of_aemeasurable_zero
    (u := addKirchhoffWeightU) (v := addKirchhoffWeightV) h1 h2
    ⟨0, 1, by norm_num⟩ h0 (addDegreeKirchhoffChain_one ξ) (addKirchhoffAuxQ_one ξ)
    (fun m hm ↦ addDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω)

/-- Uniform Kolmogorov–Smirnov asymptotic normality of `addDegreeKirchhoffChain ξ n` under
`Hypothesis1` and `Hypothesis2`. -/
theorem asymptoticNormality_addDegreeKirchhoffChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω |
          (addDegreeKirchhoffChain ξ n ω - ∫ ω', addDegreeKirchhoffChain ξ n ω' ∂P) /
            Real.sqrt (variance (addDegreeKirchhoffChain ξ n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) :=
  asymptoticNormality_of_chainRecurrence (u := addKirchhoffWeightU) (v := addKirchhoffWeightV)
    h1 h2 ⟨0, 1, by norm_num⟩ (addDegreeKirchhoffChain_one ξ) (addKirchhoffAuxQ_one ξ)
    (fun m hm ↦ addDegreeKirchhoffChain_succ ξ hm)
    (fun m hm ω ↦ by
      simpa only [addKirchhoffStepU_def, addKirchhoffStepV_def] using
        addKirchhoffAuxQ_step ξ hm ω)

/-- Combined quintic variance formula and uniform Kolmogorov–Smirnov asymptotic normality for
`addDegreeKirchhoffChain` under `Hypothesis1` and `Hypothesis2`. -/
theorem addDegreeKirchhoffChain_variance_and_asymptoticNormality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    (∀ n : ℕ, 1 ≤ n →
      variance (addDegreeKirchhoffChain ξ n) P =
        (1 / 30 : ℝ) *
          (addKirchhoffSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
            5 * addKirchhoffCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 +
            10 * addKirchhoffSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
            (65 * addKirchhoffCovR p₁ p₂ p₃ - 30 * addKirchhoffSigmaSq p₁ p₂ p₃ -
              45 * addKirchhoffSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
            (59 * addKirchhoffSigmaSq p₁ p₂ p₃ + 65 * addKirchhoffSigmaTildeSq p₁ p₂ p₃ -
              120 * addKirchhoffCovR p₁ p₂ p₃) * (n : ℝ) +
            (60 * addKirchhoffCovR p₁ p₂ p₃ - 30 * addKirchhoffSigmaSq p₁ p₂ p₃ -
              30 * addKirchhoffSigmaTildeSq p₁ p₂ p₃))) ∧
      Tendsto
        (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
          |P.real {ω |
            (addDegreeKirchhoffChain ξ n ω - ∫ ω', addDegreeKirchhoffChain ξ n ω' ∂P) /
              Real.sqrt (variance (addDegreeKirchhoffChain ξ n) P) ≤ a} -
            ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
        atTop (𝓝 0) :=
  ⟨fun _ hn ↦ variance_addDegreeKirchhoffChain h1 hn,
    asymptoticNormality_addDegreeKirchhoffChain h1 h2⟩

end AdditiveDegreeKirchhoff

/-! ### 4. Joint Intended-Domain Non-Vacuity on the Uniform Canonical Random Chain -/

section NonVacuity

/-- Simultaneous intended-domain instantiation on the uniform 4-way canonical random cyclooctane
chain `canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) _`: both cubic expected-value formulas, both
quintic variance formulas, strict positivity of both variances at `n = 3`, and both uniform
Kolmogorov–Smirnov normal limits hold unconditionally on `ℕ → Fin 4`. -/
theorem degree_kirchhoff_quarter_nonvacuity :
    let hp : Hypothesis2 (1 / 4) (1 / 4) (1 / 4) := by rw [hypothesis2_iff]; norm_num
    let P := canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hp
    (∀ n : ℕ, 1 ≤ n →
      ∫ ω, mulDegreeKirchhoffChain canonicalChoice n ω ∂P =
        (1107 / 8 : ℝ) * (n : ℝ) ^ 3 + (855 / 8 : ℝ) * (n : ℝ) ^ 2 - (305 / 4 : ℝ) * (n : ℝ) -
          1) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∫ ω, addDegreeKirchhoffChain canonicalChoice n ω ∂P =
        123 * (n : ℝ) ^ 3 + 124 * (n : ℝ) ^ 2 - 79 * (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      variance (mulDegreeKirchhoffChain canonicalChoice n) P =
        varianceQuintic (mulKirchhoffSigmaSq (1 / 4) (1 / 4) (1 / 4))
          (mulKirchhoffSigmaTildeSq (1 / 4) (1 / 4) (1 / 4))
          (mulKirchhoffCovR (1 / 4) (1 / 4) (1 / 4)) n) ∧
    (0 < variance (mulDegreeKirchhoffChain canonicalChoice 3) P) ∧
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω |
          (mulDegreeKirchhoffChain canonicalChoice n ω -
            ∫ ω', mulDegreeKirchhoffChain canonicalChoice n ω' ∂P) /
            Real.sqrt (variance (mulDegreeKirchhoffChain canonicalChoice n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      variance (addDegreeKirchhoffChain canonicalChoice n) P =
        varianceQuintic (addKirchhoffSigmaSq (1 / 4) (1 / 4) (1 / 4))
          (addKirchhoffSigmaTildeSq (1 / 4) (1 / 4) (1 / 4))
          (addKirchhoffCovR (1 / 4) (1 / 4) (1 / 4)) n) ∧
    (0 < variance (addDegreeKirchhoffChain canonicalChoice 3) P) ∧
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω |
          (addDegreeKirchhoffChain canonicalChoice n ω -
            ∫ ω', addDegreeKirchhoffChain canonicalChoice n ω' ∂P) /
            Real.sqrt (variance (addDegreeKirchhoffChain canonicalChoice n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) := by
  intro hp P
  have h1 := hypothesis1_canonicalChainMeasure hp
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_,
    variance_mulDegreeKirchhoffChain_pos h1 hp le_rfl,
    (mulDegreeKirchhoffChain_variance_and_asymptoticNormality h1 hp).2, fun n hn ↦ ?_,
    variance_addDegreeKirchhoffChain_pos h1 hp le_rfl,
    (addDegreeKirchhoffChain_variance_and_asymptoticNormality h1 hp).2⟩
  · rw [expected_mulDegreeKirchhoffChain_of_hypothesis1 h1 hn]; ring
  · rw [expected_addDegreeKirchhoffChain_of_hypothesis1 h1 hn]; ring
  · rw [(mulDegreeKirchhoffChain_variance_and_asymptoticNormality h1 hp).1 n hn,
      varianceQuintic_def]
  · rw [(addDegreeKirchhoffChain_variance_and_asymptoticNormality h1 hp).1 n hn,
      varianceQuintic_def]

end NonVacuity

end Papers.arxiv_2203_12923

end
