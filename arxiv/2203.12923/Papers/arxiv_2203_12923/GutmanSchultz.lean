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
# Gutman and Schultz Indices of Random Cyclooctane Chains

This module formalizes under standard Lean axioms the expected values, exact quintic variances,
and Kolmogorov–Smirnov asymptotic normality of the Gutman index `Gut(COC_n)` and the Schultz index
`S(COC_n)` of a random cyclooctane chain from `arXiv:2203.12923v1` (Sections 2–3), together with
explicit counterexamples on the canonical infinite-product probability space for three compiled
coefficient discrepancies and a joint non-vacuity witness at uniform interior probabilities
`(1 / 4, 1 / 4, 1 / 4)`.

## Main declarations

* `Papers.arxiv_2203_12923.gutmanChain`, `Papers.arxiv_2203_12923.schultzChain`,
  `Papers.arxiv_2203_12923.gutmanAuxA`, `Papers.arxiv_2203_12923.schultzAuxB`,
  `Papers.arxiv_2203_12923.gutmanAuxC`, `Papers.arxiv_2203_12923.schultzAuxD`: random Gutman
  and Schultz observables on `COC_n(ω)`, expected rooted distance sums `A_n` and `B_n`, and
  pointwise first-difference auxiliary observables `C_n` and `D_n`.
* `Papers.arxiv_2203_12923.gutmanStepU`, `Papers.arxiv_2203_12923.gutmanStepV`,
  `Papers.arxiv_2203_12923.schultzStepU`, `Papers.arxiv_2203_12923.schultzStepV`,
  `Papers.arxiv_2203_12923.gutmanChain_succ`, `Papers.arxiv_2203_12923.gutmanAuxC_step`,
  `Papers.arxiv_2203_12923.gutmanChain_eq_doubleSum`,
  `Papers.arxiv_2203_12923.schultzChain_succ`, `Papers.arxiv_2203_12923.schultzAuxD_step`,
  `Papers.arxiv_2203_12923.schultzChain_eq_doubleSum`: step indicator linear combinations,
  choice-indicator branch identities, one-step recurrences, and double-sum expansions.
* `Papers.arxiv_2203_12923.gutmanAuxA_eq`, `Papers.arxiv_2203_12923.expected_gutmanChain`,
  `Papers.arxiv_2203_12923.schultzAuxB_eq`, `Papers.arxiv_2203_12923.expected_schultzChain`:
  closed-form quadratic formulas for `A_n` and `B_n` and repaired cubic expectation formulas for
  `Gut(COC_n)` and `S(COC_n)`.
* `Papers.arxiv_2203_12923.variance_gutmanChain`,
  `Papers.arxiv_2203_12923.asymptoticNormality_gutmanChain`,
  `Papers.arxiv_2203_12923.variance_schultzChain`,
  `Papers.arxiv_2203_12923.asymptoticNormality_schultzChain`,
  `Papers.arxiv_2203_12923.gutman_schultz_quarter_nonvacuity`: exact quintic variance polynomials,
  strict variance positivity for `n ≥ 3`, uniform normal convergence, and simultaneous non-vacuity.

## Source correspondence

* `Manuscript.tex`, Section 2 (lines 230–447): Theorem 2.1,
  Eqs. (2.9)–(2.11), Theorem 2.2, Eqs. (2.12)–(2.14), and closed-form expressions for `A_n`, `B_n`,
  `𝔼[Gut(COC_n)]`, and `𝔼[S(COC_n)]`.
* `Manuscript.tex`, Section 3 (lines 450–656): Theorem 3.1,
  Eq. (3.15), Facts 3.1.1–3.1.4, Eq. (3.16), Theorem 3.2, Eq. (3.19), Facts 3.2.1–3.2.4, and
  double-sum expansion of `S(COC_n)`.

## Formalization Notes

Three arithmetic/transcription discrepancies in `arXiv:2203.12923v1` are repaired and verified by
counterexamples on `canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter` (where all
standing hypotheses hold):

1. **Theorem 2.1 (`Manuscript.tex`, lines 233–234 and 329–330)**: the constant part of the linear
   coefficient in `𝔼[Gut(COC_n)]` is printed as `95` instead of `77`, producing `274` instead of
   `Gut(COC_1) = 256` at `n = 1` (`counterexample_thm_2_1_paper_formula`).
2. **Theorem 2.2 statement (`Manuscript.tex`, lines 341–342 and 574–575)**: the displayed theorem
   statement writes `- 80` and `96` in the quadratic and linear terms, whereas the proof conclusion
   on lines 444–445 derives the exact coefficients `- 40` and `56`
   (`counterexample_thm_2_2_paper_statement`).
3. **Theorem 3.1 (i) (`Manuscript.tex`, lines 461–466)**: the displayed formulas for `σ₁²` and
   `r₁` transcribe the third attachment weight as `1268` instead of `1296` (established in
   Fact 3.1.3 on line 495 and `U_n` on line 513), yielding `127272` rather than the true variance
   `131220` at `n = 3` (`counterexample_thm_3_1_paper_typo_1268`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2203_12923

/-! ### 1. Random Chain Observables, Auxiliary Processes, and Step Linear Combinations -/

/-- Random Gutman index observable `Gut(COC_n(ω))` of the cyclooctane chain of length `n`. -/
noncomputable def gutmanChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  gutmanIndex (cyclooctaneChain ξ n ω)
/-- Definitional unfolding of `gutmanChain`. -/
theorem gutmanChain_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    gutmanChain ξ n ω = gutmanIndex (cyclooctaneChain ξ n ω) := by rfl
/-- Nonnegativity of `gutmanChain`. -/
theorem gutmanChain_nonneg {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    0 ≤ gutmanChain ξ n ω := gutmanIndex_nonneg _
/-- `gutmanChain` vanishes at `n = 0`. -/
@[simp, grind =] theorem gutmanChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanChain ξ 0 ω = 0 := gutmanIndex_cyclooctaneChain_zero ξ ω
/-- Exact deterministic value `gutmanChain ξ 1 ω = 256` on a single octagon. -/
theorem gutmanChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanChain ξ 1 ω = 256 := gutmanIndex_cyclooctaneChain_one ξ ω
/-- Exact deterministic value `gutmanChain ξ 2 ω = 1953` on two octagons. -/
theorem gutmanChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanChain ξ 2 ω = 1953 := gutmanIndex_cyclooctaneChain_two ξ ω

/-- Random Schultz index observable `S(COC_n(ω))` of the cyclooctane chain of length `n`. -/
noncomputable def schultzChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  schultzIndex (cyclooctaneChain ξ n ω)
/-- Definitional unfolding of `schultzChain`. -/
theorem schultzChain_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    schultzChain ξ n ω = schultzIndex (cyclooctaneChain ξ n ω) := by rfl
/-- Nonnegativity of `schultzChain`. -/
theorem schultzChain_nonneg {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    0 ≤ schultzChain ξ n ω := schultzIndex_nonneg _
/-- `schultzChain` vanishes at `n = 0`. -/
@[simp, grind =] theorem schultzChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzChain ξ 0 ω = 0 := schultzIndex_cyclooctaneChain_zero ξ ω
/-- Exact deterministic value `schultzChain ξ 1 ω = 256` on a single octagon. -/
theorem schultzChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzChain ξ 1 ω = 256 := schultzIndex_cyclooctaneChain_one ξ ω
/-- Exact deterministic value `schultzChain ξ 2 ω = 1872` on two octagons. -/
theorem schultzChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzChain ξ 2 ω = 1872 := schultzIndex_cyclooctaneChain_two ξ ω

/-- Expected attachment-rooted degree-distance sum `A_n = 𝔼[∑_{v ∈ V(COC_n)} deg(v) dist(u_n, v)]`.
-/
noncomputable def gutmanAuxA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin 4) (n : ℕ) : ℝ :=
  ∫ ω, rootedDegDistSum n (chainOffsets ξ ω) ∂P
/-- Definitional unfolding of `gutmanAuxA`. -/
theorem gutmanAuxA_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin 4) (n : ℕ) :
    gutmanAuxA P ξ n = ∫ ω, rootedDegDistSum n (chainOffsets ξ ω) ∂P := by rfl
/-- `gutmanAuxA` vanishes at `n = 0`. -/
@[simp, grind =] theorem gutmanAuxA_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin 4) : gutmanAuxA P ξ 0 = 0 := by simp [gutmanAuxA_def]

/-- Expected attachment-rooted distance sum `B_n = 𝔼[∑_{v ∈ V(COC_n)} dist(u_n, v)]`. -/
noncomputable def schultzAuxB {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin 4) (n : ℕ) : ℝ :=
  ∫ ω, rootedDistSum n (chainOffsets ξ ω) ∂P
/-- Definitional unfolding of `schultzAuxB`. -/
theorem schultzAuxB_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin 4) (n : ℕ) :
    schultzAuxB P ξ n = ∫ ω, rootedDistSum n (chainOffsets ξ ω) ∂P := by rfl
/-- `schultzAuxB` vanishes at `n = 0`. -/
@[simp, grind =] theorem schultzAuxB_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → Fin 4) : schultzAuxB P ξ 0 = 0 := by simp [schultzAuxB_def]

/-- Pointwise Gutman first-difference auxiliary variable
`C_n(ω) = 18 ∑_{v ∈ V(COC_n)} deg(v) dist(u_n, v)`. -/
noncomputable def gutmanAuxC {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  18 * rootedDegDistSum n (chainOffsets ξ ω)
/-- Definitional unfolding of `gutmanAuxC`. -/
theorem gutmanAuxC_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    gutmanAuxC ξ n ω = 18 * rootedDegDistSum n (chainOffsets ξ ω) := by rfl
/-- `gutmanAuxC` vanishes at `n = 0`. -/
@[simp, grind =] theorem gutmanAuxC_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanAuxC ξ 0 ω = 0 := by simp [gutmanAuxC_def]
/-- Base value `gutmanAuxC ξ 1 ω = 576`. -/
theorem gutmanAuxC_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanAuxC ξ 1 ω = 576 := by rw [gutmanAuxC_def, rootedDegDistSum_one]; norm_num

/-- Vertex-sum representation of `gutmanAuxC` on `cyclooctaneChain ξ n ω` relative to
`attachVertex ξ n hn ω` for `1 ≤ n`. -/
theorem gutmanAuxC_eq_sum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    gutmanAuxC ξ n ω =
      18 * ∑ v : Fin n × Fin 8,
        ((cyclooctaneChain ξ n ω).degree v : ℝ) *
          ((cyclooctaneChain ξ n ω).dist v (attachVertex ξ n hn ω) : ℝ) := by
  rw [gutmanAuxC_def, rootedDegDistSum_eq_sum hn]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.ncard_neighborSet, cyclooctaneChain_def, attachVertex_def]

/-- Pointwise Schultz first-difference auxiliary variable
`D_n(ω) = 8 ∑_{v ∈ V(COC_n)} deg(v) dist(u_n, v) + 18 ∑_{v ∈ V(COC_n)} dist(u_n, v)`. -/
noncomputable def schultzAuxD {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  8 * rootedDegDistSum n (chainOffsets ξ ω) + 18 * rootedDistSum n (chainOffsets ξ ω)
/-- Definitional unfolding of `schultzAuxD`. -/
theorem schultzAuxD_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    schultzAuxD ξ n ω =
      8 * rootedDegDistSum n (chainOffsets ξ ω) + 18 * rootedDistSum n (chainOffsets ξ ω) := by rfl
/-- `schultzAuxD` vanishes at `n = 0`. -/
@[simp, grind =] theorem schultzAuxD_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzAuxD ξ 0 ω = 0 := by simp [schultzAuxD_def]
/-- Base value `schultzAuxD ξ 1 ω = 544`. -/
theorem schultzAuxD_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzAuxD ξ 1 ω = 544 := by
  rw [schultzAuxD_def, rootedDegDistSum_one, rootedDistSum_one]; norm_num

/-- Vertex-sum representation of `schultzAuxD` on `cyclooctaneChain ξ n ω` relative to
`attachVertex ξ n hn ω` for `1 ≤ n`. -/
theorem schultzAuxD_eq_sum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    schultzAuxD ξ n ω =
      ∑ v : Fin n × Fin 8,
        (8 * ((cyclooctaneChain ξ n ω).degree v : ℝ) + 18) *
          ((cyclooctaneChain ξ n ω).dist v (attachVertex ξ n hn ω) : ℝ) := by
  rw [schultzAuxD_def, rootedDegDistSum_eq_sum hn, rootedDistSum_eq_sum hn, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.ncard_neighborSet, cyclooctaneChain_def, attachVertex_def]; ring

/-- Four-point leading step weight `(648, 972, 1296, 1620)` for the Gutman auxiliary recurrence. -/
def gutmanWeightU : Fin 4 → ℝ | 0 => 648 | 1 => 972 | 2 => 1296 | 3 => 1620
/-- Definitional unfolding of `gutmanWeightU`. -/
theorem gutmanWeightU_def (i : Fin 4) :
    gutmanWeightU i = match i with | 0 => 648 | 1 => 972 | 2 => 1296 | 3 => 1620 := by rfl
/-- Evaluation of `gutmanWeightU` at `0 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightU_zero : gutmanWeightU 0 = 648 := by rfl
/-- Evaluation of `gutmanWeightU` at `1 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightU_one : gutmanWeightU 1 = 972 := by rfl
/-- Evaluation of `gutmanWeightU` at `2 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightU_two : gutmanWeightU 2 = 1296 := by rfl
/-- Evaluation of `gutmanWeightU` at `3 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightU_three : gutmanWeightU 3 = 1620 := by rfl

/-- Four-point constant-offset step weight `(90, 414, 738, 1062)` for the Gutman recurrence. -/
def gutmanWeightV : Fin 4 → ℝ | 0 => 90 | 1 => 414 | 2 => 738 | 3 => 1062
/-- Definitional unfolding of `gutmanWeightV`. -/
theorem gutmanWeightV_def (i : Fin 4) :
    gutmanWeightV i = match i with | 0 => 90 | 1 => 414 | 2 => 738 | 3 => 1062 := by rfl
/-- Evaluation of `gutmanWeightV` at `0 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightV_zero : gutmanWeightV 0 = 90 := by rfl
/-- Evaluation of `gutmanWeightV` at `1 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightV_one : gutmanWeightV 1 = 414 := by rfl
/-- Evaluation of `gutmanWeightV` at `2 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightV_two : gutmanWeightV 2 = 738 := by rfl
/-- Evaluation of `gutmanWeightV` at `3 : Fin 4`. -/
@[simp, grind =] theorem gutmanWeightV_three : gutmanWeightV 3 = 1062 := by rfl

/-- Gutman step linear combination `U_n = 648 Z_n^1 + 972 Z_n^2 + 1296 Z_n^3 + 1620 Z_n^4`. -/
def gutmanStepU {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ gutmanWeightU n ω
/-- Definitional unfolding of `gutmanStepU`. -/
theorem gutmanStepU_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    gutmanStepU ξ n ω = stepLinComb ξ gutmanWeightU n ω := by rfl
/-- Explicit expansion of `gutmanStepU` in terms of `choiceIndicator`. -/
theorem gutmanStepU_eq_linComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    gutmanStepU ξ n ω =
      648 * choiceIndicator ξ n 0 ω + 972 * choiceIndicator ξ n 1 ω +
        1296 * choiceIndicator ξ n 2 ω + 1620 * choiceIndicator ξ n 3 ω := by
  rw [gutmanStepU_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [gutmanWeightU_zero, gutmanWeightU_one, gutmanWeightU_two, gutmanWeightU_three]

/-- Gutman step linear combination `V_n = 90 Z_n^1 + 414 Z_n^2 + 738 Z_n^3 + 1062 Z_n^4`. -/
def gutmanStepV {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ gutmanWeightV n ω
/-- Definitional unfolding of `gutmanStepV`. -/
theorem gutmanStepV_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    gutmanStepV ξ n ω = stepLinComb ξ gutmanWeightV n ω := by rfl
/-- Explicit expansion of `gutmanStepV` in terms of `choiceIndicator`. -/
theorem gutmanStepV_eq_linComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    gutmanStepV ξ n ω =
      90 * choiceIndicator ξ n 0 ω + 414 * choiceIndicator ξ n 1 ω +
        738 * choiceIndicator ξ n 2 ω + 1062 * choiceIndicator ξ n 3 ω := by
  rw [gutmanStepV_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [gutmanWeightV_zero, gutmanWeightV_one, gutmanWeightV_two, gutmanWeightV_three]

/-- Four-point leading step weight `(576, 864, 1152, 1440)` for the Schultz auxiliary recurrence. -/
def schultzWeightU : Fin 4 → ℝ | 0 => 576 | 1 => 864 | 2 => 1152 | 3 => 1440
/-- Definitional unfolding of `schultzWeightU`. -/
theorem schultzWeightU_def (i : Fin 4) :
    schultzWeightU i = match i with | 0 => 576 | 1 => 864 | 2 => 1152 | 3 => 1440 := by rfl
/-- Evaluation of `schultzWeightU` at `0 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightU_zero : schultzWeightU 0 = 576 := by rfl
/-- Evaluation of `schultzWeightU` at `1 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightU_one : schultzWeightU 1 = 864 := by rfl
/-- Evaluation of `schultzWeightU` at `2 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightU_two : schultzWeightU 2 = 1152 := by rfl
/-- Evaluation of `schultzWeightU` at `3 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightU_three : schultzWeightU 3 = 1440 := by rfl

/-- Four-point constant-offset step weight `(40, 328, 616, 904)` for the Schultz recurrence. -/
def schultzWeightV : Fin 4 → ℝ | 0 => 40 | 1 => 328 | 2 => 616 | 3 => 904
/-- Definitional unfolding of `schultzWeightV`. -/
theorem schultzWeightV_def (i : Fin 4) :
    schultzWeightV i = match i with | 0 => 40 | 1 => 328 | 2 => 616 | 3 => 904 := by rfl
/-- Evaluation of `schultzWeightV` at `0 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightV_zero : schultzWeightV 0 = 40 := by rfl
/-- Evaluation of `schultzWeightV` at `1 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightV_one : schultzWeightV 1 = 328 := by rfl
/-- Evaluation of `schultzWeightV` at `2 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightV_two : schultzWeightV 2 = 616 := by rfl
/-- Evaluation of `schultzWeightV` at `3 : Fin 4`. -/
@[simp, grind =] theorem schultzWeightV_three : schultzWeightV 3 = 904 := by rfl

/-- Schultz step linear combination `U'_n = 576 Z_n^1 + 864 Z_n^2 + 1152 Z_n^3 + 1440 Z_n^4`. -/
def schultzStepU {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ schultzWeightU n ω
/-- Definitional unfolding of `schultzStepU`. -/
theorem schultzStepU_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    schultzStepU ξ n ω = stepLinComb ξ schultzWeightU n ω := by rfl
/-- Explicit expansion of `schultzStepU` in terms of `choiceIndicator`. -/
theorem schultzStepU_eq_linComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    schultzStepU ξ n ω =
      576 * choiceIndicator ξ n 0 ω + 864 * choiceIndicator ξ n 1 ω +
        1152 * choiceIndicator ξ n 2 ω + 1440 * choiceIndicator ξ n 3 ω := by
  rw [schultzStepU_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [schultzWeightU_zero, schultzWeightU_one, schultzWeightU_two, schultzWeightU_three]

/-- Schultz step linear combination `V'_n = 40 Z_n^1 + 328 Z_n^2 + 616 Z_n^3 + 904 Z_n^4`. -/
def schultzStepV {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) : ℝ :=
  stepLinComb ξ schultzWeightV n ω
/-- Definitional unfolding of `schultzStepV`. -/
theorem schultzStepV_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    schultzStepV ξ n ω = stepLinComb ξ schultzWeightV n ω := by rfl
/-- Explicit expansion of `schultzStepV` in terms of `choiceIndicator`. -/
theorem schultzStepV_eq_linComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    schultzStepV ξ n ω =
      40 * choiceIndicator ξ n 0 ω + 328 * choiceIndicator ξ n 1 ω +
        616 * choiceIndicator ξ n 2 ω + 904 * choiceIndicator ξ n 3 ω := by
  rw [schultzStepV_def, stepLinComb_def, Fin.sum_univ_four]
  simp only [schultzWeightV_zero, schultzWeightV_one, schultzWeightV_two, schultzWeightV_three]

/-! ### 2. Pointwise Recurrences, Choice-Indicator Identities, and Double-Sum Expansions -/

private lemma mul_choiceIndicator_of_step {Ω : Type*} {ξ : ℕ → Ω → Fin 4} {R : ℕ → Ω → ℝ}
    {u v : Fin 4 → ℝ} {n : ℕ} {ω : Ω}
    (hstep : R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    (i : Fin 4) :
    R n ω * choiceIndicator ξ n i ω =
      (R (n - 1) ω + u i * (n : ℝ) - v i) * choiceIndicator ξ n i ω := by
  by_cases hi : ξ n ω = i
  · rw [choiceIndicator_of_eq hi, mul_one, mul_one, hstep, stepLinComb_eq_apply,
      stepLinComb_eq_apply, hi]
    ring
  · rw [choiceIndicator_of_ne hi, mul_zero, mul_zero]

private lemma sum_Icc_one_append {M : Type*} [AddCommMonoid M] (f : ℕ → M) {m : ℕ}
    (hm : 1 ≤ m) : ∑ k ∈ Finset.Icc 1 m, f k = (∑ k ∈ Finset.Icc 1 (m - 1), f k) + f m := by
  have hset : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
  rw [hset, Finset.sum_insert hnot, add_comm]

private lemma doubleSum_Icc_eq_weightedSum (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 (a - 1), f b) =
      ∑ b ∈ Finset.Icc 1 (n - 2), ((n : ℝ) - (b : ℝ) - 1) * f b := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · simp
  · rw [Nat.add_sub_cancel, sum_Icc_one_append _ hm, ih]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · have hm1 : 1 ≤ m - 1 := by omega
      have htop : m + 1 - 2 = m - 1 := by omega
      have hsub : m - 1 - 1 = m - 2 := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm
      rw [htop, sum_Icc_one_append (fun b ↦ f b) hm1,
        sum_Icc_one_append (fun b ↦ (((m + 1 : ℕ) : ℝ) - (b : ℝ) - 1) * f b) hm1, hsub]
      have htail : f (m - 1) = (((m + 1 : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ) - 1) * f (m - 1) := by
        rw [hcast]; push_cast; ring
      have hhead : (∑ b ∈ Finset.Icc 1 (m - 2), ((m : ℝ) - (b : ℝ) - 1) * f b) +
          (∑ b ∈ Finset.Icc 1 (m - 2), f b) =
            ∑ b ∈ Finset.Icc 1 (m - 2), (((m + 1 : ℕ) : ℝ) - (b : ℝ) - 1) * f b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        push_cast; ring
      rw [← add_assoc, hhead, ← htail]

/-- Pointwise one-step recurrence for `gutmanChain` in terms of `gutmanAuxC` for `1 ≤ n`. -/
theorem gutmanChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    gutmanChain ξ (n + 1) ω = gutmanChain ξ n ω + gutmanAuxC ξ n ω + 882 * (n : ℝ) + 239 :=
  gutmanIndex_cyclooctaneChain_succ ξ hn ω

/-- Pointwise one-step linear recurrence `C_n = C_{n-1} + n U_n - V_n` for `gutmanAuxC` (`2 ≤ n`).
-/
theorem gutmanAuxC_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    gutmanAuxC ξ n ω =
      gutmanAuxC ξ (n - 1) ω + (n : ℝ) * gutmanStepU ξ n ω - gutmanStepV ξ n ω := by
  rw [gutmanAuxC_def, gutmanAuxC_def, rootedDegDistSum_chainOffsets_step ξ hn ω,
    gutmanStepU_def, gutmanStepV_def, stepLinComb_eq_apply, stepLinComb_eq_apply]
  generalize ξ n ω = c; fin_cases c <;> simp <;> ring

/-- First attachment-branch identity `C_n Z_n^1 = (C_{n-1} + 648 n - 90) Z_n^1` (`2 ≤ n`). -/
theorem gutmanAuxC_mul_choiceIndicator_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : gutmanAuxC ξ n ω * choiceIndicator ξ n 0 ω =
      (gutmanAuxC ξ (n - 1) ω + 648 * (n : ℝ) - 90) * choiceIndicator ξ n 0 ω :=
  mul_choiceIndicator_of_step (gutmanAuxC_step ξ hn ω) 0
/-- Second attachment-branch identity `C_n Z_n^2 = (C_{n-1} + 972 n - 414) Z_n^2` (`2 ≤ n`). -/
theorem gutmanAuxC_mul_choiceIndicator_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : gutmanAuxC ξ n ω * choiceIndicator ξ n 1 ω =
      (gutmanAuxC ξ (n - 1) ω + 972 * (n : ℝ) - 414) * choiceIndicator ξ n 1 ω :=
  mul_choiceIndicator_of_step (gutmanAuxC_step ξ hn ω) 1
/-- Third attachment-branch identity `C_n Z_n^3 = (C_{n-1} + 1296 n - 738) Z_n^3` (`2 ≤ n`). -/
theorem gutmanAuxC_mul_choiceIndicator_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : gutmanAuxC ξ n ω * choiceIndicator ξ n 2 ω =
      (gutmanAuxC ξ (n - 1) ω + 1296 * (n : ℝ) - 738) * choiceIndicator ξ n 2 ω :=
  mul_choiceIndicator_of_step (gutmanAuxC_step ξ hn ω) 2
/-- Fourth attachment-branch identity `C_n Z_n^4 = (C_{n-1} + 1620 n - 1062) Z_n^4` (`2 ≤ n`). -/
theorem gutmanAuxC_mul_choiceIndicator_three {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : gutmanAuxC ξ n ω * choiceIndicator ξ n 3 ω =
      (gutmanAuxC ξ (n - 1) ω + 1620 * (n : ℝ) - 1062) * choiceIndicator ξ n 3 ω :=
  mul_choiceIndicator_of_step (gutmanAuxC_step ξ hn ω) 3

/-- Exact telescoping double-sum expansion of `gutmanChain ξ n ω` for `1 ≤ n`. -/
theorem gutmanChain_eq_doubleSum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    gutmanChain ξ n ω = gutmanChain ξ 1 ω +
      (∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 (a - 1),
        (((b : ℝ) + 1) * gutmanStepU ξ (b + 1) ω - gutmanStepV ξ (b + 1) ω)) +
      ((n : ℝ) - 1) * gutmanAuxC ξ 1 ω + ∑ a ∈ Finset.Icc 1 (n - 1), (882 * (a : ℝ) + 239) := by
  have hrec := eq_doubleSum_of_chainRecurrence (gutmanChain_one ξ) (gutmanAuxC_one ξ)
    (fun m hm ↦ gutmanChain_succ ξ hm) (fun m hm ↦ gutmanAuxC_step ξ hm) hn ω
  rw [doubleSum_Icc_eq_weightedSum _ hn, gutmanChain_one, gutmanAuxC_one]
  simp_rw [gutmanStepU_def, gutmanStepV_def]; linarith

/-- Pointwise one-step recurrence for `schultzChain` in terms of `schultzAuxD` for `1 ≤ n`. -/
theorem schultzChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    schultzChain ξ (n + 1) ω = schultzChain ξ n ω + schultzAuxD ξ n ω + 824 * (n : ℝ) + 248 := by
  rw [schultzChain_def, schultzChain_def, schultzIndex_cyclooctaneChain_succ ξ hn ω,
    schultzAuxD_def]; ring

/-- Pointwise one-step linear recurrence `D_n = D_{n-1} + n U'_n - V'_n` for `schultzAuxD`
(`2 ≤ n`). -/
theorem schultzAuxD_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    schultzAuxD ξ n ω =
      schultzAuxD ξ (n - 1) ω + (n : ℝ) * schultzStepU ξ n ω - schultzStepV ξ n ω := by
  rw [schultzAuxD_def, schultzAuxD_def, rootedDegDistSum_chainOffsets_step ξ hn ω,
    rootedDistSum_chainOffsets_step ξ hn ω, schultzStepU_def, schultzStepV_def,
    stepLinComb_eq_apply, stepLinComb_eq_apply]
  generalize ξ n ω = c; fin_cases c <;> simp <;> ring

/-- First attachment-branch identity `D_n Z_n^1 = (D_{n-1} + 576 n - 40) Z_n^1` (`2 ≤ n`). -/
theorem schultzAuxD_mul_choiceIndicator_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : schultzAuxD ξ n ω * choiceIndicator ξ n 0 ω =
      (schultzAuxD ξ (n - 1) ω + 576 * (n : ℝ) - 40) * choiceIndicator ξ n 0 ω :=
  mul_choiceIndicator_of_step (schultzAuxD_step ξ hn ω) 0
/-- Second attachment-branch identity `D_n Z_n^2 = (D_{n-1} + 864 n - 328) Z_n^2` (`2 ≤ n`). -/
theorem schultzAuxD_mul_choiceIndicator_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : schultzAuxD ξ n ω * choiceIndicator ξ n 1 ω =
      (schultzAuxD ξ (n - 1) ω + 864 * (n : ℝ) - 328) * choiceIndicator ξ n 1 ω :=
  mul_choiceIndicator_of_step (schultzAuxD_step ξ hn ω) 1
/-- Third attachment-branch identity `D_n Z_n^3 = (D_{n-1} + 1152 n - 616) Z_n^3` (`2 ≤ n`). -/
theorem schultzAuxD_mul_choiceIndicator_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : schultzAuxD ξ n ω * choiceIndicator ξ n 2 ω =
      (schultzAuxD ξ (n - 1) ω + 1152 * (n : ℝ) - 616) * choiceIndicator ξ n 2 ω :=
  mul_choiceIndicator_of_step (schultzAuxD_step ξ hn ω) 2
/-- Fourth attachment-branch identity `D_n Z_n^4 = (D_{n-1} + 1440 n - 904) Z_n^4` (`2 ≤ n`). -/
theorem schultzAuxD_mul_choiceIndicator_three {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) : schultzAuxD ξ n ω * choiceIndicator ξ n 3 ω =
      (schultzAuxD ξ (n - 1) ω + 1440 * (n : ℝ) - 904) * choiceIndicator ξ n 3 ω :=
  mul_choiceIndicator_of_step (schultzAuxD_step ξ hn ω) 3

/-- Exact telescoping double-sum expansion of `schultzChain ξ n ω` for `1 ≤ n`. -/
theorem schultzChain_eq_doubleSum {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    schultzChain ξ n ω = schultzChain ξ 1 ω +
      (∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 (a - 1),
        (((b : ℝ) + 1) * schultzStepU ξ (b + 1) ω - schultzStepV ξ (b + 1) ω)) +
      ((n : ℝ) - 1) * schultzAuxD ξ 1 ω + ∑ a ∈ Finset.Icc 1 (n - 1), (824 * (a : ℝ) + 248) := by
  have hrec := eq_doubleSum_of_chainRecurrence (schultzChain_one ξ) (schultzAuxD_one ξ)
    (fun m hm ↦ schultzChain_succ ξ hm) (fun m hm ↦ schultzAuxD_step ξ hm) hn ω
  rw [doubleSum_Icc_eq_weightedSum _ hn, schultzChain_one, schultzAuxD_one]
  simp_rw [schultzStepU_def, schultzStepV_def]; linarith

/-! ### 3. Expected Values of the Gutman and Schultz Indices and Discrepancy Counterexamples -/

private def degDistWeightU : Fin 4 → ℝ | 0 => 36 | 1 => 54 | 2 => 72 | 3 => 90
private def degDistWeightV : Fin 4 → ℝ | 0 => 5 | 1 => 23 | 2 => 41 | 3 => 59
private def distWeightU : Fin 4 → ℝ | 0 => 16 | 1 => 24 | 2 => 32 | 3 => 40
private def distWeightV : Fin 4 → ℝ | 0 => 0 | 1 => 8 | 2 => 16 | 3 => 24

private lemma rootedDegDistSum_step_linComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    rootedDegDistSum n (chainOffsets ξ ω) =
      rootedDegDistSum (n - 1) (chainOffsets ξ ω) +
        (n : ℝ) * stepLinComb ξ degDistWeightU n ω - stepLinComb ξ degDistWeightV n ω := by
  rw [rootedDegDistSum_chainOffsets_step ξ hn ω, stepLinComb_eq_apply, stepLinComb_eq_apply]
  generalize ξ n ω = c; fin_cases c <;> simp [degDistWeightU, degDistWeightV] <;> ring

private lemma rootedDistSum_step_linComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (ω : Ω) :
    rootedDistSum n (chainOffsets ξ ω) =
      rootedDistSum (n - 1) (chainOffsets ξ ω) +
        (n : ℝ) * stepLinComb ξ distWeightU n ω - stepLinComb ξ distWeightV n ω := by
  rw [rootedDistSum_chainOffsets_step ξ hn ω, stepLinComb_eq_apply, stepLinComb_eq_apply]
  generalize ξ n ω = c; fin_cases c <;> simp [distWeightU, distWeightV] <;> ring

/-- Base value `gutmanAuxA P ξ 1 = 32` on any probability space. -/
theorem gutmanAuxA_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → Fin 4) : gutmanAuxA P ξ 1 = 32 := by
  rw [gutmanAuxA_def]; simp_rw [rootedDegDistSum_one]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Closed-form quadratic expression for the expected rooted degree-distance sum `A_n` (`1 ≤ n`). -/
theorem gutmanAuxA_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    gutmanAuxA P ξ n = (45 - 27 * p₁ - 18 * p₂ - 9 * p₃) * (n : ℝ) ^ 2 +
      (27 * p₁ + 18 * p₂ + 9 * p₃ - 14) * (n : ℝ) + 1 := by
  rw [gutmanAuxA_def, integral_aux_of_chainRecurrence hstep
    (fun ω ↦ rootedDegDistSum_one (chainOffsets ξ ω))
    (fun m hm ω ↦ rootedDegDistSum_step_linComb ξ hm ω) hn]
  simp only [fourPointMean_def, Fin.sum_univ_four, degDistWeightU, degDistWeightV,
    stepProb_zero, stepProb_one, stepProb_two, stepProb_three]; ring

/-- One-step recurrence for `gutmanAuxA P ξ n` (`2 ≤ n`) under `HasStepDist`. -/
theorem gutmanAuxA_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 2 ≤ n) :
    gutmanAuxA P ξ n = gutmanAuxA P ξ (n - 1) + (90 - 54 * p₁ - 36 * p₂ - 18 * p₃) * (n : ℝ) +
      (54 * p₁ + 36 * p₂ + 18 * p₃ - 59) := by
  rw [gutmanAuxA_eq hstep (by omega), gutmanAuxA_eq hstep (by omega),
    Nat.cast_sub (le_trans one_le_two hn)]; push_cast; ring

/-- Repaired closed-form cubic expectation of the Gutman index `Gut(COC_n)` for `1 ≤ n` under
`HasStepDist` (with exact linear coefficient `77 - 324 p₁ - 216 p₂ - 108 p₃`). -/
theorem expected_gutmanChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, gutmanChain ξ n ω ∂P = (270 - 162 * p₁ - 108 * p₂ - 54 * p₃) * (n : ℝ) ^ 3 +
      (486 * p₁ + 324 * p₂ + 162 * p₃ - 90) * (n : ℝ) ^ 2 +
      (77 - 324 * p₁ - 216 * p₂ - 108 * p₃) * (n : ℝ) - 1 := by
  rw [integral_of_chainRecurrence hstep (gutmanChain_one ξ) (gutmanAuxC_one ξ)
    (fun m hm ↦ gutmanChain_succ ξ hm) (fun m hm ↦ gutmanAuxC_step ξ hm) hn]
  simp only [fourPointMean_def, Fin.sum_univ_four, gutmanWeightU_zero, gutmanWeightU_one,
    gutmanWeightU_two, gutmanWeightU_three, gutmanWeightV_zero, gutmanWeightV_one,
    gutmanWeightV_two, gutmanWeightV_three, stepProb_zero, stepProb_one, stepProb_two,
    stepProb_three]; ring

/-- Repaired closed-form cubic expectation of `gutmanChain` under standing `Hypothesis1`. -/
theorem expected_gutmanChain_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, gutmanChain ξ n ω ∂P = (270 - 162 * p₁ - 108 * p₂ - 54 * p₃) * (n : ℝ) ^ 3 +
      (486 * p₁ + 324 * p₂ + 162 * p₃ - 90) * (n : ℝ) ^ 2 +
      (77 - 324 * p₁ - 216 * p₂ - 108 * p₃) * (n : ℝ) - 1 :=
  expected_gutmanChain h1.hasStepDist hn

/-- One-step expectation recurrence `𝔼[Gut(COC_{n+1})] = 𝔼[Gut(COC_n)] + 18 A_n + 882 n + 239`
for `1 ≤ n` under `HasStepDist`. -/
theorem expected_gutmanChain_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, gutmanChain ξ (n + 1) ω ∂P =
      (∫ ω, gutmanChain ξ n ω ∂P) + 18 * gutmanAuxA P ξ n + 882 * (n : ℝ) + 239 := by
  rw [expected_gutmanChain hstep (by omega), expected_gutmanChain hstep hn,
    gutmanAuxA_eq hstep hn]; push_cast; ring

/-- Base value `schultzAuxB P ξ 1 = 16` on any probability space. -/
theorem schultzAuxB_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → Fin 4) : schultzAuxB P ξ 1 = 16 := by
  rw [schultzAuxB_def]; simp_rw [rootedDistSum_one]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Closed-form quadratic expression for the expected rooted distance sum `B_n` (`1 ≤ n`). -/
theorem schultzAuxB_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    schultzAuxB P ξ n = (20 - 12 * p₁ - 8 * p₂ - 4 * p₃) * (n : ℝ) ^ 2 +
      (12 * p₁ + 8 * p₂ + 4 * p₃ - 4) * (n : ℝ) := by
  rw [schultzAuxB_def, integral_aux_of_chainRecurrence hstep
    (fun ω ↦ rootedDistSum_one (chainOffsets ξ ω))
    (fun m hm ω ↦ rootedDistSum_step_linComb ξ hm ω) hn]
  simp only [fourPointMean_def, Fin.sum_univ_four, distWeightU, distWeightV,
    stepProb_zero, stepProb_one, stepProb_two, stepProb_three]; ring

/-- One-step recurrence for `schultzAuxB P ξ n` (`2 ≤ n`) under `HasStepDist`. -/
theorem schultzAuxB_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 2 ≤ n) :
    schultzAuxB P ξ n = schultzAuxB P ξ (n - 1) + (40 - 24 * p₁ - 16 * p₂ - 8 * p₃) * (n : ℝ) +
      (24 * p₁ + 16 * p₂ + 8 * p₃ - 24) := by
  rw [schultzAuxB_eq hstep (by omega), schultzAuxB_eq hstep (by omega),
    Nat.cast_sub (le_trans one_le_two hn)]; push_cast; ring

/-- Repaired closed-form cubic expectation of the Schultz index `S(COC_n)` for `1 ≤ n` under
`HasStepDist` (matching the proof conclusion with `- 40` in `n²` and `56` in `n`). -/
theorem expected_schultzChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, schultzChain ξ n ω ∂P = (240 - 144 * p₁ - 96 * p₂ - 48 * p₃) * (n : ℝ) ^ 3 +
      (432 * p₁ + 288 * p₂ + 144 * p₃ - 40) * (n : ℝ) ^ 2 +
      (56 - 288 * p₁ - 192 * p₂ - 96 * p₃) * (n : ℝ) := by
  rw [integral_of_chainRecurrence hstep (schultzChain_one ξ) (schultzAuxD_one ξ)
    (fun m hm ↦ schultzChain_succ ξ hm) (fun m hm ↦ schultzAuxD_step ξ hm) hn]
  simp only [fourPointMean_def, Fin.sum_univ_four, schultzWeightU_zero, schultzWeightU_one,
    schultzWeightU_two, schultzWeightU_three, schultzWeightV_zero, schultzWeightV_one,
    schultzWeightV_two, schultzWeightV_three, stepProb_zero, stepProb_one, stepProb_two,
    stepProb_three]; ring

/-- Repaired closed-form cubic expectation of `schultzChain` under standing `Hypothesis1`. -/
theorem expected_schultzChain_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, schultzChain ξ n ω ∂P = (240 - 144 * p₁ - 96 * p₂ - 48 * p₃) * (n : ℝ) ^ 3 +
      (432 * p₁ + 288 * p₂ + 144 * p₃ - 40) * (n : ℝ) ^ 2 +
      (56 - 288 * p₁ - 192 * p₂ - 96 * p₃) * (n : ℝ) :=
  expected_schultzChain h1.hasStepDist hn

/-- One-step expectation recurrence `𝔼[S(COC_{n+1})] = 𝔼[S(COC_n)] + 8 A_n + 18 B_n + 824 n + 248`
for `1 ≤ n` under `HasStepDist`. -/
theorem expected_schultzChain_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, schultzChain ξ (n + 1) ω ∂P =
      (∫ ω, schultzChain ξ n ω ∂P) + 8 * gutmanAuxA P ξ n + 18 * schultzAuxB P ξ n +
        824 * (n : ℝ) + 248 := by
  rw [expected_schultzChain hstep (by omega), expected_schultzChain hstep hn,
    gutmanAuxA_eq hstep hn, schultzAuxB_eq hstep hn]; push_cast; ring

/-- Uniform interior probabilities `(1 / 4, 1 / 4, 1 / 4)` satisfy `Hypothesis2`. -/
theorem hypothesis2_quarter : Hypothesis2 (1 / 4) (1 / 4) (1 / 4) := by
  rw [hypothesis2_iff]; norm_num
/-- On `canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter`, the coordinate process
`canonicalChoice` satisfies `Hypothesis1`. -/
theorem hypothesis1_quarter :
    Hypothesis1 (canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter)
      canonicalChoice (1 / 4) (1 / 4) (1 / 4) :=
  hypothesis1_canonicalChainMeasure hypothesis2_quarter

/-- Counterexample on the canonical probability space with uniform interior probabilities
`(1 / 4, 1 / 4, 1 / 4)` showing that the displayed Gutman expectation polynomial with linear
constant `95` in place of `77` differs from `∫ ω, gutmanChain canonicalChoice n ω ∂P` for every
`1 ≤ n` (in particular `256 ≠ 274` at `n = 1` and `6224 ≠ 6278` at `n = 3`). -/
theorem counterexample_thm_2_1_paper_formula :
    let P := canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter
    let p₁ : ℝ := 1 / 4; let p₂ : ℝ := 1 / 4; let p₃ : ℝ := 1 / 4
    let paperFormula : ℕ → ℝ := fun n ↦
      (270 - 162 * p₁ - 108 * p₂ - 54 * p₃) * (n : ℝ) ^ 3 +
        (486 * p₁ + 324 * p₂ + 162 * p₃ - 90) * (n : ℝ) ^ 2 +
        (95 - 324 * p₁ - 216 * p₂ - 108 * p₃) * (n : ℝ) - 1
    (∀ n : ℕ, 1 ≤ n → (∫ ω, gutmanChain canonicalChoice n ω ∂P) ≠ paperFormula n) ∧
      (∫ ω, gutmanChain canonicalChoice 1 ω ∂P) = 256 ∧ paperFormula 1 = 274 ∧
      (∫ ω, gutmanChain canonicalChoice 3 ω ∂P) = 6224 ∧ paperFormula 3 = 6278 := by
  have hexp : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, gutmanChain canonicalChoice n ω
        ∂(canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter) =
      189 * (n : ℝ) ^ 3 + 153 * (n : ℝ) ^ 2 - 85 * (n : ℝ) - 1 := fun n hn ↦ by
    rw [expected_gutmanChain hypothesis1_quarter.hasStepDist hn]; ring
  refine ⟨fun n hn hEq ↦ ?_, hexp 1 le_rfl ▸ by norm_num, by norm_num,
    hexp 3 (by omega) ▸ by norm_num, by norm_num⟩
  rw [hexp n hn] at hEq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only at hEq; linarith

/-- Counterexample on the canonical probability space with uniform interior probabilities
`(1 / 4, 1 / 4, 1 / 4)` showing that the displayed Schultz expectation statement with `- 80 n²` and
`96 n` in place of `- 40 n²` and `56 n` differs from `∫ ω, schultzChain canonicalChoice n ω ∂P` for
every `2 ≤ n` (in particular `1872 ≠ 1792` at `n = 2` and `5856 ≠ 5616` at `n = 3`). -/
theorem counterexample_thm_2_2_paper_statement :
    let P := canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter
    let p₁ : ℝ := 1 / 4; let p₂ : ℝ := 1 / 4; let p₃ : ℝ := 1 / 4
    let paperFormula : ℕ → ℝ := fun n ↦
      (240 - 144 * p₁ - 96 * p₂ - 48 * p₃) * (n : ℝ) ^ 3 +
        (432 * p₁ + 288 * p₂ + 144 * p₃ - 80) * (n : ℝ) ^ 2 +
        (96 - 288 * p₁ - 192 * p₂ - 96 * p₃) * (n : ℝ)
    (∀ n : ℕ, 2 ≤ n → (∫ ω, schultzChain canonicalChoice n ω ∂P) ≠ paperFormula n) ∧
      (∫ ω, schultzChain canonicalChoice 2 ω ∂P) = 1872 ∧ paperFormula 2 = 1792 ∧
      (∫ ω, schultzChain canonicalChoice 3 ω ∂P) = 5856 ∧ paperFormula 3 = 5616 := by
  have hexp : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, schultzChain canonicalChoice n ω
        ∂(canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter) =
      168 * (n : ℝ) ^ 3 + 176 * (n : ℝ) ^ 2 - 88 * (n : ℝ) := fun n hn ↦ by
    rw [expected_schultzChain hypothesis1_quarter.hasStepDist hn]; ring
  refine ⟨fun n hn hEq ↦ ?_, hexp 2 (by omega) ▸ by norm_num, by norm_num,
    hexp 3 (by omega) ▸ by norm_num, by norm_num⟩
  rw [hexp n (le_trans one_le_two hn)] at hEq
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only at hEq; nlinarith

/-! ### 4. Variances, Asymptotic Normality, Discrepancy Counterexample, and Joint Non-Vacuity -/

/-- Repaired step-variance parameter `σ₁²` for the Gutman index (using exact weight `1296` for the
third attachment type). -/
def gutmanSigmaSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  648 ^ 2 * p₁ + 972 ^ 2 * p₂ + 1296 ^ 2 * p₃ + 1620 ^ 2 * (1 - p₁ - p₂ - p₃) -
    (648 * p₁ + 972 * p₂ + 1296 * p₃ + 1620 * (1 - p₁ - p₂ - p₃)) ^ 2
/-- Definitional unfolding of `gutmanSigmaSq`. -/
theorem gutmanSigmaSq_def (p₁ p₂ p₃ : ℝ) : gutmanSigmaSq p₁ p₂ p₃ =
    648 ^ 2 * p₁ + 972 ^ 2 * p₂ + 1296 ^ 2 * p₃ + 1620 ^ 2 * (1 - p₁ - p₂ - p₃) -
      (648 * p₁ + 972 * p₂ + 1296 * p₃ + 1620 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl
/-- `gutmanSigmaSq p₁ p₂ p₃` equals `fourPointVar p₁ p₂ p₃ gutmanWeightU`. -/
theorem gutmanSigmaSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    gutmanSigmaSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ gutmanWeightU := by
  rw [gutmanSigmaSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, gutmanWeightU_zero, gutmanWeightU_one, gutmanWeightU_two,
    gutmanWeightU_three, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
/-- Step-variance parameter `σ̃₁²` for the Gutman offset linear combination `gutmanStepV`. -/
def gutmanSigmaTildeSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  90 ^ 2 * p₁ + 414 ^ 2 * p₂ + 738 ^ 2 * p₃ + 1062 ^ 2 * (1 - p₁ - p₂ - p₃) -
    (90 * p₁ + 414 * p₂ + 738 * p₃ + 1062 * (1 - p₁ - p₂ - p₃)) ^ 2
/-- Definitional unfolding of `gutmanSigmaTildeSq`. -/
theorem gutmanSigmaTildeSq_def (p₁ p₂ p₃ : ℝ) : gutmanSigmaTildeSq p₁ p₂ p₃ =
    90 ^ 2 * p₁ + 414 ^ 2 * p₂ + 738 ^ 2 * p₃ + 1062 ^ 2 * (1 - p₁ - p₂ - p₃) -
      (90 * p₁ + 414 * p₂ + 738 * p₃ + 1062 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl
/-- `gutmanSigmaTildeSq p₁ p₂ p₃` equals `fourPointVar p₁ p₂ p₃ gutmanWeightV`. -/
theorem gutmanSigmaTildeSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    gutmanSigmaTildeSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ gutmanWeightV := by
  rw [gutmanSigmaTildeSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, gutmanWeightV_zero, gutmanWeightV_one, gutmanWeightV_two,
    gutmanWeightV_three, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
/-- Repaired step-covariance parameter `r₁` between `gutmanStepU` and `gutmanStepV` (using exact
weight `1296` for the third attachment type). -/
def gutmanCovR (p₁ p₂ p₃ : ℝ) : ℝ :=
  -(648 * p₁ + 972 * p₂ + 1296 * p₃ + 1620 * (1 - p₁ - p₂ - p₃)) *
      (90 * p₁ + 414 * p₂ + 738 * p₃ + 1062 * (1 - p₁ - p₂ - p₃)) +
    648 * 90 * p₁ + 972 * 414 * p₂ + 1296 * 738 * p₃ + 1620 * 1062 * (1 - p₁ - p₂ - p₃)
/-- Definitional unfolding of `gutmanCovR`. -/
theorem gutmanCovR_def (p₁ p₂ p₃ : ℝ) : gutmanCovR p₁ p₂ p₃ =
    -(648 * p₁ + 972 * p₂ + 1296 * p₃ + 1620 * (1 - p₁ - p₂ - p₃)) *
        (90 * p₁ + 414 * p₂ + 738 * p₃ + 1062 * (1 - p₁ - p₂ - p₃)) +
      648 * 90 * p₁ + 972 * 414 * p₂ + 1296 * 738 * p₃ + 1620 * 1062 * (1 - p₁ - p₂ - p₃) := by rfl
/-- `gutmanCovR p₁ p₂ p₃` equals `fourPointCov p₁ p₂ p₃ gutmanWeightU gutmanWeightV`. -/
theorem gutmanCovR_eq_fourPointCov (p₁ p₂ p₃ : ℝ) :
    gutmanCovR p₁ p₂ p₃ = fourPointCov p₁ p₂ p₃ gutmanWeightU gutmanWeightV := by
  rw [gutmanCovR_def, fourPointCov_def, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, gutmanWeightU_zero, gutmanWeightU_one, gutmanWeightU_two,
    gutmanWeightU_three, gutmanWeightV_zero, gutmanWeightV_one, gutmanWeightV_two,
    gutmanWeightV_three, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]; ring

/-- Variance of `gutmanStepU ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_gutmanStepU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (gutmanStepU ξ b) P = gutmanSigmaSq p₁ p₂ p₃ := by
  change variance (stepLinComb ξ gutmanWeightU b) P = _
  rw [variance_stepLinComb hstep gutmanWeightU hb, gutmanSigmaSq_eq_fourPointVar]
/-- Variance of `gutmanStepV ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_gutmanStepV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (gutmanStepV ξ b) P = gutmanSigmaTildeSq p₁ p₂ p₃ := by
  change variance (stepLinComb ξ gutmanWeightV b) P = _
  rw [variance_stepLinComb hstep gutmanWeightV hb, gutmanSigmaTildeSq_eq_fourPointVar]
/-- Covariance of `gutmanStepU ξ b` and `gutmanStepV ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem covariance_gutmanStepU_gutmanStepV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    covariance (gutmanStepU ξ b) (gutmanStepV ξ b) P = gutmanCovR p₁ p₂ p₃ := by
  change covariance (stepLinComb ξ gutmanWeightU b) (stepLinComb ξ gutmanWeightV b) P = _
  rw [covariance_stepLinComb hstep gutmanWeightU gutmanWeightV hb, gutmanCovR_eq_fourPointCov]

/-- Quintic variance representation of `gutmanChain ξ n` (`1 ≤ n`) via `varianceQuintic` under
`Hypothesis1` alone. -/
theorem variance_gutmanChain_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    variance (gutmanChain ξ n) P = varianceQuintic (gutmanSigmaSq p₁ p₂ p₃)
      (gutmanSigmaTildeSq p₁ p₂ p₃) (gutmanCovR p₁ p₂ p₃) n := by
  rw [variance_of_chainRecurrence h1 (gutmanChain_one ξ) (gutmanAuxC_one ξ)
    (fun m hm ↦ gutmanChain_succ ξ hm) (fun m hm ↦ gutmanAuxC_step ξ hm) hn,
    ← gutmanSigmaSq_eq_fourPointVar, ← gutmanSigmaTildeSq_eq_fourPointVar,
    ← gutmanCovR_eq_fourPointCov]
/-- Repaired exact quintic variance polynomial for the Gutman index `Gut(COC_n)` (`1 ≤ n`). -/
theorem variance_gutmanChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    variance (gutmanChain ξ n) P = (1 / 30 : ℝ) * (gutmanSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
      5 * gutmanCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 + 10 * gutmanSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
      (65 * gutmanCovR p₁ p₂ p₃ - 30 * gutmanSigmaSq p₁ p₂ p₃ -
        45 * gutmanSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
      (59 * gutmanSigmaSq p₁ p₂ p₃ + 65 * gutmanSigmaTildeSq p₁ p₂ p₃ -
        120 * gutmanCovR p₁ p₂ p₃) * (n : ℝ) +
      (60 * gutmanCovR p₁ p₂ p₃ - 30 * gutmanSigmaSq p₁ p₂ p₃ -
        30 * gutmanSigmaTildeSq p₁ p₂ p₃)) := by
  rw [variance_gutmanChain_of_hypothesis1 h1 hn, varianceQuintic_def]
/-- Strict positivity of `variance (gutmanChain ξ n) P` for all `3 ≤ n` under `Hypothesis1` and
`Hypothesis2`. -/
theorem variance_gutmanChain_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) {n : ℕ} (hn : 3 ≤ n) :
    0 < variance (gutmanChain ξ n) P :=
  variance_pos_of_chainRecurrence h1 h2 ⟨0, 1, by norm_num⟩ (gutmanChain_one ξ) (gutmanAuxC_one ξ)
    (fun m hm ↦ gutmanChain_succ ξ hm) (fun m hm ↦ gutmanAuxC_step ξ hm) hn

/-- Counterexample on the canonical probability space with uniform interior probabilities
`(1 / 4, 1 / 4, 1 / 4)` showing that replacing `1296` by the printed constant `1268` in the
Gutman variance parameters yields `127272` at `n = 3` rather than the true variance `131220` (and
differs strictly for every `3 ≤ n`). -/
theorem counterexample_thm_3_1_paper_typo_1268 :
    let P := canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter
    let p₁ : ℝ := 1 / 4; let p₂ : ℝ := 1 / 4; let p₃ : ℝ := 1 / 4
    let σSqPaper : ℝ := 648 ^ 2 * p₁ + 972 ^ 2 * p₂ + 1268 ^ 2 * p₃ +
      1620 ^ 2 * (1 - p₁ - p₂ - p₃) - (648 * p₁ + 972 * p₂ + 1268 * p₃ +
        1620 * (1 - p₁ - p₂ - p₃)) ^ 2
    let σTildeSqPaper : ℝ := 90 ^ 2 * p₁ + 414 ^ 2 * p₂ + 738 ^ 2 * p₃ +
      1062 ^ 2 * (1 - p₁ - p₂ - p₃) - (90 * p₁ + 414 * p₂ + 738 * p₃ +
        1062 * (1 - p₁ - p₂ - p₃)) ^ 2
    let rPaper : ℝ := -(648 * p₁ + 972 * p₂ + 1268 * p₃ + 1620 * (1 - p₁ - p₂ - p₃)) *
      (90 * p₁ + 414 * p₂ + 738 * p₃ + 1062 * (1 - p₁ - p₂ - p₃)) +
      648 * 90 * p₁ + 972 * 414 * p₂ + 1268 * 738 * p₃ + 1620 * 1062 * (1 - p₁ - p₂ - p₃)
    let paperVar : ℕ → ℝ := fun n ↦ (1 / 30 : ℝ) * (σSqPaper * (n : ℝ) ^ 5 -
      5 * rPaper * (n : ℝ) ^ 4 + 10 * σTildeSqPaper * (n : ℝ) ^ 3 +
      (65 * rPaper - 30 * σSqPaper - 45 * σTildeSqPaper) * (n : ℝ) ^ 2 +
      (59 * σSqPaper + 65 * σTildeSqPaper - 120 * rPaper) * (n : ℝ) +
      (60 * rPaper - 30 * σSqPaper - 30 * σTildeSqPaper))
    variance (gutmanChain canonicalChoice 3) P = 131220 ∧ paperVar 3 = 127272 ∧
      variance (gutmanChain canonicalChoice 3) P ≠ paperVar 3 ∧
      ∀ n : ℕ, 3 ≤ n → variance (gutmanChain canonicalChoice n) P ≠ paperVar n := by
  have hvar : ∀ n : ℕ, 1 ≤ n → variance (gutmanChain canonicalChoice n)
        (canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter) =
      4374 * ((n : ℝ) ^ 5 - 5 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 -
        10 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) := fun n hn ↦ by
    rw [variance_gutmanChain hypothesis1_quarter hn, gutmanSigmaSq_def, gutmanSigmaTildeSq_def,
      gutmanCovR_def]; norm_num; ring
  have hv3 : variance (gutmanChain canonicalChoice 3)
      (canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter) = 131220 := by
    rw [hvar 3 (by omega)]; norm_num
  refine ⟨hv3, by norm_num, by rw [hv3]; norm_num, fun n hn hEq ↦ ?_⟩
  rw [hvar n (by omega)] at hEq
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  dsimp only at hEq; push_cast at hEq
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
  have hm3 : 0 ≤ (m : ℝ) ^ 3 := pow_nonneg hm0 3
  have hm4 : 0 ≤ (m : ℝ) ^ 4 := pow_nonneg hm0 4
  have hm5 : 0 ≤ (m : ℝ) ^ 5 := pow_nonneg hm0 5
  linarith

/-- Convergence in distribution of the standardized Gutman index to the standard normal law
`gaussianReal 0 1` under `Hypothesis1` and `Hypothesis2`. -/
theorem tendstoInDistribution_gutmanChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    TendstoInDistribution (fun n ω ↦ (gutmanChain ξ n ω - ∫ ω', gutmanChain ξ n ω' ∂P) /
      Real.sqrt (variance (gutmanChain ξ n) P)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 1) := by
  have h0 : AEMeasurable (gutmanChain ξ 0) P := by simp [funext (gutmanChain_zero ξ)]
  exact tendstoInDistribution_of_chainRecurrence_of_aemeasurable_zero h1 h2 ⟨0, 1, by norm_num⟩ h0
    (gutmanChain_one ξ) (gutmanAuxC_one ξ) (fun m hm ↦ gutmanChain_succ ξ hm)
    (fun m hm ↦ gutmanAuxC_step ξ hm)

/-- Uniform Kolmogorov–Smirnov asymptotic normality of the standardized Gutman index `Gut(COC_n)`
under `Hypothesis1` and `Hypothesis2`. -/
theorem asymptoticNormality_gutmanChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
      |P.real {ω | (gutmanChain ξ n ω - ∫ ω', gutmanChain ξ n ω' ∂P) /
          Real.sqrt (variance (gutmanChain ξ n) P) ≤ a} -
        ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) :=
  asymptoticNormality_of_chainRecurrence h1 h2 ⟨0, 1, by norm_num⟩ (gutmanChain_one ξ)
    (gutmanAuxC_one ξ) (fun m hm ↦ gutmanChain_succ ξ hm) (fun m hm ↦ gutmanAuxC_step ξ hm)

/-- Combined repaired quintic variance formula and uniform asymptotic normality for `gutmanChain`
under `Hypothesis1` and `Hypothesis2`. -/
theorem gutmanChain_variance_and_asymptoticNormality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    (∀ n : ℕ, 1 ≤ n → variance (gutmanChain ξ n) P =
      (1 / 30 : ℝ) * (gutmanSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
        5 * gutmanCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 + 10 * gutmanSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
        (65 * gutmanCovR p₁ p₂ p₃ - 30 * gutmanSigmaSq p₁ p₂ p₃ -
          45 * gutmanSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
        (59 * gutmanSigmaSq p₁ p₂ p₃ + 65 * gutmanSigmaTildeSq p₁ p₂ p₃ -
          120 * gutmanCovR p₁ p₂ p₃) * (n : ℝ) +
        (60 * gutmanCovR p₁ p₂ p₃ - 30 * gutmanSigmaSq p₁ p₂ p₃ -
          30 * gutmanSigmaTildeSq p₁ p₂ p₃))) ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (gutmanChain ξ n ω - ∫ ω', gutmanChain ξ n ω' ∂P) /
            Real.sqrt (variance (gutmanChain ξ n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
        atTop (𝓝 0) :=
  ⟨fun _ hn ↦ variance_gutmanChain h1 hn, asymptoticNormality_gutmanChain h1 h2⟩

/-- Step-variance parameter `σ₂²` for the Schultz leading linear combination `schultzStepU`. -/
def schultzSigmaSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  576 ^ 2 * p₁ + 864 ^ 2 * p₂ + 1152 ^ 2 * p₃ + 1440 ^ 2 * (1 - p₁ - p₂ - p₃) -
    (576 * p₁ + 864 * p₂ + 1152 * p₃ + 1440 * (1 - p₁ - p₂ - p₃)) ^ 2
/-- Definitional unfolding of `schultzSigmaSq`. -/
theorem schultzSigmaSq_def (p₁ p₂ p₃ : ℝ) : schultzSigmaSq p₁ p₂ p₃ =
    576 ^ 2 * p₁ + 864 ^ 2 * p₂ + 1152 ^ 2 * p₃ + 1440 ^ 2 * (1 - p₁ - p₂ - p₃) -
      (576 * p₁ + 864 * p₂ + 1152 * p₃ + 1440 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl
/-- `schultzSigmaSq p₁ p₂ p₃` equals `fourPointVar p₁ p₂ p₃ schultzWeightU`. -/
theorem schultzSigmaSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    schultzSigmaSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ schultzWeightU := by
  rw [schultzSigmaSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, schultzWeightU_zero, schultzWeightU_one, schultzWeightU_two,
    schultzWeightU_three, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
/-- Step-variance parameter `σ̃₂²` for the Schultz offset linear combination `schultzStepV`. -/
def schultzSigmaTildeSq (p₁ p₂ p₃ : ℝ) : ℝ :=
  40 ^ 2 * p₁ + 328 ^ 2 * p₂ + 616 ^ 2 * p₃ + 904 ^ 2 * (1 - p₁ - p₂ - p₃) -
    (40 * p₁ + 328 * p₂ + 616 * p₃ + 904 * (1 - p₁ - p₂ - p₃)) ^ 2
/-- Definitional unfolding of `schultzSigmaTildeSq`. -/
theorem schultzSigmaTildeSq_def (p₁ p₂ p₃ : ℝ) : schultzSigmaTildeSq p₁ p₂ p₃ =
    40 ^ 2 * p₁ + 328 ^ 2 * p₂ + 616 ^ 2 * p₃ + 904 ^ 2 * (1 - p₁ - p₂ - p₃) -
      (40 * p₁ + 328 * p₂ + 616 * p₃ + 904 * (1 - p₁ - p₂ - p₃)) ^ 2 := by rfl
/-- `schultzSigmaTildeSq p₁ p₂ p₃` equals `fourPointVar p₁ p₂ p₃ schultzWeightV`. -/
theorem schultzSigmaTildeSq_eq_fourPointVar (p₁ p₂ p₃ : ℝ) :
    schultzSigmaTildeSq p₁ p₂ p₃ = fourPointVar p₁ p₂ p₃ schultzWeightV := by
  rw [schultzSigmaTildeSq_def, fourPointVar_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, schultzWeightV_zero, schultzWeightV_one, schultzWeightV_two,
    schultzWeightV_three, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
/-- Step-covariance parameter `r₂` between `schultzStepU` and `schultzStepV`. -/
def schultzCovR (p₁ p₂ p₃ : ℝ) : ℝ :=
  -(576 * p₁ + 864 * p₂ + 1152 * p₃ + 1440 * (1 - p₁ - p₂ - p₃)) *
      (40 * p₁ + 328 * p₂ + 616 * p₃ + 904 * (1 - p₁ - p₂ - p₃)) +
    576 * 40 * p₁ + 864 * 328 * p₂ + 1152 * 616 * p₃ + 1440 * 904 * (1 - p₁ - p₂ - p₃)
/-- Definitional unfolding of `schultzCovR`. -/
theorem schultzCovR_def (p₁ p₂ p₃ : ℝ) : schultzCovR p₁ p₂ p₃ =
    -(576 * p₁ + 864 * p₂ + 1152 * p₃ + 1440 * (1 - p₁ - p₂ - p₃)) *
        (40 * p₁ + 328 * p₂ + 616 * p₃ + 904 * (1 - p₁ - p₂ - p₃)) +
      576 * 40 * p₁ + 864 * 328 * p₂ + 1152 * 616 * p₃ + 1440 * 904 * (1 - p₁ - p₂ - p₃) := by rfl
/-- `schultzCovR p₁ p₂ p₃` equals `fourPointCov p₁ p₂ p₃ schultzWeightU schultzWeightV`. -/
theorem schultzCovR_eq_fourPointCov (p₁ p₂ p₃ : ℝ) :
    schultzCovR p₁ p₂ p₃ = fourPointCov p₁ p₂ p₃ schultzWeightU schultzWeightV := by
  rw [schultzCovR_def, fourPointCov_def, fourPointMean_def, fourPointMean_def]
  simp only [Fin.sum_univ_four, schultzWeightU_zero, schultzWeightU_one, schultzWeightU_two,
    schultzWeightU_three, schultzWeightV_zero, schultzWeightV_one, schultzWeightV_two,
    schultzWeightV_three, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]; ring

/-- Variance of `schultzStepU ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_schultzStepU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (schultzStepU ξ b) P = schultzSigmaSq p₁ p₂ p₃ := by
  change variance (stepLinComb ξ schultzWeightU b) P = _
  rw [variance_stepLinComb hstep schultzWeightU hb, schultzSigmaSq_eq_fourPointVar]
/-- Variance of `schultzStepV ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem variance_schultzStepV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    variance (schultzStepV ξ b) P = schultzSigmaTildeSq p₁ p₂ p₃ := by
  change variance (stepLinComb ξ schultzWeightV b) P = _
  rw [variance_stepLinComb hstep schultzWeightV hb, schultzSigmaTildeSq_eq_fourPointVar]
/-- Covariance of `schultzStepU ξ b` and `schultzStepV ξ b` (`2 ≤ b`) under `HasStepDist`. -/
theorem covariance_schultzStepU_schultzStepV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {b : ℕ} (hb : 2 ≤ b) :
    covariance (schultzStepU ξ b) (schultzStepV ξ b) P = schultzCovR p₁ p₂ p₃ := by
  change covariance (stepLinComb ξ schultzWeightU b) (stepLinComb ξ schultzWeightV b) P = _
  rw [covariance_stepLinComb hstep schultzWeightU schultzWeightV hb, schultzCovR_eq_fourPointCov]

/-- Quintic variance representation of `schultzChain ξ n` (`1 ≤ n`) via `varianceQuintic` under
`Hypothesis1` alone. -/
theorem variance_schultzChain_of_hypothesis1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    variance (schultzChain ξ n) P = varianceQuintic (schultzSigmaSq p₁ p₂ p₃)
      (schultzSigmaTildeSq p₁ p₂ p₃) (schultzCovR p₁ p₂ p₃) n := by
  rw [variance_of_chainRecurrence h1 (schultzChain_one ξ) (schultzAuxD_one ξ)
    (fun m hm ↦ schultzChain_succ ξ hm) (fun m hm ↦ schultzAuxD_step ξ hm) hn,
    ← schultzSigmaSq_eq_fourPointVar, ← schultzSigmaTildeSq_eq_fourPointVar,
    ← schultzCovR_eq_fourPointCov]

/-- Exact quintic variance polynomial for the Schultz index `S(COC_n)` (`1 ≤ n`). -/
theorem variance_schultzChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) {n : ℕ} (hn : 1 ≤ n) :
    variance (schultzChain ξ n) P = (1 / 30 : ℝ) * (schultzSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
      5 * schultzCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 + 10 * schultzSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
      (65 * schultzCovR p₁ p₂ p₃ - 30 * schultzSigmaSq p₁ p₂ p₃ -
        45 * schultzSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
      (59 * schultzSigmaSq p₁ p₂ p₃ + 65 * schultzSigmaTildeSq p₁ p₂ p₃ -
        120 * schultzCovR p₁ p₂ p₃) * (n : ℝ) +
      (60 * schultzCovR p₁ p₂ p₃ - 30 * schultzSigmaSq p₁ p₂ p₃ -
        30 * schultzSigmaTildeSq p₁ p₂ p₃)) := by
  rw [variance_schultzChain_of_hypothesis1 h1 hn, varianceQuintic_def]

/-- Strict positivity of `variance (schultzChain ξ n) P` for all `3 ≤ n` under `Hypothesis1` and
`Hypothesis2`. -/
theorem variance_schultzChain_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) {n : ℕ} (hn : 3 ≤ n) :
    0 < variance (schultzChain ξ n) P :=
  variance_pos_of_chainRecurrence h1 h2 ⟨0, 1, by norm_num⟩ (schultzChain_one ξ) (schultzAuxD_one ξ)
    (fun m hm ↦ schultzChain_succ ξ hm) (fun m hm ↦ schultzAuxD_step ξ hm) hn

/-- Convergence in distribution of the standardized Schultz index to the standard normal law
`gaussianReal 0 1` under `Hypothesis1` and `Hypothesis2`. -/
theorem tendstoInDistribution_schultzChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    TendstoInDistribution (fun n ω ↦ (schultzChain ξ n ω - ∫ ω', schultzChain ξ n ω' ∂P) /
      Real.sqrt (variance (schultzChain ξ n) P)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 1) := by
  have h0 : AEMeasurable (schultzChain ξ 0) P := by simp [funext (schultzChain_zero ξ)]
  exact tendstoInDistribution_of_chainRecurrence_of_aemeasurable_zero h1 h2 ⟨0, 1, by norm_num⟩ h0
    (schultzChain_one ξ) (schultzAuxD_one ξ) (fun m hm ↦ schultzChain_succ ξ hm)
    (fun m hm ↦ schultzAuxD_step ξ hm)

/-- Uniform Kolmogorov–Smirnov asymptotic normality of the standardized Schultz index `S(COC_n)`
under `Hypothesis1` and `Hypothesis2`. -/
theorem asymptoticNormality_schultzChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
      |P.real {ω | (schultzChain ξ n ω - ∫ ω', schultzChain ξ n ω' ∂P) /
          Real.sqrt (variance (schultzChain ξ n) P) ≤ a} -
        ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) :=
  asymptoticNormality_of_chainRecurrence h1 h2 ⟨0, 1, by norm_num⟩ (schultzChain_one ξ)
    (schultzAuxD_one ξ) (fun m hm ↦ schultzChain_succ ξ hm) (fun m hm ↦ schultzAuxD_step ξ hm)

/-- Combined quintic variance formula and uniform asymptotic normality for `schultzChain` under
`Hypothesis1` and `Hypothesis2`. -/
theorem schultzChain_variance_and_asymptoticNormality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) :
    (∀ n : ℕ, 1 ≤ n → variance (schultzChain ξ n) P =
      (1 / 30 : ℝ) * (schultzSigmaSq p₁ p₂ p₃ * (n : ℝ) ^ 5 -
        5 * schultzCovR p₁ p₂ p₃ * (n : ℝ) ^ 4 + 10 * schultzSigmaTildeSq p₁ p₂ p₃ * (n : ℝ) ^ 3 +
        (65 * schultzCovR p₁ p₂ p₃ - 30 * schultzSigmaSq p₁ p₂ p₃ -
          45 * schultzSigmaTildeSq p₁ p₂ p₃) * (n : ℝ) ^ 2 +
        (59 * schultzSigmaSq p₁ p₂ p₃ + 65 * schultzSigmaTildeSq p₁ p₂ p₃ -
          120 * schultzCovR p₁ p₂ p₃) * (n : ℝ) +
        (60 * schultzCovR p₁ p₂ p₃ - 30 * schultzSigmaSq p₁ p₂ p₃ -
          30 * schultzSigmaTildeSq p₁ p₂ p₃))) ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (schultzChain ξ n ω - ∫ ω', schultzChain ξ n ω' ∂P) /
            Real.sqrt (variance (schultzChain ξ n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
        atTop (𝓝 0) :=
  ⟨fun _ hn ↦ variance_schultzChain h1 hn, asymptoticNormality_schultzChain h1 h2⟩

/-- Joint intended-domain non-vacuity on `canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4)`
simultaneously instantiating standing `Hypothesis1` and `Hypothesis2`, exact cubic expectations,
exact quintic variances, strict variance positivity at `n = 3`, and Kolmogorov–Smirnov asymptotic
normality for both `gutmanChain` and `schultzChain`. -/
theorem gutman_schultz_quarter_nonvacuity :
    let P := canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4) hypothesis2_quarter
    Hypothesis1 P canonicalChoice (1 / 4) (1 / 4) (1 / 4) ∧ Hypothesis2 (1 / 4) (1 / 4) (1 / 4) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ ω, gutmanChain canonicalChoice n ω ∂P =
        189 * (n : ℝ) ^ 3 + 153 * (n : ℝ) ^ 2 - 85 * (n : ℝ) - 1) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ ω, schultzChain canonicalChoice n ω ∂P =
        168 * (n : ℝ) ^ 3 + 176 * (n : ℝ) ^ 2 - 88 * (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → variance (gutmanChain canonicalChoice n) P =
        4374 * ((n : ℝ) ^ 5 - 5 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 -
          10 * (n : ℝ) ^ 2 + 4 * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → variance (schultzChain canonicalChoice n) P =
        3456 * ((n : ℝ) ^ 5 - 5 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 -
          10 * (n : ℝ) ^ 2 + 4 * (n : ℝ))) ∧
      0 < variance (gutmanChain canonicalChoice 3) P ∧
      0 < variance (schultzChain canonicalChoice 3) P ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (gutmanChain canonicalChoice n ω -
              ∫ ω', gutmanChain canonicalChoice n ω' ∂P) /
            Real.sqrt (variance (gutmanChain canonicalChoice n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (schultzChain canonicalChoice n ω -
              ∫ ω', schultzChain canonicalChoice n ω' ∂P) /
            Real.sqrt (variance (schultzChain canonicalChoice n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
        atTop (𝓝 0) := by
  refine ⟨hypothesis1_quarter, hypothesis2_quarter, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_,
    fun n hn ↦ ?_, variance_gutmanChain_pos hypothesis1_quarter hypothesis2_quarter le_rfl,
    variance_schultzChain_pos hypothesis1_quarter hypothesis2_quarter le_rfl,
    asymptoticNormality_gutmanChain hypothesis1_quarter hypothesis2_quarter,
    asymptoticNormality_schultzChain hypothesis1_quarter hypothesis2_quarter⟩
  · rw [expected_gutmanChain hypothesis1_quarter.hasStepDist hn]; ring
  · rw [expected_schultzChain hypothesis1_quarter.hasStepDist hn]; ring
  · rw [variance_gutmanChain hypothesis1_quarter hn, gutmanSigmaSq_def, gutmanSigmaTildeSq_def,
      gutmanCovR_def]; norm_num; ring
  · rw [variance_schultzChain hypothesis1_quarter hn, schultzSigmaSq_def, schultzSigmaTildeSq_def,
      schultzCovR_def]; norm_num; ring

end Papers.arxiv_2203_12923

end
