module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Bhattacharjee, Vikash Kumar Dubey,
   Archan Mukhopadhyay, Sagar Chakraborty, "Periodic orbits in deterministic discrete-time
   evolutionary game dynamics: An information-theoretic perspective", arXiv:2210.00520 (v3),
   https://arxiv.org/abs/2210.00520, DOI: https://doi.org/10.1103/PhysRevE.107.064405. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.Optimization.GameTheory.ReplicatorDynamics
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Discrete-Time Evolutionary Dynamics and Divergences

This module defines the discrete-time evolutionary maps, fixed-point stability criteria, and
information-theoretic divergences studied in `arXiv:2210.00520v3` on canonical shared carriers:
finite probability distributions (`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior`),
discrete Kullback–Leibler divergence (`InformationTheory.discreteKLDiv`), tempered softmax
(`InformationTheory.temperedSoftmax`), the replicator vector field (`GameTheory.replicatorField`),
and matrix-game payoffs (`Matrix.mulVec`).

## Main declarations

- `Papers.arxiv_2210_00520.IsInteriorProbDist`: strictly positive probability distribution on a
  finite strategy set.
- `Papers.arxiv_2210_00520.payoffFitness`, `Papers.arxiv_2210_00520.payoffMatrix2x2`:
  linear matrix-game fitness `Π.mulVec x` and `2 × 2` payoff matrix `(R, S; T, P)`.
- `Papers.arxiv_2210_00520.replicatorMap`, `Papers.arxiv_2210_00520.incentiveMap`,
  `Papers.arxiv_2210_00520.qReplicatorMap`, `Papers.arxiv_2210_00520.escortIncentiveMap`:
  discrete-time replicator, incentive, $q$-deformed replicator, and escort-incentive maps,
  together with the Table I and Table II incentive families.
- `Papers.arxiv_2210_00520.IsESS`, `Papers.arxiv_2210_00520.IsISS`,
  `Papers.arxiv_2210_00520.IsEISS`: fixed-point stability criteria.
- `Papers.arxiv_2210_00520.escortLog`, `Papers.arxiv_2210_00520.escortDiv`,
  `Papers.arxiv_2210_00520.klDivDiff`, `Papers.arxiv_2210_00520.klDivDiffM`,
  `Papers.arxiv_2210_00520.escortDivDiff`, `Papers.arxiv_2210_00520.escortDivDiffM`,
  `Papers.arxiv_2210_00520.escortCorrectionLiteral`,
  `Papers.arxiv_2210_00520.escortCorrection`: escort logarithm, escort divergence, discrete
  divergence changes, and correction terms.

## Source correspondence

Source file: `pre_resub2.tex` (`arXiv:2210.00520v3`):
- Sec. II, Eq. , Eq. ,
  Eq. , Table , Eq. ,
  Eq. , Eq. , Table ,
  Eq. , Eq. , Eq. .

## Formalization Notes

See `README.md#formalization-notes` regarding the sign-adapted correction term
`escortCorrection` versus the fixed-index-2 formula `escortCorrectionLiteral`.
-/

public section

open scoped BigOperators
open ProbabilityTheory InformationTheory PaperLib.InformationTheory GameTheory

namespace Papers.arxiv_2210_00520

section SimplexAndPayoff

variable {ι : Type*}

/-- A strictly positive probability distribution on a finite strategy set `ι`, representing a state
in the open interior of the probability simplex. -/
def IsInteriorProbDist [Fintype ι] (x : ι → ℝ) : Prop :=
  IsProbDist x ∧ ∀ i : ι, 0 < x i

/-- Unfolding formula for `IsInteriorProbDist`. -/
lemma isInteriorProbDist_def [Fintype ι] (x : ι → ℝ) :
    IsInteriorProbDist x = (IsProbDist x ∧ ∀ i : ι, 0 < x i) := by
  rfl

/-- Characterization of `IsInteriorProbDist`. -/
lemma isInteriorProbDist_iff [Fintype ι] {x : ι → ℝ} :
    IsInteriorProbDist x ↔ IsProbDist x ∧ ∀ i : ι, 0 < x i := by
  rfl

/-- Every interior probability distribution is a probability distribution. -/
lemma IsInteriorProbDist.isProbDist [Fintype ι] {x : ι → ℝ} (hx : IsInteriorProbDist x) :
    IsProbDist x :=
  hx.1

/-- Every coordinate of an interior probability distribution is strictly positive. -/
lemma IsInteriorProbDist.pos [Fintype ι] {x : ι → ℝ} (hx : IsInteriorProbDist x) (i : ι) :
    0 < x i :=
  hx.2 i

/-- Every coordinate of an interior probability distribution is nonzero. -/
lemma IsInteriorProbDist.ne_zero [Fintype ι] {x : ι → ℝ} (hx : IsInteriorProbDist x) (i : ι) :
    x i ≠ 0 :=
  (hx.pos i).ne'

/-- The coordinates of an interior probability distribution sum to `1`. -/
lemma IsInteriorProbDist.sum_eq_one [Fintype ι] {x : ι → ℝ} (hx : IsInteriorProbDist x) :
    ∑ i : ι, x i = 1 :=
  hx.isProbDist.sum_eq_one

/-- For a nontrivial strategy set, every coordinate of an interior probability distribution is
strictly less than `1`. -/
lemma IsInteriorProbDist.lt_one [Fintype ι] [Nontrivial ι] {x : ι → ℝ}
    (hx : IsInteriorProbDist x) (i : ι) : x i < 1 := by
  classical
  obtain ⟨j, hji⟩ := exists_ne i
  have hle : x i + x j ≤ ∑ k : ι, x k := by
    have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hx.isProbDist.nonneg k
    rw [Finset.sum_pair hji.symm] at hsum
    exact hsum
  linarith [hx.sum_eq_one, hx.pos j]

/-- Characterization of `IsInteriorProbDist` for a binary distribution `binaryPrior p`. -/
lemma isInteriorProbDist_binaryPrior_iff {p : ℝ} :
    IsInteriorProbDist (binaryPrior p) ↔ 0 < p ∧ p < 1 := by
  constructor
  · intro hp
    exact ⟨by simpa using hp.pos 0, by linarith [hp.pos 1, binaryPrior_one p]⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨isProbDist_binaryPrior hp0.le hp1.le, fun i ↦ ?_⟩
    fin_cases i
    · simpa using hp0
    · change 0 < binaryPrior p 1
      rw [binaryPrior_one]
      linarith

/-- Every `Fin 2` vector whose coordinates sum to `1` equals `binaryPrior (x 0)`. -/
lemma eq_binaryPrior_of_sum_eq_one {x : Fin 2 → ℝ} (hx : ∑ i : Fin 2, x i = 1) :
    x = binaryPrior (x 0) := by
  ext i
  fin_cases i
  · simp
  · change x 1 = binaryPrior (x 0) 1
    rw [binaryPrior_one]
    rw [Fin.sum_univ_two] at hx
    linarith

/-- Linear fitness vector `f(x) = A x` associated with a payoff matrix `A`. -/
def payoffFitness [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  A.mulVec x

/-- Unfolding formula for `payoffFitness`. -/
lemma payoffFitness_def [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    payoffFitness A x = A.mulVec x := by
  rfl

/-- Evaluation of `payoffFitness` on strategy `i`. -/
@[simp]
lemma payoffFitness_apply [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    payoffFitness A x i = ∑ j : ι, A i j * x j := by
  simp [payoffFitness, Matrix.mulVec, dotProduct]

/-- Standard `2 × 2` payoff matrix with entries `R, S, T, P`. -/
def payoffMatrix2x2 (R S T P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => R
    | 0, 1 => S
    | 1, 0 => T
    | 1, 1 => P

/-- Unfolding formula for `payoffMatrix2x2`. -/
lemma payoffMatrix2x2_def (R S T P : ℝ) :
    payoffMatrix2x2 R S T P =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => R
        | 0, 1 => S
        | 1, 0 => T
        | 1, 1 => P := by
  rfl

@[simp]
lemma payoffMatrix2x2_zero_zero (R S T P : ℝ) : payoffMatrix2x2 R S T P 0 0 = R := by rfl

@[simp]
lemma payoffMatrix2x2_zero_one (R S T P : ℝ) : payoffMatrix2x2 R S T P 0 1 = S := by rfl

@[simp]
lemma payoffMatrix2x2_one_zero (R S T P : ℝ) : payoffMatrix2x2 R S T P 1 0 = T := by rfl

@[simp]
lemma payoffMatrix2x2_one_one (R S T P : ℝ) : payoffMatrix2x2 R S T P 1 1 = P := by rfl

end SimplexAndPayoff

section EvolutionaryMaps

variable {ι : Type*}

/-- Discrete-time replicator map `x ↦ x + replicatorField f x`. -/
def replicatorMap [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  x + replicatorField f x

/-- Unfolding formula for `replicatorMap`. -/
lemma replicatorMap_def [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    replicatorMap f x = x + replicatorField f x := by
  rfl

/-- Coordinatewise evaluation of `replicatorMap`. -/
@[simp]
lemma replicatorMap_apply [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    replicatorMap f x i = x i + x i * (f x i - ∑ j : ι, x j * f x j) := by
  simp [replicatorMap, replicatorField_apply]

/-- Relative per-strategy update factor `(δ_φ)_i(x) = φ_i(x) / x_i - ∑_j φ_j(x)` for the
discrete-time incentive map. -/
noncomputable def incentiveDelta [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  φ x i / x i - ∑ j : ι, φ x j

/-- Unfolding formula for `incentiveDelta`. -/
lemma incentiveDelta_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    incentiveDelta φ x = fun i ↦ φ x i / x i - ∑ j : ι, φ x j := by
  rfl

/-- Coordinatewise evaluation of `incentiveDelta`. -/
@[simp]
lemma incentiveDelta_apply [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    incentiveDelta φ x i = φ x i / x i - ∑ j : ι, φ x j := by
  rfl

/-- Single-step increment `Δ x_i = φ_i(x) - x_i ∑_j φ_j(x)` of the incentive dynamic. -/
def incentiveStep [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  φ x i - x i * ∑ j : ι, φ x j

/-- Unfolding formula for `incentiveStep`. -/
lemma incentiveStep_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    incentiveStep φ x = fun i ↦ φ x i - x i * ∑ j : ι, φ x j := by
  rfl

/-- Coordinatewise evaluation of `incentiveStep`. -/
@[simp]
lemma incentiveStep_apply [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    incentiveStep φ x i = φ x i - x i * ∑ j : ι, φ x j := by
  rfl

/-- Discrete-time incentive map `x ↦ x + incentiveStep φ x`. -/
def incentiveMap [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  x + incentiveStep φ x

/-- Unfolding formula for `incentiveMap`. -/
lemma incentiveMap_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    incentiveMap φ x = x + incentiveStep φ x := by
  rfl

/-- Coordinatewise evaluation of `incentiveMap`. -/
@[simp]
lemma incentiveMap_apply [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    incentiveMap φ x i = x i + (φ x i - x i * ∑ j : ι, φ x j) := by
  rfl

/-- Projection incentive function `φ_i(x) = f_i(x)`. -/
def projectionIncentive (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  f x i

/-- Unfolding formula for `projectionIncentive`. -/
lemma projectionIncentive_def (f : (ι → ℝ) → (ι → ℝ)) :
    projectionIncentive f = f := by
  rfl

@[simp]
lemma projectionIncentive_apply (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    projectionIncentive f x i = f x i := by
  rfl

/-- Replicator incentive function `φ_i(x) = x_i f_i(x)`. -/
def replicatorIncentive (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * f x i

/-- Unfolding formula for `replicatorIncentive`. -/
lemma replicatorIncentive_def (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    replicatorIncentive f x = fun i ↦ x i * f x i := by
  rfl

@[simp]
lemma replicatorIncentive_apply (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    replicatorIncentive f x i = x i * f x i := by
  rfl

/-- Logit incentive function `φ_i(x) = exp(β f_i(x)) / ∑_j exp(β f_j(x))` with rationality
parameter `β`, defined via canonical `InformationTheory.temperedSoftmax`. -/
noncomputable def logitIncentive [Fintype ι] (β : ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ι → ℝ :=
  temperedSoftmax β (f x)

/-- Unfolding formula for `logitIncentive`. -/
lemma logitIncentive_def [Fintype ι] (β : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    logitIncentive β f x = temperedSoftmax β (f x) := by
  rfl

@[simp]
lemma logitIncentive_apply [Fintype ι] (β : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    logitIncentive β f x i = Real.exp (β * f x i) / ∑ j : ι, Real.exp (β * f x j) := by
  rw [logitIncentive, temperedSoftmax_def]

/-- Best-reply incentive function `φ_i(x) = x_i BR_i(x)` given a best-response map `BR`. -/
def bestReplyIncentive (br : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * br x i

/-- Unfolding formula for `bestReplyIncentive`. -/
lemma bestReplyIncentive_def (br : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    bestReplyIncentive br x = fun i ↦ x i * br x i := by
  rfl

@[simp]
lemma bestReplyIncentive_apply (br : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    bestReplyIncentive br x i = x i * br x i := by
  rfl

/-- Normalized escort distribution `σ̃_i(x) = σ(x_i) / ∑_j σ(x_j)`. -/
noncomputable def escortDist [Fintype ι] (σ : ℝ → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  σ (x i) / ∑ j : ι, σ (x j)

/-- Unfolding formula for `escortDist`. -/
lemma escortDist_def [Fintype ι] (σ : ℝ → ℝ) (x : ι → ℝ) :
    escortDist σ x = fun i ↦ σ (x i) / ∑ j : ι, σ (x j) := by
  rfl

@[simp]
lemma escortDist_apply [Fintype ι] (σ : ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    escortDist σ x i = σ (x i) / ∑ j : ι, σ (x j) := by
  rfl

/-- Single-step increment `Δ x_i = φ_i(x) - σ̃_i(x) ∑_j φ_j(x)` of the escort-incentive
dynamic. -/
noncomputable def escortIncentiveStep [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ)
    (x : ι → ℝ) (i : ι) : ℝ :=
  φ x i - escortDist σ x i * ∑ j : ι, φ x j

/-- Unfolding formula for `escortIncentiveStep`. -/
lemma escortIncentiveStep_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (x : ι → ℝ) :
    escortIncentiveStep φ σ x = fun i ↦ φ x i - escortDist σ x i * ∑ j : ι, φ x j := by
  rfl

@[simp]
lemma escortIncentiveStep_apply [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ)
    (x : ι → ℝ) (i : ι) :
    escortIncentiveStep φ σ x i = φ x i - escortDist σ x i * ∑ j : ι, φ x j := by
  rfl

/-- Discrete-time escort-incentive map `x ↦ x + escortIncentiveStep φ σ x`. -/
noncomputable def escortIncentiveMap [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  x + escortIncentiveStep φ σ x

/-- Unfolding formula for `escortIncentiveMap`. -/
lemma escortIncentiveMap_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (x : ι → ℝ) :
    escortIncentiveMap φ σ x = x + escortIncentiveStep φ σ x := by
  rfl

@[simp]
lemma escortIncentiveMap_apply [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ)
    (x : ι → ℝ) (i : ι) :
    escortIncentiveMap φ σ x i = x i + (φ x i - escortDist σ x i * ∑ j : ι, φ x j) := by
  rfl

/-- `q`-generalized mean fitness `⟨f(x)⟩_q = (∑_j x_j^q f_j(x)) / (∑_j x_j^q)`. -/
noncomputable def qReplicatorMean [Fintype ι] (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  (∑ j : ι, (x j) ^ q * f x j) / ∑ j : ι, (x j) ^ q

/-- Unfolding formula for `qReplicatorMean`. -/
lemma qReplicatorMean_def [Fintype ι] (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    qReplicatorMean q f x = (∑ j : ι, (x j) ^ q * f x j) / ∑ j : ι, (x j) ^ q := by
  rfl

/-- Discrete-time `q`-deformed replicator map `x_i ↦ x_i + x_i^q (f_i(x) - ⟨f(x)⟩_q)`. -/
noncomputable def qReplicatorMap [Fintype ι] (q : ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (i : ι) : ℝ :=
  x i + (x i) ^ q * (f x i - qReplicatorMean q f x)

/-- Unfolding formula for `qReplicatorMap`. -/
lemma qReplicatorMap_def [Fintype ι] (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    qReplicatorMap q f x = fun i ↦ x i + (x i) ^ q * (f x i - qReplicatorMean q f x) := by
  rfl

@[simp]
lemma qReplicatorMap_apply [Fintype ι] (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    qReplicatorMap q f x i = x i + (x i) ^ q * (f x i - qReplicatorMean q f x) := by
  rfl

/-- Replicator-with-selection incentive `φ_i(x) = β x_i f_i(x)` (Table II). -/
def selectionReplicatorIncentive (β : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  β * x i * f x i

/-- Unfolding formula for `selectionReplicatorIncentive`. -/
lemma selectionReplicatorIncentive_def (β : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    selectionReplicatorIncentive β f x = fun i ↦ β * x i * f x i := by
  rfl

@[simp]
lemma selectionReplicatorIncentive_apply (β : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    selectionReplicatorIncentive β f x i = β * x i * f x i := by
  rfl

/-- `q`-deformed replicator incentive `φ_i(x) = x_i^q f_i(x)` (Table II). -/
noncomputable def qReplicatorIncentive (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  (x i) ^ q * f x i

/-- Unfolding formula for `qReplicatorIncentive`. -/
lemma qReplicatorIncentive_def (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    qReplicatorIncentive q f x = fun i ↦ (x i) ^ q * f x i := by
  rfl

@[simp]
lemma qReplicatorIncentive_apply (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    qReplicatorIncentive q f x i = (x i) ^ q * f x i := by
  rfl

/-- Exponential-escort incentive `φ_i(x) = exp(x_i) f_i(x)` (Table II). -/
noncomputable def expEscortIncentive (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (x i) * f x i

/-- Unfolding formula for `expEscortIncentive`. -/
lemma expEscortIncentive_def (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    expEscortIncentive f x = fun i ↦ Real.exp (x i) * f x i := by
  rfl

@[simp]
lemma expEscortIncentive_apply (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    expEscortIncentive f x i = Real.exp (x i) * f x i := by
  rfl

end EvolutionaryMaps

section FixedPointStability

variable {ι : Type*}

/-- Evolutionarily stable state (ESS): a population state `x̂` in the simplex such that
`x̂ · f(x) > x · f(x)` for all interior states `x ≠ x̂` in a neighborhood of `x̂`. -/
def IsESS [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) : Prop :=
  IsProbDist xHat ∧
    ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ i : ι, xHat i * f x i > ∑ i : ι, x i * f x i

/-- Unfolding formula for `IsESS`. -/
lemma isESS_def [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) :
    IsESS f xHat =
      (IsProbDist xHat ∧
        ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ i : ι, xHat i * f x i > ∑ i : ι, x i * f x i) := by
  rfl

/-- Incentive stable state (ISS): a population state `x̂` in the simplex such that
`∑_i x̂_i (φ_i(x) / x_i) > ∑_i φ_i(x)` for all interior states `x ≠ x̂` in a neighborhood of
`x̂`. -/
def IsISS [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) : Prop :=
  IsProbDist xHat ∧
    ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ i : ι, xHat i * (φ x i / x i) > ∑ i : ι, φ x i

/-- Unfolding formula for `IsISS`. -/
lemma isISS_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) :
    IsISS φ xHat =
      (IsProbDist xHat ∧
        ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ i : ι, xHat i * (φ x i / x i) > ∑ i : ι, φ x i) := by
  rfl

/-- Escort-incentive stable state (EISS): a population state `x̂` in the simplex such that
`∑_i x̂_i (φ_i(x) / σ(x_i)) > ∑_i x_i (φ_i(x) / σ(x_i))` for all interior states `x ≠ x̂` in a
neighborhood of `x̂`. -/
def IsEISS [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (xHat : ι → ℝ) : Prop :=
  IsProbDist xHat ∧
    ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ i : ι, xHat i * (φ x i / σ (x i)) > ∑ i : ι, x i * (φ x i / σ (x i))

/-- Unfolding formula for `IsEISS`. -/
lemma isEISS_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (xHat : ι → ℝ) :
    IsEISS φ σ xHat =
      (IsProbDist xHat ∧
        ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ i : ι, xHat i * (φ x i / σ (x i)) > ∑ i : ι, x i * (φ x i / σ (x i))) := by
  rfl

end FixedPointStability

section Divergences

variable {ι : Type*}

/-- Escort logarithm `log_σ(x) = ∫_1^x σ(u)⁻¹ du`. -/
noncomputable def escortLog (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..x, (σ u)⁻¹

/-- Unfolding formula for `escortLog`. -/
lemma escortLog_def (σ : ℝ → ℝ) (x : ℝ) :
    escortLog σ x = ∫ u in (1 : ℝ)..x, (σ u)⁻¹ := by
  rfl

/-- Escort divergence `D_σ(p ‖ q) = ∑_i ∫_{q_i}^{p_i} (log_σ(v) - log_σ(q_i)) dv`. -/
noncomputable def escortDiv [Fintype ι] (σ : ℝ → ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, ∫ v in q i..p i, (escortLog σ v - escortLog σ (q i))

/-- Unfolding formula for `escortDiv`. -/
lemma escortDiv_def [Fintype ι] (σ : ℝ → ℝ) (p q : ι → ℝ) :
    escortDiv σ p q = ∑ i : ι, ∫ v in q i..p i, (escortLog σ v - escortLog σ (q i)) := by
  rfl

/-- Single-step discrete change in KL divergence
`Δ D_KL(x̂ ‖ x) = D_KL(x̂ ‖ T x) - D_KL(x̂ ‖ x)`. -/
noncomputable def klDivDiff [Fintype ι] (T : (ι → ℝ) → (ι → ℝ)) (xHat x : ι → ℝ) : ℝ :=
  discreteKLDiv xHat (T x) - discreteKLDiv xHat x

/-- Unfolding formula for `klDivDiff`. -/
lemma klDivDiff_def [Fintype ι] (T : (ι → ℝ) → (ι → ℝ)) (xHat x : ι → ℝ) :
    klDivDiff T xHat x = discreteKLDiv xHat (T x) - discreteKLDiv xHat x := by
  rfl

/-- `m`-step discrete change in KL divergence
`Δ_m D_KL(x̂ ‖ x) = D_KL(x̂ ‖ T^m x) - D_KL(x̂ ‖ x)`. -/
noncomputable def klDivDiffM [Fintype ι] (T : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat x : ι → ℝ) : ℝ :=
  discreteKLDiv xHat (T^[m] x) - discreteKLDiv xHat x

/-- Unfolding formula for `klDivDiffM`. -/
lemma klDivDiffM_def [Fintype ι] (T : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat x : ι → ℝ) :
    klDivDiffM T m xHat x = discreteKLDiv xHat (T^[m] x) - discreteKLDiv xHat x := by
  rfl

/-- Single-step discrete change in escort divergence
`Δ D_σ(x̂ ‖ x) = D_σ(x̂ ‖ T x) - D_σ(x̂ ‖ x)`. -/
noncomputable def escortDivDiff [Fintype ι] (σ : ℝ → ℝ) (T : (ι → ℝ) → (ι → ℝ))
    (xHat x : ι → ℝ) : ℝ :=
  escortDiv σ xHat (T x) - escortDiv σ xHat x

/-- Unfolding formula for `escortDivDiff`. -/
lemma escortDivDiff_def [Fintype ι] (σ : ℝ → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (xHat x : ι → ℝ) :
    escortDivDiff σ T xHat x = escortDiv σ xHat (T x) - escortDiv σ xHat x := by
  rfl

/-- `m`-step discrete change in escort divergence
`Δ_m D_σ(x̂ ‖ x) = D_σ(x̂ ‖ T^m x) - D_σ(x̂ ‖ x)`. -/
noncomputable def escortDivDiffM [Fintype ι] (σ : ℝ → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (m : ℕ)
    (xHat x : ι → ℝ) : ℝ :=
  escortDiv σ xHat (T^[m] x) - escortDiv σ xHat x

/-- Unfolding formula for `escortDivDiffM`. -/
lemma escortDivDiffM_def [Fintype ι] (σ : ℝ → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (m : ℕ)
    (xHat x : ι → ℝ) :
    escortDivDiffM σ T m xHat x = escortDiv σ xHat (T^[m] x) - escortDiv σ xHat x := by
  rfl

/-- The literal fixed-index-2 correction term
`C_σ(x̂, x, x') = |x̂_0 - x_0| (x_1 - x'_1) (σ(x'_1)⁻¹ - σ(x_1)⁻¹)` from Appendix A (obtained under
the WLOG assumption `x̂_0 ≥ x_0`). -/
noncomputable def escortCorrectionLiteral (σ : ℝ → ℝ) (xHat x x' : Fin 2 → ℝ) : ℝ :=
  |xHat 0 - x 0| * (x 1 - x' 1) * ((σ (x' 1))⁻¹ - (σ (x 1))⁻¹)

/-- Unfolding formula for `escortCorrectionLiteral`. -/
lemma escortCorrectionLiteral_def (σ : ℝ → ℝ) (xHat x x' : Fin 2 → ℝ) :
    escortCorrectionLiteral σ xHat x x' =
      |xHat 0 - x 0| * (x 1 - x' 1) * ((σ (x' 1))⁻¹ - (σ (x 1))⁻¹) := by
  rfl

/-- Sign-adapted nonnegative correction term for arbitrary finite strategy sets:
`∑_i max(x_i - x̂_i, 0) (x_i - x'_i) (σ(x'_i)⁻¹ - σ(x_i)⁻¹)`.
On `Fin 2` with `x̂_0 ≥ x_0`, this coincides with `escortCorrectionLiteral`. -/
noncomputable def escortCorrection [Fintype ι] (σ : ℝ → ℝ) (xHat x x' : ι → ℝ) : ℝ :=
  ∑ i : ι, max (x i - xHat i) 0 * (x i - x' i) * ((σ (x' i))⁻¹ - (σ (x i))⁻¹)

/-- Unfolding formula for `escortCorrection`. -/
lemma escortCorrection_def [Fintype ι] (σ : ℝ → ℝ) (xHat x x' : ι → ℝ) :
    escortCorrection σ xHat x x' =
      ∑ i : ι, max (x i - xHat i) 0 * (x i - x' i) * ((σ (x' i))⁻¹ - (σ (x i))⁻¹) := by
  rfl

end Divergences

end Papers.arxiv_2210_00520

end
