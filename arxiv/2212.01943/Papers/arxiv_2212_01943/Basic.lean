module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Test Error Estimation in the Poisson Means Problem via Coupled
   Bootstrap Techniques", arXiv:2212.01943 (v1), https://arxiv.org/abs/2212.01943. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Means Problem, Bregman Test Error, Risk, and Optimism

This module establishes the foundational mathematical setting for test error estimation in the
Poisson many means problem (`arXiv:2212.01943v1`, Section 1):

- Embedding of count vectors `Fin n → ℕ` and rate vectors `Fin n → ℝ≥0` into `EuclideanSpace ℝ
  (Fin n)`, together with the product Poisson law `poissonVecMeasure μ`.
- Coordinate partial derivatives `partialDeriv φ i x`, gradient vectors `gradVec φ x`, and the
  coordinate representation and convexity nonnegativity of `bregmanDivergence φ a b`.
- Population test error `testError φ μ g`, estimation risk `risk φ μ g`, the Jensen gap identity
  `testError φ μ g - risk φ μ g = E[φ(Y)] - φ(μ)`, model-comparison risk equivalence, and
  Efron's Bregman optimism identity.
- Specializations to squared Euclidean loss (`sqPotential`) and Poisson deviance
  (`poissonDeviance`, `negEntropyPotential`), plus positive-output padding `paddedEstimator`.

## Main declarations

- `Papers.arxiv_2212_01943.natVecToEuclid`, `Papers.arxiv_2212_01943.nnrealVecToEuclid`:
  canonical embeddings into `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2212_01943.poissonVecMeasure`: independent coordinatewise Poisson product
  measure on `Fin n → ℕ`.
- `Papers.arxiv_2212_01943.partialDeriv`, `Papers.arxiv_2212_01943.gradVec`: coordinate partial
  derivatives and gradient vector of `φ : EuclideanSpace ℝ (Fin n) → ℝ`.
- `Papers.arxiv_2212_01943.testError`, `Papers.arxiv_2212_01943.risk`: Bregman test error and
  estimation risk in the Poisson means model.
- `Papers.arxiv_2212_01943.testError_sub_risk`, `Papers.arxiv_2212_01943.risk_le_testError`,
  `Papers.arxiv_2212_01943.testError_sub_testError_eq_risk_sub_risk`: Jensen gap and model
  comparison identities.
- `Papers.arxiv_2212_01943.efron_optimism_bregman`: Efron's optimism identity for Bregman loss.
- `Papers.arxiv_2212_01943.sqPotential`, `Papers.arxiv_2212_01943.poissonDeviance`,
  `Papers.arxiv_2212_01943.negEntropyPotential`, `Papers.arxiv_2212_01943.paddedEstimator`:
  squared loss, Poisson deviance, and positive-output padding.

## Source correspondence

- `arXiv:2212.01943v1`, Section 1 (Sections 1.1–1.4): Equations (1)–(7) and (9)–(10).
- Efron's optimism identity (Equation (9)) and `testError_sub_risk` make explicit the
  integrability of `φ(Y)` and `⟨∇ φ(g(Y)), g(Y)⟩` needed for finite expectations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_01943

/-! ### Euclidean embeddings and product Poisson law -/

/-- Canonical embedding of a count vector `y : Fin n → ℕ` into `EuclideanSpace ℝ (Fin n)`. -/
def natVecToEuclid {n : ℕ} (y : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (y i : ℝ))

/-- Definitional unfolding of `natVecToEuclid`. -/
theorem natVecToEuclid_def {n : ℕ} (y : Fin n → ℕ) :
    natVecToEuclid y = WithLp.toLp 2 (fun i ↦ (y i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `natVecToEuclid`. -/
@[simp]
theorem natVecToEuclid_apply {n : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    natVecToEuclid y i = (y i : ℝ) :=
  rfl

/-- Canonical embedding of a nonnegative rate vector `μ : Fin n → ℝ≥0` into
`EuclideanSpace ℝ (Fin n)`. -/
def nnrealVecToEuclid {n : ℕ} (μ : Fin n → ℝ≥0) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (μ i : ℝ))

/-- Definitional unfolding of `nnrealVecToEuclid`. -/
theorem nnrealVecToEuclid_def {n : ℕ} (μ : Fin n → ℝ≥0) :
    nnrealVecToEuclid μ = WithLp.toLp 2 (fun i ↦ (μ i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `nnrealVecToEuclid`. -/
@[simp]
theorem nnrealVecToEuclid_apply {n : ℕ} (μ : Fin n → ℝ≥0) (i : Fin n) :
    nnrealVecToEuclid μ i = (μ i : ℝ) :=
  rfl

/-- Addition of count vectors commutes with `natVecToEuclid`. -/
theorem natVecToEuclid_add {n : ℕ} (y z : Fin n → ℕ) :
    natVecToEuclid (y + z) = natVecToEuclid y + natVecToEuclid z := by
  ext i
  simp

/-- Coordinatewise dominated subtraction of count vectors commutes with `natVecToEuclid`. -/
theorem natVecToEuclid_sub {n : ℕ} {y z : Fin n → ℕ} (hzy : ∀ i, z i ≤ y i) :
    natVecToEuclid (y - z) = natVecToEuclid y - natVecToEuclid z := by
  ext i
  simp [Nat.cast_sub (hzy i)]

/-- Unit basis vector `Pi.single i 1` maps to `EuclideanSpace.single i 1`. -/
theorem natVecToEuclid_single {n : ℕ} (i : Fin n) :
    natVecToEuclid (Pi.single i 1) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply, EuclideanSpace.single]

/-- Independent coordinatewise Poisson law on `Fin n → ℕ` with rate vector `μ : Fin n → ℝ≥0`. -/
def poissonVecMeasure {n : ℕ} (μ : Fin n → ℝ≥0) : Measure (Fin n → ℕ) :=
  Measure.pi fun i ↦ poissonMeasure (μ i)

/-- Definitional unfolding of `poissonVecMeasure`. -/
theorem poissonVecMeasure_def {n : ℕ} (μ : Fin n → ℝ≥0) :
    poissonVecMeasure μ = Measure.pi fun i ↦ poissonMeasure (μ i) :=
  rfl

instance instIsProbabilityMeasurePoissonVecMeasure {n : ℕ} (μ : Fin n → ℝ≥0) :
    IsProbabilityMeasure (poissonVecMeasure μ) := by
  rw [poissonVecMeasure_def]
  infer_instance

/-- Expected value of the `i`-th count coordinate under `poissonVecMeasure μ`. -/
theorem integral_coord_poissonVecMeasure {n : ℕ} (μ : Fin n → ℝ≥0) (i : Fin n) :
    ∫ y : Fin n → ℕ, (y i : ℝ) ∂poissonVecMeasure μ = (μ i : ℝ) := by
  rw [poissonVecMeasure_def]
  have hmp : MeasurePreserving (fun y : Fin n → ℕ ↦ y i)
      (Measure.pi fun j ↦ poissonMeasure (μ j)) (poissonMeasure (μ i)) :=
    measurePreserving_eval (fun j ↦ poissonMeasure (μ j)) i
  rw [← TauCeti.Probability.integral_natCast_poissonMeasure (μ i), ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Every coordinate projection `y ↦ (y i : ℝ)` lies in `L^p` under `poissonVecMeasure μ` for all
`p : ℝ≥0`. -/
theorem memLp_coord_poissonVecMeasure {n : ℕ} (μ : Fin n → ℝ≥0) (i : Fin n) (p : ℝ≥0) :
    MemLp (fun y : Fin n → ℕ ↦ (y i : ℝ)) p (poissonVecMeasure μ) := by
  rw [poissonVecMeasure_def]
  have hmp : MeasurePreserving (fun y : Fin n → ℕ ↦ y i)
      (Measure.pi fun j ↦ poissonMeasure (μ j)) (poissonMeasure (μ i)) :=
    measurePreserving_eval (fun j ↦ poissonMeasure (μ j)) i
  have hcast : MeasurePreserving (Nat.cast : ℕ → ℝ) (poissonMeasure (μ i))
      ((poissonMeasure (μ i)).map (Nat.cast : ℕ → ℝ)) :=
    ⟨Measurable.of_discrete, rfl⟩
  exact (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (μ i) p).comp_measurePreserving
    (hcast.comp hmp)

/-- Every coordinate projection `y ↦ (y i : ℝ)` is integrable under `poissonVecMeasure μ`. -/
theorem integrable_coord_poissonVecMeasure {n : ℕ} (μ : Fin n → ℝ≥0) (i : Fin n) :
    Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ)) (poissonVecMeasure μ) :=
  (memLp_coord_poissonVecMeasure μ i 1).integrable le_rfl

/-- Expected value of `natVecToEuclid` under `poissonVecMeasure μ` is `nnrealVecToEuclid μ`. -/
theorem integral_natVecToEuclid_poissonVecMeasure {n : ℕ} (μ : Fin n → ℝ≥0) :
    ∫ y : Fin n → ℕ, natVecToEuclid y ∂poissonVecMeasure μ = nnrealVecToEuclid μ := by
  have hint : ∀ i, Integrable (fun y : Fin n → ℕ ↦ natVecToEuclid y i) (poissonVecMeasure μ) :=
    fun i ↦ by simpa using integrable_coord_poissonVecMeasure μ i
  ext i
  rw [eval_integral_piLp hint i]
  simpa using integral_coord_poissonVecMeasure μ i

/-! ### Partial derivatives and Bregman divergence on Euclidean space -/

/-- The `i`-th partial derivative of `φ : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
def partialDeriv {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv φ i x = fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- The coordinate gradient vector `gradVec φ x` of `φ : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
def gradVec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ partialDeriv φ i x)

/-- Definitional unfolding of `gradVec`. -/
theorem gradVec_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradVec φ x = WithLp.toLp 2 (fun i ↦ partialDeriv φ i x) :=
  rfl

/-- Coordinate evaluation of `gradVec`. -/
@[simp]
theorem gradVec_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    gradVec φ x i = partialDeriv φ i x :=
  rfl

/-- Expansion of the Fréchet derivative `fderiv ℝ φ x v` in coordinate partial derivatives. -/
theorem fderiv_apply_eq_sum_partialDeriv {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ φ x v = ∑ i : Fin n, partialDeriv φ i x * v i := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_def]

/-- Coordinate expansion of `bregmanDivergence φ a b`. -/
theorem bregmanDivergence_eq_sum {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence φ a b = φ a - φ b - ∑ i : Fin n, partialDeriv φ i b * (a i - b i) := by
  rw [bregmanDivergence_def, fderiv_apply_eq_sum_partialDeriv φ b (a - b)]
  simp

/-- Nonnegativity of `bregmanDivergence φ a b` for a convex differentiable potential `φ`. -/
theorem bregmanDivergence_nonneg_of_convex {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hdiff : Differentiable ℝ φ) (a b : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bregmanDivergence φ a b :=
  (convexOn_univ_iff_bregmanDivergence_nonneg hdiff).mp hconv a b

/-! ### Test error, estimation risk, Jensen gap, and Efron optimism -/

/-- Population test error `Err(g) = E[D_φ(\tilde Y, g(Y))]` where `Y, \tilde Y ~ Pois(μ)` are
independent. -/
def testError {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ p : (Fin n → ℕ) × (Fin n → ℕ), bregmanDivergence φ (natVecToEuclid p.2) (g p.1)
    ∂((poissonVecMeasure μ).prod (poissonVecMeasure μ))

/-- Definitional unfolding of `testError`. -/
theorem testError_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) :
    testError φ μ g =
      ∫ p : (Fin n → ℕ) × (Fin n → ℕ), bregmanDivergence φ (natVecToEuclid p.2) (g p.1)
        ∂((poissonVecMeasure μ).prod (poissonVecMeasure μ)) :=
  rfl

/-- Estimation risk `Risk(g) = E[D_φ(μ, g(Y))]` where `Y ~ Pois(μ)`. -/
def risk {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : Fin n → ℕ, bregmanDivergence φ (nnrealVecToEuclid μ) (g y) ∂poissonVecMeasure μ

/-- Definitional unfolding of `risk`. -/
theorem risk_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Fin n → ℝ≥0)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) :
    risk φ μ g =
      ∫ y : Fin n → ℕ, bregmanDivergence φ (nnrealVecToEuclid μ) (g y) ∂poissonVecMeasure μ :=
  rfl

/-- Integrability of the Bregman test-error integrand on `(poissonVecMeasure μ).prod
(poissonVecMeasure μ)`. -/
theorem integrable_testError_integrand {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ)) :
    Integrable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      bregmanDivergence φ (natVecToEuclid p.2) (g p.1))
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ)) := by
  have heq : (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      bregmanDivergence φ (natVecToEuclid p.2) (g p.1)) =
      fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        φ (natVecToEuclid p.2) - φ (g p.1) -
          (∑ i : Fin n, partialDeriv φ i (g p.1) * (p.2 i : ℝ)) +
          (∑ i : Fin n, partialDeriv φ i (g p.1) * (g p.1) i) := by
    ext p
    rw [bregmanDivergence_eq_sum]
    simp [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  have hsum : Integrable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      ∑ i : Fin n, partialDeriv φ i (g p.1) * (p.2 i : ℝ))
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (hgrad i).mul_prod (integrable_coord_poissonVecMeasure μ i)
  exact (((hφY.comp_snd (poissonVecMeasure μ)).sub (hφg.comp_fst (poissonVecMeasure μ))).sub
    hsum).add (hgg.comp_fst (poissonVecMeasure μ))

/-- Integrability of the Bregman risk integrand on `poissonVecMeasure μ`. -/
theorem integrable_risk_integrand {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ)) :
    Integrable (fun y : Fin n → ℕ ↦ bregmanDivergence φ (nnrealVecToEuclid μ) (g y))
      (poissonVecMeasure μ) := by
  have heq : (fun y : Fin n → ℕ ↦ bregmanDivergence φ (nnrealVecToEuclid μ) (g y)) =
      fun y : Fin n → ℕ ↦
        φ (nnrealVecToEuclid μ) - φ (g y) -
          (∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ)) +
          (∑ i : Fin n, partialDeriv φ i (g y) * (g y) i) := by
    ext y
    rw [bregmanDivergence_eq_sum]
    simp [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  have hsum : Integrable (fun y : Fin n → ℕ ↦
      ∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ)) (poissonVecMeasure μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hgrad i).mul_const (μ i : ℝ)
  exact (((integrable_const _).sub hφg).sub hsum).add hgg

/-- **Test error versus risk identity** (`eq:jensen_gap`): for any Bregman divergence `D_φ`,
`Err(g) - Risk(g) = E[φ(Y)] - φ(μ)`. -/
theorem testError_sub_risk {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ)) :
    testError φ μ g - risk φ μ g =
      (∫ y : Fin n → ℕ, φ (natVecToEuclid y) ∂poissonVecMeasure μ) - φ (nnrealVecToEuclid μ) := by
  set P := poissonVecMeasure μ
  let f1 : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p ↦ φ (natVecToEuclid p.2)
  let f2 : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p ↦ φ (g p.1)
  let f3 : (Fin n → ℕ) × (Fin n → ℕ) → ℝ :=
    fun p ↦ ∑ i : Fin n, partialDeriv φ i (g p.1) * (p.2 i : ℝ)
  let f4 : (Fin n → ℕ) × (Fin n → ℕ) → ℝ :=
    fun p ↦ ∑ i : Fin n, partialDeriv φ i (g p.1) * (g p.1) i
  have h1 : Integrable f1 (P.prod P) := hφY.comp_snd P
  have h2 : Integrable f2 (P.prod P) := hφg.comp_fst P
  have h3_each : ∀ i : Fin n, Integrable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      partialDeriv φ i (g p.1) * (p.2 i : ℝ)) (P.prod P) := fun i ↦
    (hgrad i).mul_prod (integrable_coord_poissonVecMeasure μ i)
  have h3 : Integrable f3 (P.prod P) :=
    integrable_finsetSum Finset.univ fun i _ ↦ h3_each i
  have h4 : Integrable f4 (P.prod P) := hgg.comp_fst P
  have htest : testError φ μ g =
      (∫ y : Fin n → ℕ, φ (natVecToEuclid y) ∂P) - (∫ y : Fin n → ℕ, φ (g y) ∂P) -
        (∑ i : Fin n, (∫ y : Fin n → ℕ, partialDeriv φ i (g y) ∂P) * (μ i : ℝ)) +
        ∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i ∂P := by
    rw [testError_def]
    have heq : (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        bregmanDivergence φ (natVecToEuclid p.2) (g p.1)) = f1 - f2 - f3 + f4 := by
      ext p
      simp only [f1, f2, f3, f4, Pi.add_apply, Pi.sub_apply, bregmanDivergence_eq_sum]
      simp [mul_sub, Finset.sum_sub_distrib]
      ring
    erw [heq, integral_add ((h1.sub h2).sub h3) h4, integral_sub (h1.sub h2) h3,
      integral_sub h1 h2]
    change (∫ p, f1 p ∂(P.prod P)) - (∫ p, f2 p ∂(P.prod P)) - (∫ p, f3 p ∂(P.prod P)) +
        (∫ p, f4 p ∂(P.prod P)) = _
    rw [integral_fun_snd (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)),
      integral_fun_fst (fun y : Fin n → ℕ ↦ φ (g y)),
      integral_fun_fst (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)]
    simp only [probReal_univ, one_smul]
    rw [integral_finsetSum Finset.univ fun i _ ↦ h3_each i]
    have hprod_sum : (∑ i : Fin n, ∫ p : (Fin n → ℕ) × (Fin n → ℕ),
        partialDeriv φ i (g p.1) * (p.2 i : ℝ) ∂(P.prod P)) =
        ∑ i : Fin n, (∫ y : Fin n → ℕ, partialDeriv φ i (g y) ∂P) * (μ i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (integral_prod_mul (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
        (fun y : Fin n → ℕ ↦ (y i : ℝ))).trans (by rw [integral_coord_poissonVecMeasure μ i])
    rw [hprod_sum]
  have hrisk : risk φ μ g =
      φ (nnrealVecToEuclid μ) - (∫ y : Fin n → ℕ, φ (g y) ∂P) -
        (∑ i : Fin n, (∫ y : Fin n → ℕ, partialDeriv φ i (g y) ∂P) * (μ i : ℝ)) +
        ∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i ∂P := by
    rw [risk_def]
    let r1 : (Fin n → ℕ) → ℝ := fun _ ↦ φ (nnrealVecToEuclid μ)
    let r2 : (Fin n → ℕ) → ℝ := fun y ↦ φ (g y)
    let r3 : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ)
    let r4 : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i
    have hr1 : Integrable r1 P := integrable_const _
    have hr3_each : ∀ i : Fin n,
        Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y) * (μ i : ℝ)) P := fun i ↦
      (hgrad i).mul_const (μ i : ℝ)
    have hr3 : Integrable r3 P :=
      integrable_finsetSum Finset.univ fun i _ ↦ hr3_each i
    have heq : (fun y : Fin n → ℕ ↦ bregmanDivergence φ (nnrealVecToEuclid μ) (g y)) =
        r1 - r2 - r3 + r4 := by
      ext y
      simp only [r1, r2, r3, r4, Pi.add_apply, Pi.sub_apply, bregmanDivergence_eq_sum]
      simp [mul_sub, Finset.sum_sub_distrib]
      ring
    erw [heq, integral_add ((hr1.sub hφg).sub hr3) hgg, integral_sub (hr1.sub hφg) hr3,
      integral_sub hr1 hφg]
    change (∫ y, r1 y ∂P) - (∫ y, r2 y ∂P) - (∫ y, r3 y ∂P) + (∫ y, r4 y ∂P) = _
    rw [integral_const, probReal_univ, one_smul]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hr3_each i]
    simp [r2, r4, integral_mul_const]
  linarith

/-- Test error dominates risk (`Risk(g) ≤ Err(g)`) whenever `φ` is convex and differentiable. -/
theorem risk_le_testError {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ univ φ) (hdiff : Differentiable ℝ φ)
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ)) :
    risk φ μ g ≤ testError φ μ g := by
  have hgap := testError_sub_risk hφY hφg hgg hgrad
  have hint : Integrable (natVecToEuclid (n := n)) (poissonVecMeasure μ) := by
    rw [integrable_piLp_iff]
    intro i
    simpa using integrable_coord_poissonVecMeasure μ i
  have hjensen := hconv.map_integral_le hdiff.continuous.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hint hφY
  rw [integral_natVecToEuclid_poissonVecMeasure μ] at hjensen
  linarith

/-- **Model comparison identity**: for any two algorithms `g` and `h`, the difference in Bregman
test errors equals the difference in Bregman risks: `Err(g) - Err(h) = Risk(g) - Risk(h)`. -/
theorem testError_sub_testError_eq_risk_sub_risk {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgradg : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ))
    (hφh : Integrable (fun y : Fin n → ℕ ↦ φ (h y)) (poissonVecMeasure μ))
    (hhh : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (h y) * (h y) i)
      (poissonVecMeasure μ))
    (hgradh : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (h y))
      (poissonVecMeasure μ)) :
    testError φ μ g - testError φ μ h = risk φ μ g - risk φ μ h := by
  have hg := testError_sub_risk hφY hφg hgg hgradg
  have hh := testError_sub_risk hφY hφh hhh hgradh
  linarith

/-- **Efron's optimism theorem** for Bregman divergence (`eq:opt_bregman`): the excess of test
error over training error equals `E[⟨∇ φ(g(Y)), Y⟩] - E[⟨∇ φ(g(Y)), μ⟩]`. -/
theorem efron_optimism_bregman {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ))
    (hgradY : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y) * (y i : ℝ))
      (poissonVecMeasure μ)) :
    testError φ μ g -
        (∫ y : Fin n → ℕ, bregmanDivergence φ (natVecToEuclid y) (g y) ∂poissonVecMeasure μ) =
      (∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ) ∂poissonVecMeasure μ) -
        (∫ y : Fin n → ℕ,
          ∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ) ∂poissonVecMeasure μ) := by
  set P := poissonVecMeasure μ
  let t1 : (Fin n → ℕ) → ℝ := fun y ↦ φ (natVecToEuclid y)
  let t2 : (Fin n → ℕ) → ℝ := fun y ↦ φ (g y)
  let t3 : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ)
  let t4 : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i
  have ht3 : Integrable t3 P := integrable_finsetSum Finset.univ fun i _ ↦ hgradY i
  have htrain : (∫ y : Fin n → ℕ, bregmanDivergence φ (natVecToEuclid y) (g y) ∂P) =
      (∫ y : Fin n → ℕ, φ (natVecToEuclid y) ∂P) - (∫ y : Fin n → ℕ, φ (g y) ∂P) -
        (∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ) ∂P) +
        (∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i ∂P) := by
    have heq : (fun y : Fin n → ℕ ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) =
        t1 - t2 - t3 + t4 := by
      ext y
      simp only [t1, t2, t3, t4, Pi.add_apply, Pi.sub_apply, bregmanDivergence_eq_sum]
      simp [mul_sub, Finset.sum_sub_distrib]
      ring
    erw [heq, integral_add ((hφY.sub hφg).sub ht3) hgg, integral_sub (hφY.sub hφg) ht3,
      integral_sub hφY hφg]
  have hgap := testError_sub_risk hφY hφg hgg hgrad
  have hrisk : risk φ μ g =
      φ (nnrealVecToEuclid μ) - (∫ y : Fin n → ℕ, φ (g y) ∂P) -
        (∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ) ∂P) +
        (∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i ∂P) := by
    rw [risk_def]
    let r1 : (Fin n → ℕ) → ℝ := fun _ ↦ φ (nnrealVecToEuclid μ)
    let r3 : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ)
    have hr1 : Integrable r1 P := integrable_const _
    have hr3 : Integrable r3 P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hgrad i).mul_const (μ i : ℝ)
    have heq : (fun y : Fin n → ℕ ↦ bregmanDivergence φ (nnrealVecToEuclid μ) (g y)) =
        r1 - t2 - r3 + t4 := by
      ext y
      simp only [r1, t2, r3, t4, Pi.add_apply, Pi.sub_apply, bregmanDivergence_eq_sum]
      simp [mul_sub, Finset.sum_sub_distrib]
      ring
    erw [heq, integral_add ((hr1.sub hφg).sub hr3) hgg, integral_sub (hr1.sub hφg) hr3,
      integral_sub hr1 hφg]
    change (∫ y, r1 y ∂P) - (∫ y, t2 y ∂P) - (∫ y, r3 y ∂P) + (∫ y, t4 y ∂P) = _
    rw [integral_const, probReal_univ, one_smul]
  linarith

/-! ### Squared Euclidean loss, Poisson deviance, and positive-output padding -/

/-- Squared Euclidean norm potential `φ(x) = ‖x‖₂²` on `EuclideanSpace ℝ (Fin n)`. -/
def sqPotential {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2

/-- Definitional unfolding of `sqPotential`. -/
theorem sqPotential_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sqPotential x = ‖x‖ ^ 2 :=
  rfl

/-- `sqPotential` is everywhere Fréchet differentiable on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_sqPotential {n : ℕ} :
    Differentiable ℝ (sqPotential (n := n)) := by
  intro x
  have h1 := (hasFDerivAt_half_norm_sq x).const_mul (2 : ℝ)
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = sqPotential := by
    ext z
    rw [sqPotential_def]
    ring
  rw [heq] at h1
  exact h1.differentiableAt

/-- `sqPotential` is convex on `Set.univ`. -/
theorem convexOn_sqPotential {n : ℕ} :
    ConvexOn ℝ univ (sqPotential (n := n)) := by
  rw [convexOn_univ_iff_bregmanDivergence_nonneg differentiable_sqPotential]
  intro x y
  have heq : (sqPotential (n := n)) = fun z ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z
    rw [sqPotential_def]
    ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
  positivity

/-- The Bregman divergence of `sqPotential` is the squared Euclidean distance `‖a - b‖²`. -/
@[simp]
theorem bregmanDivergence_sqPotential {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence sqPotential a b = ‖a - b‖ ^ 2 := by
  have heq : (sqPotential (n := n)) = fun z ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z
    rw [sqPotential_def]
    ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
  ring

/-- The `i`-th partial derivative of `sqPotential` at `b` is `2 * b i`. -/
@[simp]
theorem partialDeriv_sqPotential {n : ℕ} (i : Fin n) (b : EuclideanSpace ℝ (Fin n)) :
    partialDeriv sqPotential i b = 2 * b i := by
  have h1 := (hasFDerivAt_half_norm_sq b).const_mul (2 : ℝ)
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = sqPotential := by
    ext z
    rw [sqPotential_def]
    ring
  rw [heq] at h1
  rw [partialDeriv_def, h1.fderiv, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right]
  simp

/-- Test error under squared Euclidean loss (`eq:err_sqr`). -/
theorem testError_sqPotential {n : ℕ} (μ : Fin n → ℝ≥0)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) :
    testError sqPotential μ g =
      ∫ p : (Fin n → ℕ) × (Fin n → ℕ), ‖natVecToEuclid p.2 - g p.1‖ ^ 2
        ∂((poissonVecMeasure μ).prod (poissonVecMeasure μ)) := by
  simp [testError_def]

/-- Poisson deviance loss `2 ∑ i, (a_i log(a_i / b_i) + b_i - a_i)` (`eq:err_dev`). -/
def poissonDeviance {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * ∑ i : Fin n, (a i * Real.log (a i / b i) + b i - a i)

/-- Definitional unfolding of `poissonDeviance`. -/
theorem poissonDeviance_def {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    poissonDeviance a b = 2 * ∑ i : Fin n, (a i * Real.log (a i / b i) + b i - a i) :=
  rfl

/-- Negative entropy potential `φ(x) = 2 ∑ i, x_i (log x_i - 1)` generating Poisson deviance on
the positive orthant. -/
def negEntropyPotential {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * ∑ i : Fin n, x i * (Real.log (x i) - 1)

/-- Definitional unfolding of `negEntropyPotential`. -/
theorem negEntropyPotential_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    negEntropyPotential x = 2 * ∑ i : Fin n, x i * (Real.log (x i) - 1) :=
  rfl

/-- Explicit Fréchet derivative of `negEntropyPotential` at any strictly positive vector `b`. -/
theorem hasFDerivAt_negEntropyPotential {n : ℕ} {b : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i : Fin n, 0 < b i) :
    HasFDerivAt negEntropyPotential
      (innerSL ℝ (WithLp.toLp 2 (fun i : Fin n ↦ 2 * Real.log (b i)))) b := by
  let projCLM : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * (Real.log (x i) - 1))
        ((Real.log (b i) : ℝ) • projCLM i) b := by
    intro i
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (projCLM i) b :=
      (projCLM i).hasFDerivAt
    have hlog : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (x i) - 1)
        (((b i)⁻¹ : ℝ) • projCLM i) b :=
      (hproj.log (hb i).ne').sub_const 1
    convert hproj.mul hlog using 1
    ext v
    have hbi : b i ≠ 0 := (hb i).ne'
    simp only [add_apply, smul_apply, projCLM, PiLp.proj_apply, smul_eq_mul]
    field_simp
    ring
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, x i * (Real.log (x i) - 1))
      (∑ i : Fin n, (Real.log (b i) : ℝ) • projCLM i) b := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun i _ ↦ hcoord i
  convert hsum.const_mul (2 : ℝ) using 1
  · ext v
    simp [negEntropyPotential_def, Finset.mul_sum]
  · ext v
    simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, smul_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, projCLM, PiLp.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Coordinate partial derivative of `negEntropyPotential` at a positive vector `b` is
`2 * log (b i)`. -/
theorem partialDeriv_negEntropyPotential {n : ℕ} {b : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i : Fin n, 0 < b i) (i : Fin n) :
    partialDeriv negEntropyPotential i b = 2 * Real.log (b i) := by
  rw [partialDeriv_def, (hasFDerivAt_negEntropyPotential hb).fderiv, innerSL_apply_apply,
    EuclideanSpace.inner_single_right]
  simp

/-- On nonnegative `a` and strictly positive `b`, the Bregman divergence of `negEntropyPotential`
coincides with `poissonDeviance a b`. -/
theorem bregmanDivergence_negEntropyPotential {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i : Fin n, 0 ≤ a i) (hb : ∀ i : Fin n, 0 < b i) :
    bregmanDivergence negEntropyPotential a b = poissonDeviance a b := by
  rw [(hasFDerivAt_negEntropyPotential hb).bregmanDivergence_eq,
    negEntropyPotential_def, negEntropyPotential_def, poissonDeviance_def]
  simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, PiLp.sub_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (ha i) with ha0 | hapos
  · rw [← ha0]
    simp
    ring
  · rw [Real.log_div hapos.ne' (hb i).ne']
    ring

/-- Test error under Poisson deviance loss (`eq:err_dev`) when `g` is coordinatewise strictly
positive. -/
theorem testError_negEntropyPotential {n : ℕ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} (hg : ∀ y i, 0 < (g y) i) :
    testError negEntropyPotential μ g =
      ∫ p : (Fin n → ℕ) × (Fin n → ℕ),
        poissonDeviance (natVecToEuclid p.2) (g p.1)
          ∂((poissonVecMeasure μ).prod (poissonVecMeasure μ)) := by
  rw [testError_def]
  refine MeasureTheory.integral_congr_ae (.of_forall fun p ↦ ?_)
  exact bregmanDivergence_negEntropyPotential (fun i ↦ Nat.cast_nonneg _) (hg p.1)

/-- Positive-output padded estimator (`paper.tex:608-610`): replaces zero coordinates of `g y` by
a constant `c`. -/
def paddedEstimator {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if (g y) i = 0 then c else (g y) i)

/-- Definitional unfolding of `paddedEstimator`. -/
theorem paddedEstimator_def {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : Fin n → ℕ) :
    paddedEstimator g c y = WithLp.toLp 2 (fun i ↦ if (g y) i = 0 then c else (g y) i) :=
  rfl

/-- Coordinate evaluation of `paddedEstimator`. -/
@[simp]
theorem paddedEstimator_apply {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : Fin n → ℕ) (i : Fin n) :
    paddedEstimator g c y i = if (g y) i = 0 then c else (g y) i :=
  rfl

/-- Whenever `g` has nonnegative coordinates and `0 < c`, `paddedEstimator g c` is strictly
positive coordinatewise. -/
theorem paddedEstimator_pos {n : ℕ} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : 0 < c) (hg : ∀ y i, 0 ≤ (g y) i) (y : Fin n → ℕ) (i : Fin n) :
    0 < paddedEstimator g c y i := by
  rw [paddedEstimator_apply]
  split_ifs with h0
  · exact hc
  · exact lt_of_le_of_ne (hg y i) (Ne.symm h0)

end Papers.arxiv_2212_01943
