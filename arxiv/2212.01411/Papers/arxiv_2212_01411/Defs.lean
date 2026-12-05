module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Definitions and Core Infrastructure for Selberg's Multivariate CLT Rate

This file defines the canonical Dudley (bounded Wasserstein) distance on probability measures and
random variables, proves its metric, transport, and weak-convergence properties, and introduces all
parameters, mollifiers, prime-power sums, prime sums, covariance matrices, and intermediary random
vectors used in Asher Roberts's proof of the multivariate rate of convergence for Selberg's central
limit theorem (`arXiv:2212.01411`).

## Main declarations

### Dudley distance and Euclidean pairs
- `MeasureTheory.dudleyDist`: bounded-Lipschitz (Dudley) distance on measures, with `_def`,
  nonnegativity, reflexivity, symmetry, upper bound `≤ 2`, triangle inequality, `dudleyDist_le_iff`,
  `dudleyDist_eq_toReal_iSup_ofReal`, and weak-convergence/Portmanteau bridges
  `tendsto_probabilityMeasure_of_tendsto_dudleyDist` and
  `tendsto_measure_of_tendsto_dudleyDist_of_null_frontier`.
- `ProbabilityTheory.dudleyDistRV`: Dudley distance on random variables via pushforward laws, with
  `dudleyDistRV_le_integral_dist`, `dudleyDistRV_fin2_le_integral_l1`, `dudleyDistRV_fin2_le_L2`,
  and `dudleyDistRV_fin2_le_split_event`.
- `ProbabilityTheory.euclideanPair`: canonical pairing `ℝ → ℝ → EuclideanSpace ℝ (Fin 2)`.

### Selberg CLT parameters, mollifiers, sums, and random vectors
- `SelbergCLT.paramW`, `SelbergCLT.sigmaZero`, `SelbergCLT.stdDev`, `SelbergCLT.paramX`,
  `SelbergCLT.paramY`, `SelbergCLT.tildeStdDev`, `SelbergCLT.primeFactorCount`.
- `SelbergCLT.mollifierSupport1`, `SelbergCLT.mollifierSupport2`, `SelbergCLT.mollifierSupport`,
  `SelbergCLT.mollifier1`, `SelbergCLT.mollifier2`, `SelbergCLT.mollifier`, and
  `SelbergCLT.mollifier_eq_mul`.
- `SelbergCLT.primePowerSum`, `SelbergCLT.primePowerSum1`, `SelbergCLT.primePowerSum2`,
  `SelbergCLT.complexPrimeSum`, `SelbergCLT.primeSum`, `SelbergCLT.primeSum1`,
  `SelbergCLT.primeSum2`, `primePowerSum_eq_add`, `primeSum_eq_add`.
- `SelbergCLT.targetCovMatrix` (determinant, `PosDef`, `PosSemidef`, inverse) and
  `SelbergCLT.tildeCovMatrix` (`PosSemidef`).
- Intermediary random vectors `vecV`, `vecW`, `vecX`, `vecY`, `vecP`, `vecP1`, measurability,
  asymptotic parameter helpers, and mollifier-support size bounds.

## Source correspondence
- Definition 1: `MeasureTheory.dudleyDist`, `ProbabilityTheory.dudleyDistRV`.
- Equations , , :
  `SelbergCLT.sigmaZero`, `SelbergCLT.paramW`, `ProbabilityTheory.dudleyDistRV_fin2_le_integral_l1`.
- Propositions –:
  `vecV`, `vecW`, `vecX`, `vecY`, `vecP`, `vecP1`, `mollifier`, `primePowerSum`, `primeSum`,
  `primeSum1`, `primeSum2`, `stdDev`, `tildeStdDev`, `targetCovMatrix`, `tildeCovMatrix`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2212_01411

/-! ### Part 1: Canonical Dudley (Bounded Wasserstein) Distance -/

namespace MeasureTheory

noncomputable section

section Basic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Dudley (bounded Wasserstein) distance between two measures `μ` and `ν` on a pseudometric
measurable space `X`, defined as the supremum of `|∫ f ∂μ - ∫ f ∂ν|` over all `1`-Lipschitz
functions `f : X → ℝ` satisfying `∀ x, |f x| ≤ 1`. -/
def dudleyDist (μ ν : Measure X) : ℝ :=
  sSup { r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ (∀ x, |f x| ≤ 1) ∧
    r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }

/-- Definitional unfolding of `MeasureTheory.dudleyDist`. -/
theorem dudleyDist_def (μ ν : Measure X) :
    dudleyDist μ ν =
      sSup { r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ (∀ x, |f x| ≤ 1) ∧
        r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| } := rfl

omit [PseudoMetricSpace X] in
private lemma abs_integral_le_one_of_abs_le_one {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hfb : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  calc |∫ x, f x ∂μ| = ‖∫ x, f x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
        by_cases hf : Integrable (fun x ↦ ‖f x‖) μ
        · exact integral_mono hf (integrable_const 1) fun x ↦ by
            simpa [Real.norm_eq_abs] using hfb x
        · rw [integral_undef hf]; simp
    _ = 1 := by simp

private lemma dudleyDist_set_nonempty (μ ν : Measure X) :
    { r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ (∀ x, |f x| ≤ 1) ∧
      r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }.Nonempty :=
  ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken (by simp), fun _ ↦ by simp, by simp⟩

private lemma dudleyDist_set_bddAbove (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove { r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ (∀ x, |f x| ≤ 1) ∧
      r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| } :=
  ⟨2, fun _ ⟨f, _, hfb, hr⟩ ↦ hr ▸ by
    linarith [abs_sub (∫ x, f x ∂μ) (∫ x, f x ∂ν),
      abs_integral_le_one_of_abs_le_one (μ := μ) hfb,
      abs_integral_le_one_of_abs_le_one (μ := ν) hfb]⟩

/-- The Dudley distance is nonnegative for any two measures. -/
theorem dudleyDist_nonneg (μ ν : Measure X) : 0 ≤ dudleyDist μ ν :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- The Dudley distance from any measure to itself is zero. -/
@[simp, grind =]
theorem dudleyDist_self (μ : Measure X) : dudleyDist μ μ = 0 :=
  le_antisymm (csSup_le (dudleyDist_set_nonempty μ μ) fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr])
    (dudleyDist_nonneg μ μ)

/-- The Dudley distance is symmetric. -/
theorem dudleyDist_comm (μ ν : Measure X) : dudleyDist μ ν = dudleyDist ν μ := by
  simp only [dudleyDist_def]
  congr 1; ext r
  constructor <;> rintro ⟨f, hf, hfb, rfl⟩ <;> exact ⟨f, hf, hfb, abs_sub_comm _ _⟩

/-- For probability measures, the Dudley distance is at most `2`. -/
theorem dudleyDist_le_two (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : dudleyDist μ ν ≤ 2 :=
  csSup_le (dudleyDist_set_nonempty μ ν) fun _ ⟨f, _, hfb, hr⟩ ↦ hr ▸ by
    linarith [abs_sub (∫ x, f x ∂μ) (∫ x, f x ∂ν),
      abs_integral_le_one_of_abs_le_one (μ := μ) hfb,
      abs_integral_le_one_of_abs_le_one (μ := ν) hfb]

/-- Any `1`-Lipschitz function bounded in absolute value by `1` has integral discrepancy at most
the Dudley distance between probability measures. -/
theorem abs_integral_sub_integral_le_dudleyDist {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ dudleyDist μ ν :=
  le_csSup (dudleyDist_set_bddAbove μ ν) ⟨f, hf, hfb, rfl⟩

/-- Characterization of an upper bound on `dudleyDist` for probability measures. -/
theorem dudleyDist_le_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} :
    dudleyDist μ ν ≤ C ↔
      0 ≤ C ∧ ∀ f : X → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C :=
  ⟨fun hC ↦ ⟨(dudleyDist_nonneg μ ν).trans hC, fun _ hf hfb ↦
      (abs_integral_sub_integral_le_dudleyDist hf hfb).trans hC⟩,
    fun ⟨_, h⟩ ↦ csSup_le (dudleyDist_set_nonempty μ ν) fun _ ⟨f, hf, hfb, hr⟩ ↦ hr ▸ h f hf hfb⟩

/-- Triangle inequality for the Dudley distance on probability measures. -/
theorem dudleyDist_triangle (μ ρ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    dudleyDist μ ν ≤ dudleyDist μ ρ + dudleyDist ρ ν := by
  refine dudleyDist_le_iff.2 ⟨add_nonneg (dudleyDist_nonneg μ ρ) (dudleyDist_nonneg ρ ν),
    fun f hf hfb ↦ ?_⟩
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      = |(∫ x, f x ∂μ - ∫ x, f x ∂ρ) + (∫ x, f x ∂ρ - ∫ x, f x ∂ν)| := by ring_nf
    _ ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ρ| + |∫ x, f x ∂ρ - ∫ x, f x ∂ν| := abs_add_le _ _
    _ ≤ dudleyDist μ ρ + dudleyDist ρ ν :=
      add_le_add (abs_integral_sub_integral_le_dudleyDist hf hfb)
        (abs_integral_sub_integral_le_dudleyDist hf hfb)

/-- Identification of `MeasureTheory.dudleyDist` with the `toReal` of the `ℝ≥0∞`-valued
bounded-Lipschitz supremum. -/
theorem dudleyDist_eq_toReal_iSup_ofReal (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dudleyDist μ ν =
      (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ (1 : ℝ)),
        ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν|).toReal := by
  set S : ℝ≥0∞ := ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ (1 : ℝ)),
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν|
  have hS_le : S ≤ ENNReal.ofReal (dudleyDist μ ν) :=
    iSup_le fun _ ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ENNReal.ofReal_le_ofReal <|
      abs_integral_sub_integral_le_dudleyDist hf (fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_le
  refine le_antisymm ?_ ?_
  · refine dudleyDist_le_iff.2 ⟨ENNReal.toReal_nonneg, fun f hf hfb ↦ ?_⟩
    have hto := ENNReal.toReal_mono hS_ne_top <|
      le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le
        (fun x ↦ by simpa [Real.norm_eq_abs] using hfb x) le_rfl))
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hto
  · have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_le
    rwa [ENNReal.toReal_ofReal (dudleyDist_nonneg μ ν)] at hto

end Basic

section WeakConvergence

variable {X ι : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- On a Polish Borel space, convergence to `0` in Dudley distance implies weak convergence of
probability measures. -/
theorem tendsto_probabilityMeasure_of_tendsto_dudleyDist
    (h : Tendsto (fun i ↦ dudleyDist (μs i : Measure X) (μ : Measure X)) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  rw [TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
    (R := 1) zero_lt_one]
  have hEq : (fun i ↦ ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ (1 : ℝ)),
      ENNReal.ofReal |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)|) =
      fun i ↦ ENNReal.ofReal (dudleyDist (μs i : Measure X) (μ : Measure X)) := by
    funext i
    have hne : (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ (1 : ℝ)),
        ENNReal.ofReal |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)|) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2)) <|
        iSup_le fun _ ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ENNReal.ofReal_le_ofReal <|
          (abs_integral_sub_integral_le_dudleyDist hf
            (fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)).trans
            (dudleyDist_le_two (μs i : Measure X) (μ : Measure X))
    rw [dudleyDist_eq_toReal_iSup_ofReal, ENNReal.ofReal_toReal hne]
  rw [hEq]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- On a Polish Borel space, convergence to `0` in Dudley distance implies convergence of the
real-valued probabilities of every set whose topological frontier has zero limit measure. -/
theorem tendsto_measure_of_tendsto_dudleyDist_of_null_frontier
    (h : Tendsto (fun i ↦ dudleyDist (μs i : Measure X) (μ : Measure X)) l (𝓝 0))
    {B : Set X} (hB : (μ : Measure X) (frontier B) = 0) :
    Tendsto (fun i ↦ ((μs i : Measure X) B).toReal) l (𝓝 ((μ : Measure X) B).toReal) :=
  (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) B)).comp <|
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_probabilityMeasure_of_tendsto_dudleyDist h) hB

end WeakConvergence

end

end MeasureTheory

namespace ProbabilityTheory

noncomputable section

/-- Canonical pairing of two real numbers into `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanPair (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `ProbabilityTheory.euclideanPair`. -/
theorem euclideanPair_def (a b : ℝ) : euclideanPair a b = WithLp.toLp 2 ![a, b] := rfl

@[simp, grind =]
theorem euclideanPair_apply_zero (a b : ℝ) : euclideanPair a b 0 = a := rfl

@[simp, grind =]
theorem euclideanPair_apply_one (a b : ℝ) : euclideanPair a b 1 = b := rfl

/-- The squared Euclidean norm of `euclideanPair a b` is `a ^ 2 + b ^ 2`. -/
theorem norm_euclideanPair_sq (a b : ℝ) : ‖euclideanPair a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- The Euclidean norm of `euclideanPair a b` is `√(a ^ 2 + b ^ 2)`. -/
theorem norm_euclideanPair (a b : ℝ) : ‖euclideanPair a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (euclideanPair a b)), norm_euclideanPair_sq]

/-- The Euclidean distance between two `euclideanPair`s is `√((a - c) ^ 2 + (b - d) ^ 2)`. -/
theorem dist_euclideanPair (a b c d : ℝ) :
    dist (euclideanPair a b) (euclideanPair c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : euclideanPair a b - euclideanPair c d = euclideanPair (a - c) (b - d) := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_euclideanPair]

/-- The Euclidean distance in `EuclideanSpace ℝ (Fin 2)` is bounded by the `ℓ¹` coordinate sum. -/
theorem dist_fin2_le_l1 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hsq : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hle : dist x y ^ 2 ≤ (|x 0 - y 0| + |x 1 - y 1|) ^ 2 := by
    rw [hsq, add_sq, sq_abs, sq_abs]
    nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
  nlinarith [dist_nonneg (x := x) (y := y), abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-- `euclideanPair` is measurable in its two real arguments. -/
@[fun_prop]
theorem measurable_euclideanPair {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ euclideanPair (f ω) (g ω) := by
  have heq : (fun ω ↦ euclideanPair (f ω) (g ω)) =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
        fun ω i ↦ Fin.cases (f ω) (fun _ ↦ g ω) i := by
    funext ω; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
    (Measurable.of_eval fun i ↦ by fin_cases i <;> assumption)

section DudleyRV

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Dudley distance between two random variables `X₁, X₂ : Ω → X` on a measure space `(Ω, P)`,
defined as the Dudley distance between their pushforward laws `P.map X₁` and `P.map X₂`. -/
def dudleyDistRV (P : Measure Ω) (X₁ X₂ : Ω → X) : ℝ :=
  MeasureTheory.dudleyDist (P.map X₁) (P.map X₂)

/-- Definitional unfolding of `ProbabilityTheory.dudleyDistRV`. -/
theorem dudleyDistRV_def (P : Measure Ω) (X₁ X₂ : Ω → X) :
    dudleyDistRV P X₁ X₂ = MeasureTheory.dudleyDist (P.map X₁) (P.map X₂) := rfl

/-- If `X₁` has law `μ` and `X₂` has law `ν` under `P`, then `dudleyDistRV P X₁ X₂` equals
`MeasureTheory.dudleyDist μ ν`. -/
theorem dudleyDistRV_eq_dudleyDist_of_hasLaw {P : Measure Ω} {X₁ X₂ : Ω → X} {μ ν : Measure X}
    (h₁ : HasLaw X₁ μ P) (h₂ : HasLaw X₂ ν P) :
    dudleyDistRV P X₁ X₂ = MeasureTheory.dudleyDist μ ν := by
  rw [dudleyDistRV_def, h₁.map_eq, h₂.map_eq]

/-- The Dudley distance between random variables is nonnegative. -/
theorem dudleyDistRV_nonneg (P : Measure Ω) (X₁ X₂ : Ω → X) : 0 ≤ dudleyDistRV P X₁ X₂ :=
  MeasureTheory.dudleyDist_nonneg _ _

/-- The Dudley distance from a random variable to itself is zero. -/
@[simp, grind =]
theorem dudleyDistRV_self (P : Measure Ω) (X₁ : Ω → X) : dudleyDistRV P X₁ X₁ = 0 :=
  MeasureTheory.dudleyDist_self _

/-- The Dudley distance between random variables is symmetric. -/
theorem dudleyDistRV_comm (P : Measure Ω) (X₁ X₂ : Ω → X) :
    dudleyDistRV P X₁ X₂ = dudleyDistRV P X₂ X₁ :=
  MeasureTheory.dudleyDist_comm _ _

/-- Triangle inequality for the Dudley distance between random variables on a probability space. -/
theorem dudleyDistRV_triangle (P : Measure Ω) [IsProbabilityMeasure P] (X₁ X₂ X₃ : Ω → X) :
    dudleyDistRV P X₁ X₃ ≤ dudleyDistRV P X₁ X₂ + dudleyDistRV P X₂ X₃ :=
  MeasureTheory.dudleyDist_triangle (P.map X₁) (P.map X₂) (P.map X₃)

private lemma integrable_comp_of_lipschitz_bdd [OpensMeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → X} (hY : AEMeasurable Y P)
    {f : X → ℝ} (hf : LipschitzWith 1 f) (hfb : ∀ x, |f x| ≤ 1) :
    Integrable (fun ω ↦ f (Y ω)) P :=
  Integrable.of_bound (hf.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hfb (Y ω))

/-- Coupling upper bound: the Dudley distance between two random variables is bounded by the
expected distance between them. -/
theorem dudleyDistRV_le_integral_dist [OpensMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₁ X₂ : Ω → X}
    (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P)
    (hint : Integrable (fun ω ↦ dist (X₁ ω) (X₂ ω)) P) :
    dudleyDistRV P X₁ X₂ ≤ ∫ ω, dist (X₁ ω) (X₂ ω) ∂P := by
  rw [dudleyDistRV_def, MeasureTheory.dudleyDist_le_iff]
  refine ⟨integral_nonneg fun _ ↦ dist_nonneg, fun f hf hfb ↦ ?_⟩
  rw [integral_map h₁ hf.continuous.aestronglyMeasurable,
    integral_map h₂ hf.continuous.aestronglyMeasurable]
  have hf₁ := integrable_comp_of_lipschitz_bdd h₁ hf hfb
  have hf₂ := integrable_comp_of_lipschitz_bdd h₂ hf hfb
  rw [← integral_sub hf₁ hf₂]
  calc |∫ ω, (f (X₁ ω) - f (X₂ ω)) ∂P|
      = ‖∫ ω, (f (X₁ ω) - f (X₂ ω)) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖f (X₁ ω) - f (X₂ ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, dist (X₁ ω) (X₂ ω) ∂P :=
        integral_mono (hf₁.sub hf₂).norm hint fun ω ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq]; simpa using hf.dist_le_mul (X₁ ω) (X₂ ω)

/-- `L¹`-coordinate upper bound for the Dudley distance between `ℝ²`-valued random vectors. -/
theorem dudleyDistRV_fin2_le_integral_l1 (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin 2)}
    (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P)
    (hint₀ : Integrable (fun ω ↦ |X₁ ω 0 - X₂ ω 0|) P)
    (hint₁ : Integrable (fun ω ↦ |X₁ ω 1 - X₂ ω 1|) P) :
    dudleyDistRV P X₁ X₂ ≤ ∫ ω, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω, |X₁ ω 1 - X₂ ω 1| ∂P := by
  have hdist_int : Integrable (fun ω ↦ dist (X₁ ω) (X₂ ω)) P :=
    (hint₀.add hint₁).mono'
      (continuous_dist.measurable.comp_aemeasurable (h₁.prodMk h₂)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg dist_nonneg]; exact dist_fin2_le_l1 (X₁ ω) (X₂ ω))
  calc dudleyDistRV P X₁ X₂
      ≤ ∫ ω, dist (X₁ ω) (X₂ ω) ∂P := dudleyDistRV_le_integral_dist P h₁ h₂ hdist_int
    _ ≤ ∫ ω, (|X₁ ω 0 - X₂ ω 0| + |X₁ ω 1 - X₂ ω 1|) ∂P :=
        integral_mono hdist_int (hint₀.add hint₁) fun ω ↦ dist_fin2_le_l1 (X₁ ω) (X₂ ω)
    _ = ∫ ω, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω, |X₁ ω 1 - X₂ ω 1| ∂P := integral_add hint₀ hint₁

/-- `L²` upper bound for the Dudley distance between `ℝ²`-valued random vectors. -/
theorem dudleyDistRV_fin2_le_L2 (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin 2)}
    (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P)
    (hsq : Integrable (fun ω ↦ (X₁ ω 0 - X₂ ω 0) ^ 2 + (X₁ ω 1 - X₂ ω 1) ^ 2) P) :
    dudleyDistRV P X₁ X₂ ≤
      Real.sqrt (∫ ω, ((X₁ ω 0 - X₂ ω 0) ^ 2 + (X₁ ω 1 - X₂ ω 1) ^ 2) ∂P) := by
  have hdist_sq (ω : Ω) : dist (X₁ ω) (X₂ ω) ^ 2 =
      (X₁ ω 0 - X₂ ω 0) ^ 2 + (X₁ ω 1 - X₂ ω 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hdist_meas : AEStronglyMeasurable (fun ω ↦ dist (X₁ ω) (X₂ ω)) P :=
    (continuous_dist.measurable.comp_aemeasurable (h₁.prodMk h₂)).aestronglyMeasurable
  have hmemLp : MemLp (fun ω ↦ dist (X₁ ω) (X₂ ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hdist_meas]
    simpa [Real.norm_of_nonneg dist_nonneg, hdist_sq] using hsq
  have hcs : ∫ ω, dist (X₁ ω) (X₂ ω) ∂P ≤ Real.sqrt (∫ ω, dist (X₁ ω) (X₂ ω) ^ 2 ∂P) := by
    have hmul := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      (ae_of_all P fun _ ↦ dist_nonneg (x := X₁ _) (y := X₂ _))
      (ae_of_all P fun _ ↦ zero_le_one)
      (by simpa using hmemLp) (by simpa using memLp_const (1 : ℝ))
    have h1 : (∫ _ : Ω, (1 : ℝ) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = 1 := by simp
    simp only [mul_one, h1] at hmul
    simpa [Real.sqrt_eq_rpow, Real.rpow_two] using hmul
  calc dudleyDistRV P X₁ X₂
      ≤ ∫ ω, dist (X₁ ω) (X₂ ω) ∂P :=
        dudleyDistRV_le_integral_dist P h₁ h₂ (hmemLp.integrable one_le_two)
    _ ≤ Real.sqrt (∫ ω, dist (X₁ ω) (X₂ ω) ^ 2 ∂P) := hcs
    _ = Real.sqrt (∫ ω, ((X₁ ω 0 - X₂ ω 0) ^ 2 + (X₁ ω 1 - X₂ ω 1) ^ 2) ∂P) := by
        simp_rw [hdist_sq]

/-- Event-splitting bound for the Dudley distance between `ℝ²`-valued random vectors: on `A ∩ B`
the Lipschitz property yields coordinate `L¹` errors, while on `Aᶜ ∪ Bᶜ` the bound `|f| ≤ 1`
contributes `2 * P(Aᶜ) + 2 * P(Bᶜ)`. -/
theorem dudleyDistRV_fin2_le_split_event (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin 2)}
    (h₁ : AEMeasurable X₁ P) (h₂ : AEMeasurable X₂ P)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hint₀ : IntegrableOn (fun ω ↦ |X₁ ω 0 - X₂ ω 0|) A P)
    (hint₁ : IntegrableOn (fun ω ↦ |X₁ ω 1 - X₂ ω 1|) B P) :
    dudleyDistRV P X₁ X₂ ≤
      ∫ ω in A, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω in B, |X₁ ω 1 - X₂ ω 1| ∂P +
        2 * (P Aᶜ).toReal + 2 * (P Bᶜ).toReal := by
  rw [dudleyDistRV_def, MeasureTheory.dudleyDist_le_iff]
  refine ⟨by positivity, fun f hf hfb ↦ ?_⟩
  rw [integral_map h₁ hf.continuous.aestronglyMeasurable,
    integral_map h₂ hf.continuous.aestronglyMeasurable]
  have hf₁ := integrable_comp_of_lipschitz_bdd h₁ hf hfb
  have hf₂ := integrable_comp_of_lipschitz_bdd h₂ hf hfb
  have hdiff : Integrable (fun ω ↦ |f (X₁ ω) - f (X₂ ω)|) P := by
    simpa [Real.norm_eq_abs] using (hf₁.sub hf₂).norm
  have hmain : ∫ ω in A ∩ B, |f (X₁ ω) - f (X₂ ω)| ∂P ≤
      ∫ ω in A, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω in B, |X₁ ω 1 - X₂ ω 1| ∂P := by
    have h0' : IntegrableOn (fun ω ↦ |X₁ ω 0 - X₂ ω 0|) (A ∩ B) P :=
      hint₀.mono_set Set.inter_subset_left
    have h1' : IntegrableOn (fun ω ↦ |X₁ ω 1 - X₂ ω 1|) (A ∩ B) P :=
      hint₁.mono_set Set.inter_subset_right
    calc ∫ ω in A ∩ B, |f (X₁ ω) - f (X₂ ω)| ∂P
        ≤ ∫ ω in A ∩ B, (|X₁ ω 0 - X₂ ω 0| + |X₁ ω 1 - X₂ ω 1|) ∂P :=
          integral_mono hdiff.integrableOn (h0'.add h1') fun ω ↦
            (by rw [← Real.dist_eq]; simpa using hf.dist_le_mul (X₁ ω) (X₂ ω) :
              |f (X₁ ω) - f (X₂ ω)| ≤ dist (X₁ ω) (X₂ ω)).trans (dist_fin2_le_l1 _ _)
      _ = ∫ ω in A ∩ B, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω in A ∩ B, |X₁ ω 1 - X₂ ω 1| ∂P :=
          integral_add h0' h1'
      _ ≤ ∫ ω in A, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω in B, |X₁ ω 1 - X₂ ω 1| ∂P :=
          add_le_add
            (setIntegral_mono_set hint₀ (ae_of_all _ fun _ ↦ abs_nonneg _)
              (ae_of_all _ fun _ h ↦ h.1))
            (setIntegral_mono_set hint₁ (ae_of_all _ fun _ ↦ abs_nonneg _)
              (ae_of_all _ fun _ h ↦ h.2))
  have htail : ∫ ω in (A ∩ B)ᶜ, |f (X₁ ω) - f (X₂ ω)| ∂P ≤
      2 * (P Aᶜ).toReal + 2 * (P Bᶜ).toReal := by
    calc ∫ ω in (A ∩ B)ᶜ, |f (X₁ ω) - f (X₂ ω)| ∂P
        ≤ ∫ _ in (A ∩ B)ᶜ, (2 : ℝ) ∂P :=
          integral_mono hdiff.integrableOn (integrable_const 2) fun ω ↦ by
            linarith [abs_sub (f (X₁ ω)) (f (X₂ ω)), hfb (X₁ ω), hfb (X₂ ω)]
      _ = 2 * (P (A ∩ B)ᶜ).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ 2 * ((P Aᶜ).toReal + (P Bᶜ).toReal) := by
          gcongr; rw [Set.compl_inter]
          have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2
            ⟨measure_ne_top P Aᶜ, measure_ne_top P Bᶜ⟩) (measure_union_le Aᶜ Bᶜ)
          rwa [ENNReal.toReal_add (measure_ne_top P Aᶜ) (measure_ne_top P Bᶜ)] at hto
      _ = 2 * (P Aᶜ).toReal + 2 * (P Bᶜ).toReal := by ring
  rw [← integral_sub hf₁ hf₂]
  calc |∫ ω, (f (X₁ ω) - f (X₂ ω)) ∂P|
      = ‖∫ ω, (f (X₁ ω) - f (X₂ ω)) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖f (X₁ ω) - f (X₂ ω)‖ ∂P := norm_integral_le_integral_norm _
    _ = ∫ ω, |f (X₁ ω) - f (X₂ ω)| ∂P := by simp_rw [Real.norm_eq_abs]
    _ = ∫ ω in A ∩ B, |f (X₁ ω) - f (X₂ ω)| ∂P + ∫ ω in (A ∩ B)ᶜ, |f (X₁ ω) - f (X₂ ω)| ∂P :=
        (integral_add_compl (hA.inter hB) hdiff).symm
    _ ≤ ∫ ω in A, |X₁ ω 0 - X₂ ω 0| ∂P + ∫ ω in B, |X₁ ω 1 - X₂ ω 1| ∂P +
          2 * (P Aᶜ).toReal + 2 * (P Bᶜ).toReal := by linarith

end DudleyRV

end

end ProbabilityTheory

/-! ### Part 2: Paper Parameters, Mollifiers, Prime Sums, and Observables -/

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! #### Asymptotic parameters and prime-factor multiplicity -/

/-- The shift parameter `W = K (log log log T)²`. -/
def paramW (K T : ℝ) : ℝ := K * (Real.log (Real.log (Real.log T))) ^ 2

theorem paramW_def (K T : ℝ) : paramW K T = K * (Real.log (Real.log (Real.log T))) ^ 2 := rfl

/-- The shifted abscissa `σ₀ = 1 / 2 + W / log T`. -/
def sigmaZero (K T : ℝ) : ℝ := 1 / 2 + paramW K T / Real.log T

theorem sigmaZero_def (K T : ℝ) : sigmaZero K T = 1 / 2 + paramW K T / Real.log T := rfl

/-- The Selberg central limit standard deviation `𝔰 = √((1 / 2) log log T)`. -/
def stdDev (T : ℝ) : ℝ := Real.sqrt ((1 / 2) * Real.log (Real.log T))

theorem stdDev_def (T : ℝ) : stdDev T = Real.sqrt ((1 / 2) * Real.log (Real.log T)) := rfl

/-- The upper cutoff `X = T ^ (1 / (K' log log log T))` for the mollifier and prime sum. -/
def paramX (K' T : ℝ) : ℝ := T ^ (1 / (K' * Real.log (Real.log (Real.log T))))

theorem paramX_def (K' T : ℝ) :
    paramX K' T = T ^ (1 / (K' * Real.log (Real.log (Real.log T)))) := rfl

/-- The intermediate cutoff `Y = T ^ (1 / (K' log log T))`. -/
def paramY (K' T : ℝ) : ℝ := T ^ (1 / (K' * Real.log (Real.log T)))

theorem paramY_def (K' T : ℝ) : paramY K' T = T ^ (1 / (K' * Real.log (Real.log T))) := rfl

/-- Number of prime factors of `n` counted with multiplicity, `Ω(n)`. -/
def primeFactorCount (n : ℕ) : ℕ := n.primeFactorsList.length

theorem primeFactorCount_def (n : ℕ) : primeFactorCount n = n.primeFactorsList.length := rfl

@[simp, grind =]
theorem primeFactorCount_one : primeFactorCount 1 = 0 := by simp [primeFactorCount_def]

@[simp, grind =]
theorem primeFactorCount_prime {p : ℕ} (hp : p.Prime) : primeFactorCount p = 1 := by
  simp [primeFactorCount_def, Nat.primeFactorsList_prime hp]

/-- `primeFactorCount` is completely additive on nonzero natural numbers. -/
theorem primeFactorCount_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeFactorCount (a * b) = primeFactorCount a + primeFactorCount b := by
  simp only [primeFactorCount_def]
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

/-! #### Two-stage mollifier support and Dirichlet polynomials -/

/-- Support of `M₁`: squarefree products of at most `100 log log T` primes `p ≤ Y`. -/
def mollifierSupport1 (K' T : ℝ) : Finset ℕ :=
  (((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime).powerset.filter
    fun S ↦ (S.card : ℝ) ≤ 100 * Real.log (Real.log T)).image (fun S ↦ ∏ p ∈ S, p)

theorem mollifierSupport1_def (K' T : ℝ) :
    mollifierSupport1 K' T =
      (((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime).powerset.filter
        fun S ↦ (S.card : ℝ) ≤ 100 * Real.log (Real.log T)).image (fun S ↦ ∏ p ∈ S, p) := rfl

/-- Support of `M₂`: squarefree products of at most `100 log log log T` primes `Y < p ≤ X`. -/
def mollifierSupport2 (K' T : ℝ) : Finset ℕ :=
  ((((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
      (fun p : ℕ ↦ paramY K' T < (p : ℝ))).powerset.filter
    fun S ↦ (S.card : ℝ) ≤ 100 * Real.log (Real.log (Real.log T))).image (fun S ↦ ∏ p ∈ S, p)

theorem mollifierSupport2_def (K' T : ℝ) :
    mollifierSupport2 K' T =
      ((((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ))).powerset.filter
        fun S ↦ (S.card : ℝ) ≤ 100 * Real.log (Real.log (Real.log T))).image
        (fun S ↦ ∏ p ∈ S, p) := rfl

/-- Support of `M = M₁ M₂`: products `n₁ * n₂` with `n₁ ∈ mollifierSupport1` and
`n₂ ∈ mollifierSupport2`. -/
def mollifierSupport (K' T : ℝ) : Finset ℕ :=
  (mollifierSupport1 K' T ×ˢ mollifierSupport2 K' T).image (fun p ↦ p.1 * p.2)

theorem mollifierSupport_def (K' T : ℝ) :
    mollifierSupport K' T =
      (mollifierSupport1 K' T ×ˢ mollifierSupport2 K' T).image (fun p ↦ p.1 * p.2) := rfl

/-- Membership characterization for `mollifierSupport1`. -/
theorem mem_mollifierSupport1_iff {K' T : ℝ} {n : ℕ} :
    n ∈ mollifierSupport1 K' T ↔
      Squarefree n ∧ (∀ p ∈ n.primeFactors, p ≤ ⌊paramY K' T⌋₊) ∧
        (n.primeFactors.card : ℝ) ≤ 100 * Real.log (Real.log T) := by
  rw [mollifierSupport1_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hpf : (∏ p ∈ S, p).primeFactors = S :=
      Nat.primeFactors_prod fun p hp ↦ (Finset.mem_filter.1 (hS.1 hp)).2
    refine ⟨by simpa [hpf] using Nat.squarefree_prod_primeFactors (∏ p ∈ S, p),
      fun p hp ↦ Finset.mem_Iic.1 (Finset.mem_filter.1 (hS.1 (hpf ▸ hp))).1,
      by rw [hpf]; exact hS.2⟩
  · rintro ⟨hsq, hle, hcard⟩
    refine ⟨n.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (hle p hp),
      Nat.prime_of_mem_primeFactors hp⟩, hcard⟩

/-- Membership characterization for `mollifierSupport2`. -/
theorem mem_mollifierSupport2_iff {K' T : ℝ} {n : ℕ} :
    n ∈ mollifierSupport2 K' T ↔
      Squarefree n ∧ (∀ p ∈ n.primeFactors, p ≤ ⌊paramX K' T⌋₊ ∧ paramY K' T < (p : ℝ)) ∧
        (n.primeFactors.card : ℝ) ≤ 100 * Real.log (Real.log (Real.log T)) := by
  rw [mollifierSupport2_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hpf : (∏ p ∈ S, p).primeFactors = S :=
      Nat.primeFactors_prod fun p hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 (hS.1 hp)).1).2
    refine ⟨by simpa [hpf] using Nat.squarefree_prod_primeFactors (∏ p ∈ S, p),
      fun p hp ↦ ?_, by rw [hpf]; exact hS.2⟩
    have hmem := Finset.mem_filter.1 (hS.1 (hpf ▸ hp))
    exact ⟨Finset.mem_Iic.1 (Finset.mem_filter.1 hmem.1).1, hmem.2⟩
  · rintro ⟨hsq, hrange, hcard⟩
    refine ⟨n.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun p hp ↦ Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (hrange p hp).1, Nat.prime_of_mem_primeFactors hp⟩,
        (hrange p hp).2⟩, hcard⟩

/-- Every element of `mollifierSupport1` is coprime to every element of `mollifierSupport2`
when `0 ≤ paramY K' T`. -/
theorem coprime_of_mem_mollifierSupport {K' T : ℝ} (hY : 0 ≤ paramY K' T) {a b : ℕ}
    (ha : a ∈ mollifierSupport1 K' T) (hb : b ∈ mollifierSupport2 K' T) : Nat.Coprime a b := by
  rw [mem_mollifierSupport1_iff] at ha; rw [mem_mollifierSupport2_iff] at hb
  refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ ?_
  have hp1 := ha.2.1 p (Nat.mem_primeFactors.2 ⟨hp, hpa, ha.1.ne_zero⟩)
  have hp2 := (hb.2.1 p (Nat.mem_primeFactors.2 ⟨hp, hpb, hb.1.ne_zero⟩)).2
  linarith [(Nat.le_floor_iff hY).1 hp1]

/-- Membership characterization for `mollifierSupport`. -/
theorem mem_mollifierSupport_iff {K' T : ℝ} {n : ℕ} :
    n ∈ mollifierSupport K' T ↔
      ∃ a ∈ mollifierSupport1 K' T, ∃ b ∈ mollifierSupport2 K' T, a * b = n := by
  rw [mollifierSupport_def, Finset.mem_image]
  exact ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦
      ⟨a, (Finset.mem_product.1 hab).1, b, (Finset.mem_product.1 hab).2, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, h⟩⟩

/-- The first-stage mollifier `M₁(s) = ∑_{n ∈ mollifierSupport1} μ(n) n^{-s}`. -/
def mollifier1 (K' T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ mollifierSupport1 K' T, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)

theorem mollifier1_def (K' T : ℝ) (s : ℂ) :
    mollifier1 K' T s =
      ∑ n ∈ mollifierSupport1 K' T, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s) := rfl

/-- The second-stage mollifier `M₂(s) = ∑_{n ∈ mollifierSupport2} μ(n) n^{-s}`. -/
def mollifier2 (K' T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ mollifierSupport2 K' T, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)

theorem mollifier2_def (K' T : ℝ) (s : ℂ) :
    mollifier2 K' T s =
      ∑ n ∈ mollifierSupport2 K' T, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s) := rfl

/-- The combined mollifier `M(s) = ∑_{n ∈ mollifierSupport} μ(n) n^{-s}`. -/
def mollifier (K' T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ mollifierSupport K' T, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)

theorem mollifier_def (K' T : ℝ) (s : ℂ) :
    mollifier K' T s =
      ∑ n ∈ mollifierSupport K' T, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s) := rfl

/-- The combined mollifier factors as `M(s) = M₁(s) * M₂(s)` whenever `0 ≤ paramY K' T`. -/
theorem mollifier_eq_mul {K' T : ℝ} (hY : 0 ≤ paramY K' T) (s : ℂ) :
    mollifier K' T s = mollifier1 K' T s * mollifier2 K' T s := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2)
      (mollifierSupport1 K' T ×ˢ mollifierSupport2 K' T : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Set.mem_prod, Finset.mem_coe] at h₁ h₂
    dsimp only at heq
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      ((coprime_of_mem_mollifierSupport hY h₁.1 h₂.2).dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩)
      ((coprime_of_mem_mollifierSupport hY h₂.1 h₁.2).dvd_of_dvd_mul_right ⟨b₂, heq⟩)
    exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (mem_mollifierSupport1_iff.1 h₁.1).1.ne_zero) (ha_eq ▸ heq))
  rw [mollifier_def, mollifierSupport_def, Finset.sum_image (by simpa using hinj),
    mollifier1_def, mollifier2_def, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_product] at hab
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (coprime_of_mem_mollifierSupport hY hab.1 hab.2)
  have hcpow : ((a * b : ℕ) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) := by
    simpa [Nat.cast_mul] using Complex.mul_cpow_ofReal_nonneg
      (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b) (-s)
  rw [hmu, Int.cast_mul, hcpow]; ring

/-! #### Prime-power sums and prime sums -/

/-- The truncated Dirichlet polynomial `𝒫_X(s) = ∑_{2 ≤ n ≤ X} (Λ(n) / log n) n^{-s}`. -/
def primePowerSum (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

theorem primePowerSum_def (X : ℝ) (s : ℂ) :
    primePowerSum X s =
      ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := rfl

/-- The first part `𝒫₁(s) = ∑_{2 ≤ n ≤ Y} (Λ(n) / log n) n^{-s}`. -/
def primePowerSum1 (K' T : ℝ) (s : ℂ) : ℂ := primePowerSum (paramY K' T) s

theorem primePowerSum1_def (K' T : ℝ) (s : ℂ) :
    primePowerSum1 K' T s = primePowerSum (paramY K' T) s := rfl

/-- The second part `𝒫₂(s) = ∑_{Y < n ≤ X} (Λ(n) / log n) n^{-s}`. -/
def primePowerSum2 (K' T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (⌊paramY K' T⌋₊ + 1) ⌊paramX K' T⌋₊,
    ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

theorem primePowerSum2_def (K' T : ℝ) (s : ℂ) :
    primePowerSum2 K' T s =
      ∑ n ∈ Finset.Icc (⌊paramY K' T⌋₊ + 1) ⌊paramX K' T⌋₊,
        ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := rfl

/-- Additive splitting `𝒫_X(s) = 𝒫₁(s) + 𝒫₂(s)` when `2 ≤ Y ≤ X`. -/
theorem primePowerSum_eq_add {K' T : ℝ} (h2Y : 2 ≤ paramY K' T)
    (hYX : paramY K' T ≤ paramX K' T) (s : ℂ) :
    primePowerSum (paramX K' T) s = primePowerSum1 K' T s + primePowerSum2 K' T s := by
  have h2 : 2 ≤ ⌊paramY K' T⌋₊ := Nat.le_floor h2Y
  have hle : ⌊paramY K' T⌋₊ ≤ ⌊paramX K' T⌋₊ := Nat.floor_mono hYX
  rw [primePowerSum_def, primePowerSum1_def, primePowerSum_def, primePowerSum2_def]
  have hunion : Finset.Icc 2 ⌊paramX K' T⌋₊ =
      Finset.Icc 2 ⌊paramY K' T⌋₊ ∪ Finset.Icc (⌊paramY K' T⌋₊ + 1) ⌊paramX K' T⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 ⌊paramY K' T⌋₊)
      (Finset.Icc (⌊paramY K' T⌋₊ + 1) ⌊paramX K' T⌋₊) :=
    Finset.disjoint_left.2 fun _ h1 h2' ↦ by simp only [Finset.mem_Icc] at h1 h2'; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Complex prime Dirichlet polynomial `∑_{A < p ≤ B} p^{-s}`. -/
def complexPrimeSum (A B : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)), (p : ℂ) ^ (-s)

theorem complexPrimeSum_def (A B : ℝ) (s : ℂ) :
    complexPrimeSum A B s =
      ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
        (p : ℂ) ^ (-s) := rfl

/-- Real part of the prime Dirichlet polynomial `P_X(s) = Re ∑_{p ≤ X} p^{-s}`. -/
def primeSum (X : ℝ) (s : ℂ) : ℝ := (complexPrimeSum 0 X s).re

theorem primeSum_def (X : ℝ) (s : ℂ) : primeSum X s = (complexPrimeSum 0 X s).re := rfl

/-- First-stage prime sum `P₁(s) = Re ∑_{p ≤ Y} p^{-s}`. -/
def primeSum1 (K' T : ℝ) (s : ℂ) : ℝ := (complexPrimeSum 0 (paramY K' T) s).re

theorem primeSum1_def (K' T : ℝ) (s : ℂ) :
    primeSum1 K' T s = (complexPrimeSum 0 (paramY K' T) s).re := rfl

/-- Second-stage prime sum `P₂(s) = Re ∑_{Y < p ≤ X} p^{-s}`. -/
def primeSum2 (K' T : ℝ) (s : ℂ) : ℝ := (complexPrimeSum (paramY K' T) (paramX K' T) s).re

theorem primeSum2_def (K' T : ℝ) (s : ℂ) :
    primeSum2 K' T s = (complexPrimeSum (paramY K' T) (paramX K' T) s).re := rfl

/-- Additive splitting `P_X(s) = P₁(s) + P₂(s)` when `0 ≤ Y ≤ X`. -/
theorem primeSum_eq_add {K' T : ℝ} (h0Y : 0 ≤ paramY K' T)
    (hYX : paramY K' T ≤ paramX K' T) (s : ℂ) :
    primeSum (paramX K' T) s = primeSum1 K' T s + primeSum2 K' T s := by
  rw [primeSum_def, primeSum1_def, primeSum2_def, ← Complex.add_re]
  congr 1
  rw [complexPrimeSum_def, complexPrimeSum_def, complexPrimeSum_def]
  have hunion :
      ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ (0 : ℝ) < (p : ℝ)) =
        ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ (0 : ℝ) < (p : ℝ)) ∪
          ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
            (fun p : ℕ ↦ paramY K' T < (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union]
    constructor
    · rintro ⟨⟨hpX, hp⟩, hp0⟩
      by_cases hle : (p : ℝ) ≤ paramY K' T
      · exact Or.inl ⟨⟨(Nat.le_floor_iff h0Y).2 hle, hp⟩, hp0⟩
      · exact Or.inr ⟨⟨hpX, hp⟩, not_le.1 hle⟩
    · rintro (⟨⟨hpY, hp⟩, hp0⟩ | ⟨⟨hpX, hp⟩, hpY⟩)
      · exact ⟨⟨hpY.trans (Nat.floor_mono hYX), hp⟩, hp0⟩
      · exact ⟨⟨hpX, hp⟩, h0Y.trans_lt hpY⟩
  have hdisj : Disjoint
      (((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ (0 : ℝ) < (p : ℝ)))
      (((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
        (fun p : ℕ ↦ paramY K' T < (p : ℝ))) :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Iic] at h1 h2
      linarith [(Nat.le_floor_iff h0Y).1 h1.1.1, h2.2]
  rw [hunion, Finset.sum_union hdisj]

/-- Adjusted standard deviation `𝔰̃ = √((1 / 2) ∑_{p ≤ Y} 1 / p)`. -/
def tildeStdDev (K' T : ℝ) : ℝ :=
  Real.sqrt ((1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p)

theorem tildeStdDev_def (K' T : ℝ) :
    tildeStdDev K' T =
      Real.sqrt ((1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) := rfl

/-! #### Target covariance matrix -/

/-- The `2 × 2` target covariance matrix `C(α) = [[1, α], [α, 1]]`. -/
def targetCovMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else α

theorem targetCovMatrix_def (α : ℝ) :
    targetCovMatrix α = Matrix.of fun i j ↦ if i = j then 1 else α := rfl

@[simp, grind =]
theorem targetCovMatrix_apply (α : ℝ) (i j : Fin 2) :
    targetCovMatrix α i j = if i = j then 1 else α := rfl

/-- The determinant of `targetCovMatrix α` is `1 - α ^ 2`. -/
@[simp, grind =]
theorem targetCovMatrix_det (α : ℝ) : (targetCovMatrix α).det = 1 - α ^ 2 := by
  rw [Matrix.det_fin_two]; simp [targetCovMatrix_apply]; ring

/-- `targetCovMatrix α` is Hermitian (symmetric). -/
theorem targetCovMatrix_isHermitian (α : ℝ) : (targetCovMatrix α).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `targetCovMatrix α` is positive semidefinite whenever `|α| ≤ 1`. -/
theorem targetCovMatrix_posSemidef {α : ℝ} (hα : |α| ≤ 1) : (targetCovMatrix α).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨targetCovMatrix_isHermitian α, fun x ↦ ?_⟩
  have hval : star x ⬝ᵥ (targetCovMatrix α).mulVec x =
      (x 0) ^ 2 + (x 1) ^ 2 + 2 * α * x 0 * x 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]; rcases abs_le.1 hα with ⟨_, _⟩
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

/-- `targetCovMatrix α` is positive definite whenever `|α| < 1`. -/
theorem targetCovMatrix_posDef {α : ℝ} (hα : |α| < 1) : (targetCovMatrix α).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨targetCovMatrix_isHermitian α, fun x hx ↦ ?_⟩
  have hval : star x ⬝ᵥ (targetCovMatrix α).mulVec x =
      (x 0) ^ 2 + (x 1) ^ 2 + 2 * α * x 0 * x 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]
  have hsq : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (by ext i; fin_cases i <;> assumption)
  have hbound : 2 * |α| * |x 0 * x 1| ≤ |α| * ((x 0) ^ 2 + (x 1) ^ 2) := by
    rw [abs_mul]; nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1), abs_nonneg α]
  have hab : |2 * α * x 0 * x 1| = 2 * |α| * |x 0 * x 1| := by
    rw [show 2 * α * x 0 * x 1 = (2 * α) * (x 0 * x 1) by ring, abs_mul, abs_mul,
      abs_of_pos two_pos]
  nlinarith [neg_le_abs (2 * α * x 0 * x 1)]

/-- Explicit formula for the inverse of `targetCovMatrix α`. When `|α| < 1`, the determinant
`1 - α ^ 2` is nonzero so this is the genuine two-sided inverse; when `|α| = 1`, both sides
vanish under Mathlib's totalized inverse. -/
theorem targetCovMatrix_inv (α : ℝ) :
    (targetCovMatrix α)⁻¹ =
      (1 - α ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -α := by
  rw [Matrix.inv_def, targetCovMatrix_det, Ring.inverse_eq_inv']
  congr 1; ext i j; rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-! #### Intermediary random vectors -/

/-- Critical-line observable
`V(t) = (log |ζ(1/2 + i(t + h))| / 𝔰, log |ζ(1/2 + i(t + h'))| / 𝔰)`. -/
def vecV (T h h' : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanPair
    (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h))‖ / stdDev T)
    (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h'))‖ / stdDev T)

theorem vecV_def (T h h' t : ℝ) :
    vecV T h h' t =
      euclideanPair
        (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h))‖ / stdDev T)
        (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h'))‖ / stdDev T) := rfl

/-- Off-axis observable `W(t) = (log |ζ(σ₀ + i(t + h))| / 𝔰, log |ζ(σ₀ + i(t + h'))| / 𝔰)`. -/
def vecW (K T h h' : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanPair
    (Real.log ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (t + h))‖ / stdDev T)
    (Real.log ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (t + h'))‖ / stdDev T)

theorem vecW_def (K T h h' t : ℝ) :
    vecW K T h h' t =
      euclideanPair
        (Real.log ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (t + h))‖ / stdDev T)
        (Real.log ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (t + h'))‖ / stdDev T) := rfl

/-- Mollifier observable
`X(t) = (log |M(σ₀ + i(t + h))⁻¹| / 𝔰, log |M(σ₀ + i(t + h'))⁻¹| / 𝔰)`. -/
def vecX (K K' T h h' : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanPair
    (Real.log ‖(mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h)))⁻¹‖ / stdDev T)
    (Real.log ‖(mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h')))⁻¹‖ / stdDev T)

theorem vecX_def (K K' T h h' t : ℝ) :
    vecX K K' T h h' t =
      euclideanPair
        (Real.log ‖(mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h)))⁻¹‖ / stdDev T)
        (Real.log ‖(mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h')))⁻¹‖ / stdDev T) :=
  rfl

/-- Prime-power sum observable
`Y(t) = (Re 𝒫_X(σ₀ + i(t + h)) / 𝔰, Re 𝒫_X(σ₀ + i(t + h')) / 𝔰)`. -/
def vecY (K K' T h h' : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanPair
    ((primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h))).re / stdDev T)
    ((primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h'))).re / stdDev T)

theorem vecY_def (K K' T h h' t : ℝ) :
    vecY K K' T h h' t =
      euclideanPair
        ((primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h))).re / stdDev T)
        ((primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h'))).re /
          stdDev T) := rfl

/-- Full prime-sum observable `(P_X(σ₀ + i(t + h)) / 𝔰, P_X(σ₀ + i(t + h')) / 𝔰)`. -/
def vecP (K K' T h h' : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanPair
    (primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h)) / stdDev T)
    (primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h')) / stdDev T)

theorem vecP_def (K K' T h h' t : ℝ) :
    vecP K K' T h h' t =
      euclideanPair
        (primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h)) / stdDev T)
        (primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h')) / stdDev T) := rfl

/-- Truncated prime-sum observable with adjusted normalization
`(P₁(σ₀ + i(t + h)) / 𝔰̃, P₁(σ₀ + i(t + h')) / 𝔰̃)`. -/
def vecP1 (K K' T h h' : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanPair
    (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h)) / tildeStdDev K' T)
    (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h')) / tildeStdDev K' T)

theorem vecP1_def (K K' T h h' t : ℝ) :
    vecP1 K K' T h h' t =
      euclideanPair
        (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h)) / tildeStdDev K' T)
        (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h')) / tildeStdDev K' T) := rfl

/-- Empirical covariance matrix of `vecP1` under the uniform probability measure on `(T, 2T]`. -/
def tildeCovMatrix (K K' T h h' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.covMatrix ((TauCeti.Probability.uniformMeasure T (2 * T)).map (vecP1 K K' T h h'))

theorem tildeCovMatrix_def (K K' T h h' : ℝ) :
    tildeCovMatrix K K' T h h' =
      TauCeti.covMatrix ((TauCeti.Probability.uniformMeasure T (2 * T)).map (vecP1 K K' T h h')) :=
  rfl

/-! #### Measurability, continuity, and covariance positivity -/

private lemma measurable_nat_cpow_neg_line (σ h : ℝ) (n : ℕ) :
    Measurable fun t : ℝ ↦ (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))) := by
  have harg : Measurable fun t : ℝ ↦ -((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) := by fun_prop
  by_cases hn : n = 0
  · subst hn
    have heq : (fun t : ℝ ↦ ((0 : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))))) =
        fun t : ℝ ↦ if -((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) = 0 then (1 : ℂ) else 0 := by
      funext t; rw [Nat.cast_zero]
      by_cases h0 : -((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) = 0
      · rw [h0, Complex.cpow_zero, ite_eq_left rfl]
      · rw [Complex.zero_cpow h0, ite_eq_right h0]
    rw [heq]
    exact measurable_const.ite (measurableSet_eq_fun harg measurable_const) measurable_const
  · exact (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.2 hn))).measurable

/-- `mollifier` along a vertical line is measurable. -/
theorem measurable_mollifier_line (K' T σ h : ℝ) :
    Measurable fun t : ℝ ↦ mollifier K' T ((σ : ℂ) + Complex.I * (t + h)) := by
  simp_rw [mollifier_def]
  exact Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (measurable_nat_cpow_neg_line σ h n)

/-- `primePowerSum` along a vertical line is measurable. -/
theorem measurable_primePowerSum_line (X σ h : ℝ) :
    Measurable fun t : ℝ ↦ primePowerSum X ((σ : ℂ) + Complex.I * (t + h)) := by
  simp_rw [primePowerSum_def]
  exact Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (measurable_nat_cpow_neg_line σ h n)

/-- `complexPrimeSum` along a vertical line is continuous. -/
theorem continuous_complexPrimeSum_line (A B σ h : ℝ) :
    Continuous fun t : ℝ ↦ complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + h)) := by
  simp_rw [complexPrimeSum_def]
  refine continuous_finsetSum _ fun p hp ↦ Continuous.const_cpow (by fun_prop) <|
    Or.inl (Nat.cast_ne_zero.2 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.ne_zero)

/-- `vecV` is measurable. -/
@[fun_prop]
theorem measurable_vecV (T h h' : ℝ) : Measurable (vecV T h h') := by
  change Measurable fun t : ℝ ↦ vecV T h h' t
  simp_rw [vecV_def]
  exact measurable_euclideanPair
    (((TauCeti.measurable_riemannZeta.comp (by fun_prop)).norm.log).div_const _)
    (((TauCeti.measurable_riemannZeta.comp (by fun_prop)).norm.log).div_const _)

/-- `vecW` is measurable. -/
@[fun_prop]
theorem measurable_vecW (K T h h' : ℝ) : Measurable (vecW K T h h') := by
  change Measurable fun t : ℝ ↦ vecW K T h h' t
  simp_rw [vecW_def]
  exact measurable_euclideanPair
    (((TauCeti.measurable_riemannZeta.comp (by fun_prop)).norm.log).div_const _)
    (((TauCeti.measurable_riemannZeta.comp (by fun_prop)).norm.log).div_const _)

/-- `vecX` is measurable. -/
@[fun_prop]
theorem measurable_vecX (K K' T h h' : ℝ) : Measurable (vecX K K' T h h') := by
  change Measurable fun t : ℝ ↦ vecX K K' T h h' t
  simp_rw [vecX_def]
  exact measurable_euclideanPair
    ((((measurable_mollifier_line K' T (sigmaZero K T) h).inv).norm.log).div_const _)
    ((((measurable_mollifier_line K' T (sigmaZero K T) h').inv).norm.log).div_const _)

/-- `vecY` is measurable. -/
@[fun_prop]
theorem measurable_vecY (K K' T h h' : ℝ) : Measurable (vecY K K' T h h') := by
  change Measurable fun t : ℝ ↦ vecY K K' T h h' t
  simp_rw [vecY_def]
  exact measurable_euclideanPair
    ((Complex.continuous_re.measurable.comp
      (measurable_primePowerSum_line (paramX K' T) (sigmaZero K T) h)).div_const _)
    ((Complex.continuous_re.measurable.comp
      (measurable_primePowerSum_line (paramX K' T) (sigmaZero K T) h')).div_const _)

/-- `vecP` is measurable. -/
@[fun_prop]
theorem measurable_vecP (K K' T h h' : ℝ) : Measurable (vecP K K' T h h') := by
  change Measurable fun t : ℝ ↦ vecP K K' T h h' t
  simp_rw [vecP_def, primeSum_def]
  exact measurable_euclideanPair
    ((Complex.continuous_re.comp
      (continuous_complexPrimeSum_line 0 (paramX K' T) (sigmaZero K T) h)).measurable.div_const _)
    ((Complex.continuous_re.comp
      (continuous_complexPrimeSum_line 0 (paramX K' T) (sigmaZero K T) h')).measurable.div_const _)

/-- `vecP1` is continuous. -/
theorem continuous_vecP1 (K K' T h h' : ℝ) : Continuous (vecP1 K K' T h h') := by
  have h0 : Continuous fun t : ℝ ↦
      primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h)) / tildeStdDev K' T := by
    simp_rw [primeSum1_def]
    exact (Complex.continuous_re.comp
      (continuous_complexPrimeSum_line 0 (paramY K' T) (sigmaZero K T) h)).div_const _
  have h1 : Continuous fun t : ℝ ↦
      primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h')) / tildeStdDev K' T := by
    simp_rw [primeSum1_def]
    exact (Complex.continuous_re.comp
      (continuous_complexPrimeSum_line 0 (paramY K' T) (sigmaZero K T) h')).div_const _
  have heq : vecP1 K K' T h h' =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘ fun (t : ℝ) (i : Fin 2) ↦
        Fin.cases
          (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) /
            tildeStdDev K' T)
          (fun _ ↦ primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h' : ℂ))) /
            tildeStdDev K' T) i := by
    funext t; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> assumption)

/-- `vecP1` is measurable. -/
@[fun_prop]
theorem measurable_vecP1 (K K' T h h' : ℝ) : Measurable (vecP1 K K' T h h') :=
  (continuous_vecP1 K K' T h h').measurable

/-- The empirical covariance matrix `tildeCovMatrix K K' T h h'` is positive semidefinite for all
parameters. -/
theorem tildeCovMatrix_posSemidef (K K' T h h' : ℝ) :
    (tildeCovMatrix K K' T h h').PosSemidef := by
  rw [tildeCovMatrix_def]
  set μ : Measure ℝ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hcont := continuous_vecP1 K K' T h h'
  have : IsFiniteMeasure (μ.map (vecP1 K K' T h h')) := Measure.isFiniteMeasure_map μ _
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hcont.norm).bddAbove
  have hmem : MemLp (vecP1 K K' T h h') 2 μ :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun t ht ↦
        hC ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩)
  exact TauCeti.posSemidef_covMatrix (μ.map (vecP1 K K' T h h'))
    ((memLp_map_measure_iff aestronglyMeasurable_id hcont.measurable.aemeasurable).2 hmem)

/-! #### Asymptotic parameter helpers and mollifier-size bounds -/

/-- Eventually as `T → ∞`, `log log log T > 0`. -/
theorem eventually_log_log_log_pos :
    ∀ᶠ T : ℝ in atTop, 0 < Real.log (Real.log (Real.log T)) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_gt_atTop 0

/-- Exact formula for `log (paramY K' T)` when `0 < T`. -/
theorem log_paramY {K' T : ℝ} (hT : 0 < T) :
    Real.log (paramY K' T) = Real.log T / (K' * Real.log (Real.log T)) := by
  rw [paramY_def, Real.log_rpow hT, one_div_mul_eq_div]

/-- Exact formula for `log (paramX K' T)` when `0 < T`. -/
theorem log_paramX {K' T : ℝ} (hT : 0 < T) :
    Real.log (paramX K' T) = Real.log T / (K' * Real.log (Real.log (Real.log T))) := by
  rw [paramX_def, Real.log_rpow hT, one_div_mul_eq_div]

/-- Eventually as `T → ∞`, for `K > 0`, `σ₀ ∈ (1/2, 1)`. -/
theorem eventually_sigmaZero_mem {K : ℝ} (hK : 0 < K) :
    ∀ᶠ T : ℝ in atTop, 1 / 2 < sigmaZero K T ∧ sigmaZero K T < 1 := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hloglog : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop := hlog.comp hlog
  have hpow2 : Tendsto (fun u : ℝ ↦ Real.log u ^ 2 / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hpow1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hquot : Tendsto (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.log T)
      atTop (𝓝 0) := by
    have hmul := (hpow2.comp hloglog).mul (hpow1.comp hlog)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hloglog.eventually_gt_atTop 0] with T hT
    change (Real.log (Real.log (Real.log T)) ^ 2 / Real.log (Real.log T)) *
        (Real.log (Real.log T) / Real.log T) = _
    field_simp [hT.ne']
  have hWdiv : Tendsto (fun T : ℝ ↦ paramW K T / Real.log T) atTop (𝓝 0) := by
    have h1 := hquot.const_mul K; rw [mul_zero] at h1
    exact h1.congr fun T ↦ by rw [paramW_def]; ring
  filter_upwards [eventually_log_log_log_pos, hlog.eventually_gt_atTop 0,
    hWdiv.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with T hlll hlogT hsmall
  rw [sigmaZero_def]
  have hWpos : 0 < paramW K T := by rw [paramW_def]; positivity
  exact ⟨by linarith [div_pos hWpos hlogT], by linarith⟩

/-- Eventually as `T → ∞`, for `K' > 0`, `2 ≤ paramY K' T ≤ paramX K' T`. -/
theorem eventually_two_le_paramY_le_paramX {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop, 2 ≤ paramY K' T ∧ paramY K' T ≤ paramX K' T := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hloglog : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop := hlog.comp hlog
  have hdiv : Tendsto (fun T : ℝ ↦ Real.log T / Real.log (Real.log T)) atTop atTop := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Tendsto (fun u : ℝ ↦ (Real.log u / u)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2
        ⟨h0, (eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
          div_pos (Real.log_pos hu) (zero_lt_one.trans hu)⟩
    exact (hinv.comp hlog).congr fun T ↦ by simp [inv_div]
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_log_log_pos,
    hloglog.eventually_gt_atTop 1,
    hdiv.eventually_gt_atTop (K' * Real.log 2)] with T hT1 hlll hll1 hbig
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hllpos : 0 < Real.log (Real.log T) := zero_lt_one.trans hll1
  have hYpos : 0 < paramY K' T := by rw [paramY_def]; exact Real.rpow_pos_of_pos hTpos _
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_log two_pos, ← Real.exp_log hYpos, Real.exp_le_exp, log_paramY hTpos,
      le_div_iff₀ (mul_pos hK' hllpos)]
    nlinarith [(lt_div_iff₀ hllpos).1 hbig]
  · rw [paramY_def, paramX_def]
    refine Real.rpow_le_rpow_of_exponent_le hT1.le
      (one_div_le_one_div_of_le (mul_pos hK' hlll) ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hllpos]) hK'.le

/-- Eventually as `T → ∞`, the Selberg standard deviation `stdDev T` is strictly positive. -/
theorem eventually_stdDev_pos : ∀ᶠ T : ℝ in atTop, 0 < stdDev T := by
  have hloglog : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hloglog.eventually_gt_atTop 0] with T hT
  rw [stdDev_def]; exact Real.sqrt_pos.2 (by positivity)

/-- Eventually as `T → ∞`, for `K' > 0`, `tildeStdDev K' T` is strictly positive. -/
theorem eventually_tildeStdDev_pos {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop, 0 < tildeStdDev K' T := by
  filter_upwards [eventually_two_le_paramY_le_paramX hK'] with T ⟨h2Y, _⟩
  rw [tildeStdDev_def]
  refine Real.sqrt_pos.2 (mul_pos (by norm_num) ?_)
  have hmem : 2 ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (Nat.le_floor h2Y), Nat.prime_two⟩
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))
    (Finset.single_le_sum (f := fun p : ℕ ↦ (1 : ℝ) / p) (fun _ _ ↦ by positivity) hmem)

private lemma nat_le_rpow_of_squarefree_primeFactors {n : ℕ} {B E : ℝ}
    (hsq : Squarefree n) (hB : 1 ≤ B) (hle : ∀ p ∈ n.primeFactors, p ≤ ⌊B⌋₊)
    (hcard : (n.primeFactors.card : ℝ) ≤ E) : (n : ℝ) ≤ B ^ E := by
  calc (n : ℝ) = ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.prod_primeFactors_of_squarefree hsq]
    _ = ∏ p ∈ n.primeFactors, (p : ℝ) := Nat.cast_prod _ _
    _ ≤ ∏ _p ∈ n.primeFactors, B :=
        Finset.prod_le_prod₀ (fun p _ ↦ Nat.cast_nonneg p) fun p hp ↦
          (Nat.le_floor_iff (zero_le_one.trans hB)).1 (hle p hp)
    _ = B ^ (n.primeFactors.card : ℝ) := by rw [Finset.prod_const, Real.rpow_natCast]
    _ ≤ B ^ E := Real.rpow_le_rpow_of_exponent_le hB hcard

/-- Every element `n ∈ mollifierSupport1 K' T` satisfies `(n : ℝ) ≤ T ^ (100 / K')` once
`T ≥ 1`, `K' > 0`, and `log log T > 0`. -/
theorem le_rpow_of_mem_mollifierSupport1 {K' T : ℝ} (hK' : 0 < K') (hT : 1 ≤ T)
    (hll : 0 < Real.log (Real.log T)) {n : ℕ} (hn : n ∈ mollifierSupport1 K' T) :
    (n : ℝ) ≤ T ^ (100 / K') := by
  rcases mem_mollifierSupport1_iff.1 hn with ⟨hsq, hle, hcard⟩
  have hY : 1 ≤ paramY K' T := by rw [paramY_def]; exact Real.one_le_rpow hT (by positivity)
  refine (nat_le_rpow_of_squarefree_primeFactors hsq hY hle hcard).trans_eq ?_
  rw [paramY_def, ← Real.rpow_mul (zero_le_one.trans hT)]
  congr 1; field_simp [hK'.ne', hll.ne']

/-- Every element `n ∈ mollifierSupport2 K' T` satisfies `(n : ℝ) ≤ T ^ (100 / K')` once
`T ≥ 1`, `K' > 0`, and `log log log T > 0`. -/
theorem le_rpow_of_mem_mollifierSupport2 {K' T : ℝ} (hK' : 0 < K') (hT : 1 ≤ T)
    (hlll : 0 < Real.log (Real.log (Real.log T))) {n : ℕ} (hn : n ∈ mollifierSupport2 K' T) :
    (n : ℝ) ≤ T ^ (100 / K') := by
  rcases mem_mollifierSupport2_iff.1 hn with ⟨hsq, hrange, hcard⟩
  have hX : 1 ≤ paramX K' T := by rw [paramX_def]; exact Real.one_le_rpow hT (by positivity)
  refine (nat_le_rpow_of_squarefree_primeFactors hsq hX (fun p hp ↦ (hrange p hp).1) hcard).trans_eq
    ?_
  rw [paramX_def, ← Real.rpow_mul (zero_le_one.trans hT)]
  congr 1; field_simp [hK'.ne', hlll.ne']

/-- Every element `n ∈ mollifierSupport K' T` satisfies `(n : ℝ) ≤ T ^ (200 / K')` once
`T ≥ 1`, `K' > 0`, `log log T > 0`, and `log log log T > 0`. -/
theorem le_rpow_of_mem_mollifierSupport {K' T : ℝ} (hK' : 0 < K') (hT : 1 ≤ T)
    (hll : 0 < Real.log (Real.log T)) (hlll : 0 < Real.log (Real.log (Real.log T)))
    {n : ℕ} (hn : n ∈ mollifierSupport K' T) :
    (n : ℝ) ≤ T ^ (200 / K') := by
  rcases mem_mollifierSupport_iff.1 hn with ⟨a, ha, b, hb, rfl⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  calc ((a * b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := Nat.cast_mul a b
    _ ≤ T ^ (100 / K') * T ^ (100 / K') :=
        mul_le_mul (le_rpow_of_mem_mollifierSupport1 hK' hT hll ha)
          (le_rpow_of_mem_mollifierSupport2 hK' hT hlll hb) (Nat.cast_nonneg b)
          (Real.rpow_nonneg hTpos.le _)
    _ = T ^ (100 / K' + 100 / K') := (Real.rpow_add hTpos _ _).symm
    _ = T ^ (200 / K') := by congr 1; ring

end

end SelbergCLT

end Papers.arxiv_2212_01411
