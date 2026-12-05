module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Jerry Lin, Raul Astudillo, Peter I.
   Frazier, Eytan Bakshy, "Preference Exploration for Efficient Bayesian Optimization with
   Multiple Outcomes", arXiv:2203.11382 (v1), https://arxiv.org/abs/2203.11382. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11382.Defs
public import Papers.arxiv_2203_11382.GaussianEUBO
public import Papers.arxiv_2203_11382.ProbitRegret
public import Papers.arxiv_2203_11382.OptimalPE
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.Distributions.Kumaraswamy.Basic

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Single-Sample Approximation EUBO-ζ, Monte Carlo Acquisitions, and Benchmark Utilities

This module formalizes the single-sample lookahead approximation `EUBO-ζ`, the Monte Carlo
acquisition functions `qNEIUU` and `MC-BALD`, the synthetic benchmark utility functions, and a
non-degenerate 2D Gaussian-process non-vacuity witness for Lin, Astudillo, Frazier, and Bakshy
(`arXiv:2203.11382v1`):
- reparameterized sample path `reparamSamplePath` (`ζ_n(x; z) = μ_n^f(x) + C_n^f(x) z`) and
  single-sample lookahead `singleSampleLookahead` (`W(y₁, y₂; z)`),
- monotonicity bound `max_observed_le_sup_reparam` showing that the supremum over `ζ_n(·; z)`
  dominates the maximum utility over observed designs,
- optimality and probit-regret corollaries `euboZeta_optimal_noiseless` and
  `euboZeta_regret_probit` for `EUBO-ζ` over `𝒴_zeta = ζ_n(𝒳; z)`,
- expected improvement under utility uncertainty `qNEIUU` (`Alg. 1`) and Monte Carlo BALD
  `mcBALD` (`Alg. 2`, using `Real.binEntropy`),
- benchmark utility functions (`piecewiseLinearUtility`, `linearUtility`,
  `kumaraswamyProdUtility` via `TauCeti.Probability.kumaraswamyMeasure`, `negL1Utility`, and
  `expSigmoidUtility` via `Real.sigmoid`),
- concrete non-degenerate 2D Gaussian-process witness `exists_nondegenerate_bope_witness`
  jointly satisfying Theorems 1 and 2.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_11382.reparamSamplePath`: reparameterized outcome sample path `ζ_n(x; z)`.
- `Papers.arxiv_2203_11382.singleSampleLookahead`: single-sample lookahead `W(y₁, y₂; z)`.
- `Papers.arxiv_2203_11382.max_observed_le_sup_reparam`: observed utility dominance by `ζ_n`.
- `Papers.arxiv_2203_11382.euboZeta_optimal_noiseless`: noiseless optimality of `EUBO-ζ`.
- `Papers.arxiv_2203_11382.euboZeta_regret_probit`: noisy probit regret bound for `EUBO-ζ`.
- `Papers.arxiv_2203_11382.qNEIUU`: parallel noisy expected improvement under utility uncertainty.
- `Papers.arxiv_2203_11382.mcQNEIUU`: sample-average approximation of `qNEIUU`.
- `Papers.arxiv_2203_11382.binaryEntropy`: binary Shannon entropy `H_b(p)`.
- `Papers.arxiv_2203_11382.mcBALD`: Monte Carlo Bayesian active learning by disagreement.
- `Papers.arxiv_2203_11382.piecewiseLinearUtility`: piecewise linear multi-attribute utility.
- `Papers.arxiv_2203_11382.linearUtility`: linear multi-attribute utility.
- `Papers.arxiv_2203_11382.kumaraswamyCDF`: Kumaraswamy distribution CDF.
- `Papers.arxiv_2203_11382.kumaraswamyProdUtility`: product of Kumaraswamy CDFs utility.
- `Papers.arxiv_2203_11382.negL1Utility`: negative `L¹` distance from a Pareto-optimal outcome.
- `Papers.arxiv_2203_11382.exists_nondegenerate_bope_witness`: non-degenerate 2D GP witness.

## Source correspondence

- `paper.tex` Section 3.3: `qNEIUU` acquisition function.
- `paper.tex` Section 4.3: single-sample approximation `W(y₁, y₂; Z̃)`
  and `EUBO-ζ`.
- `sm.tex` Section 1: Monte Carlo `qNEIUU` and `MC-BALD`.
- `sm.tex` Section 4.2: benchmark utility functions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11382

open MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

section SingleSampleEUBOZeta

/-- Reparameterized posterior sample path `ζ_n(x; z) = μ_n^f(x) + C_n^f(x) z` of the multi-output
surrogate model `f` (`paper.tex`, Section 4.3). -/
noncomputable def reparamSamplePath {X : Type*} {k : ℕ}
    (μf : X → EuclideanSpace ℝ (Fin k)) (Cf : X → Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : X) : EuclideanSpace ℝ (Fin k) :=
  μf x + (EuclideanSpace.equiv (Fin k) ℝ).symm (Matrix.mulVec (Cf x) z.ofLp)

theorem reparamSamplePath_def {X : Type*} {k : ℕ}
    (μf : X → EuclideanSpace ℝ (Fin k)) (Cf : X → Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : X) :
    reparamSamplePath μf Cf z x =
      μf x + (EuclideanSpace.equiv (Fin k) ℝ).symm (Matrix.mulVec (Cf x) z.ofLp) := by
  unfold reparamSamplePath
  rfl

@[simp]
theorem reparamSamplePath_ofLp {X : Type*} {k : ℕ}
    (μf : X → EuclideanSpace ℝ (Fin k)) (Cf : X → Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : X) :
    (reparamSamplePath μf Cf z x).ofLp = (μf x).ofLp + Matrix.mulVec (Cf x) z.ofLp := by
  rw [reparamSamplePath_def]
  rfl

/-- Single-sample lookahead approximation `W(y₁, y₂; z)` over the image of the reparameterized
sample path `ζ_n(·; z)` (`paper.tex`, Section 4.3). -/
noncomputable def singleSampleLookahead {Ω X : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (g : EuclideanSpace ℝ (Fin k) → Ω → ℝ) (lam : ℝ)
    (μf : X → EuclideanSpace ℝ (Fin k)) (Cf : X → Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (y₁ y₂ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  lookaheadValue P g lam (Set.range (reparamSamplePath μf Cf z)) y₁ y₂

theorem singleSampleLookahead_def {Ω X : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (g : EuclideanSpace ℝ (Fin k) → Ω → ℝ) (lam : ℝ)
    (μf : X → EuclideanSpace ℝ (Fin k)) (Cf : X → Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (y₁ y₂ : EuclideanSpace ℝ (Fin k)) :
    singleSampleLookahead P g lam μf Cf z y₁ y₂ =
      lookaheadValue P g lam (Set.range (reparamSamplePath μf Cf z)) y₁ y₂ := by
  unfold singleSampleLookahead
  rfl

/-- Since `ζ_n(x_i; z) = f(x_i)` at noiselessly evaluated designs `x_i`, the utility `h(f(x_i))`
at each observed outcome is bounded above by `sup_{x ∈ X} h(ζ_n(x; z))`
(`paper.tex`, Section 4.3). -/
theorem max_observed_le_sup_reparam {X : Type*} {k n : ℕ}
    {μf : X → EuclideanSpace ℝ (Fin k)} {Cf : X → Matrix (Fin k) (Fin k) ℝ}
    {z : EuclideanSpace ℝ (Fin k)} {xObs : Fin n → X}
    {fObs : Fin n → EuclideanSpace ℝ (Fin k)}
    (hobs : ∀ i : Fin n, reparamSamplePath μf Cf z (xObs i) = fObs i)
    {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hbdd : BddAbove (Set.range (fun x ↦ h (reparamSamplePath μf Cf z x))))
    (i : Fin n) :
    h (fObs i) ≤ sSup (Set.range (fun x ↦ h (reparamSamplePath μf Cf z x))) := by
  rw [← hobs i]
  exact le_csSup hbdd (mem_range_self (xObs i))

/-- Simplification of the two-stage maximum in `W(y₁, y₂; z)`:
`max {max_{i = 1..n} h(f(x_i)), sup_{x ∈ X} h(ζ_n(x; z))} = sup_{x ∈ X} h(ζ_n(x; z))`
(`paper.tex`, Section 4.3). -/
theorem sup_observed_max_sup_reparam_eq {X : Type*} {k n : ℕ} [NeZero n]
    {μf : X → EuclideanSpace ℝ (Fin k)} {Cf : X → Matrix (Fin k) (Fin k) ℝ}
    {z : EuclideanSpace ℝ (Fin k)} {xObs : Fin n → X}
    {fObs : Fin n → EuclideanSpace ℝ (Fin k)}
    (hobs : ∀ i : Fin n, reparamSamplePath μf Cf z (xObs i) = fObs i)
    {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hbdd : BddAbove (Set.range (fun x ↦ h (reparamSamplePath μf Cf z x)))) :
    max (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ h (fObs i))
        (sSup (Set.range (fun x ↦ h (reparamSamplePath μf Cf z x)))) =
      sSup (Set.range (fun x ↦ h (reparamSamplePath μf Cf z x))) := by
  refine max_eq_right ?_
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  exact max_observed_le_sup_reparam hobs hbdd i

/-- Noiseless one-step optimality of `EUBO-ζ` (`paper.tex`, Section 4.3): over the compact
nonempty image `𝒴_zeta = ζ_n(𝒳; z)`, the maximizer set of `EUBO_0` is nonempty and contained in
the global maximizer set of the single-sample lookahead value `V_0(·, ·; 𝒴_zeta)`. -/
theorem euboZeta_optimal_noiseless {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {k : ℕ} {P : Measure Ω} {g : EuclideanSpace ℝ (Fin k) → Ω → ℝ}
    {μf : X → EuclideanSpace ℝ (Fin k)} {Cf : X → Matrix (Fin k) (Fin k) ℝ}
    {z : EuclideanSpace ℝ (Fin k)} {𝒳 : Set X}
    (h𝒳 : IsCompact 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    (hζ_cont : Continuous (reparamSamplePath μf Cf z))
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P)
    (hμ : Continuous fun y ↦ ∫ ω, g y ω ∂P)
    (hK : Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      cov[g p.1, g p.2; P]) :
    let 𝒴_zeta := (reparamSamplePath μf Cf z) '' 𝒳
    (argmaxSet (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      eubo P g 0 p.1 p.2) (𝒴_zeta ×ˢ 𝒴_zeta)).Nonempty ∧
    argmaxSet (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      eubo P g 0 p.1 p.2) (𝒴_zeta ×ˢ 𝒴_zeta) ⊆
      argmaxSet (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        valueOfInfo P g 0 𝒴_zeta p.1 p.2) Set.univ :=
  theorem_1_euclidean (h𝒳.image hζ_cont) (h𝒳_ne.image _) hg_meas hGP hμ hK

/-- Probit-noise regret guarantee for `EUBO-ζ` (`paper.tex`, Section 4.3): for `λ > 0`, any
noiseless maximizer `(y₁^*, y₂^*)` of `EUBO_0` on `𝒴_zeta ×ˢ 𝒴_zeta` achieves one-step value of
information `V_λ` within `λ C` of the noiseless optimum on `𝒴_zeta ×ˢ 𝒴_zeta`. -/
theorem euboZeta_regret_probit {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {k : ℕ} {P : Measure Ω} {g : EuclideanSpace ℝ (Fin k) → Ω → ℝ}
    {μf : X → EuclideanSpace ℝ (Fin k)} {Cf : X → Matrix (Fin k) (Fin k) ℝ}
    {z : EuclideanSpace ℝ (Fin k)} {𝒳 : Set X}
    (h𝒳 : IsCompact 𝒳)
    {lam : ℝ} (hlam : 0 < lam)
    (hζ_cont : Continuous (reparamSamplePath μf Cf z))
    {y₁_star y₂_star : EuclideanSpace ℝ (Fin k)}
    (hstar : (y₁_star, y₂_star) ∈ argmaxSet (fun p : EuclideanSpace ℝ (Fin k) ×
      EuclideanSpace ℝ (Fin k) ↦ eubo P g 0 p.1 p.2)
        (((reparamSamplePath μf Cf z) '' 𝒳) ×ˢ ((reparamSamplePath μf Cf z) '' 𝒳)))
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P)
    (hμ : Continuous fun y ↦ ∫ ω, g y ω ∂P)
    (hK : Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      cov[g p.1, g p.2; P]) :
    let 𝒴_zeta := (reparamSamplePath μf Cf z) '' 𝒳
    (∀ y₁ ∈ 𝒴_zeta, ∀ y₂ ∈ 𝒴_zeta,
      valueOfInfo P g 0 𝒴_zeta y₁ y₂ - lam * probitNoiseConstant ≤
        valueOfInfo P g lam 𝒴_zeta y₁_star y₂_star) ∧
    ((𝒴_zeta ×ˢ 𝒴_zeta).Nonempty →
      sSup ((fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        valueOfInfo P g 0 𝒴_zeta p.1 p.2) '' (𝒴_zeta ×ˢ 𝒴_zeta)) -
        lam * probitNoiseConstant ≤ valueOfInfo P g lam 𝒴_zeta y₁_star y₂_star) := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  exact theorem_2_euclidean (h𝒳.image hζ_cont) hlam hstar
    (fun y _ ↦ (hGP.hasGaussianLaw_eval y).integrable) hμ.continuousOn
    (fun y₁ _ y₂ _ b ↦
      (continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ hK lam y₁ y₂
        b).continuousOn)
    (fun y₁ _ y₂ _ b ↦
      (continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ hK 0 y₁ y₂
        b).continuousOn)

end SingleSampleEUBOZeta

section AcquisitionFunctions

/-- Parallel noisy expected improvement under utility uncertainty `qNEIUU(x_{1:q})`
(`paper.tex`, Section 3.3). -/
noncomputable def qNEIUU {Ω X Y : Type*} [MeasurableSpace Ω] {q n : ℕ}
    [NeZero q] [NeZero n]
    (P : Measure Ω) (f : X → Ω → Y) (g : Y → Ω → ℝ)
    (xBatch : Fin q → X) (xObs : Fin n → X) : ℝ :=
  ∫ ω, max ((Finset.univ.sup' Finset.univ_nonempty fun i : Fin q ↦ g (f (xBatch i) ω) ω) -
    (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ g (f (xObs j) ω) ω)) 0 ∂P

theorem qNEIUU_def {Ω X Y : Type*} [MeasurableSpace Ω] {q n : ℕ}
    [NeZero q] [NeZero n]
    (P : Measure Ω) (f : X → Ω → Y) (g : Y → Ω → ℝ)
    (xBatch : Fin q → X) (xObs : Fin n → X) :
    qNEIUU P f g xBatch xObs =
      ∫ ω, max ((Finset.univ.sup' Finset.univ_nonempty fun i : Fin q ↦ g (f (xBatch i) ω) ω) -
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ g (f (xObs j) ω) ω)) 0 ∂P := by
  unfold qNEIUU
  rfl

/-- Nonnegativity of `qNEIUU`. -/
theorem qNEIUU_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] {q n : ℕ}
    [NeZero q] [NeZero n]
    (P : Measure Ω) (f : X → Ω → Y) (g : Y → Ω → ℝ)
    (xBatch : Fin q → X) (xObs : Fin n → X) :
    0 ≤ qNEIUU P f g xBatch xObs := by
  rw [qNEIUU_def]
  exact integral_nonneg fun _ ↦ le_max_right _ _

/-- Sample-average approximation of `qNEIUU` (`sm.tex`, Algorithm `\ref{alg:eiuu}`). -/
noncomputable def mcQNEIUU {nG nF q n : ℕ} [NeZero q] [NeZero n]
    (uSamples : Fin nG → Fin nF → Fin q → ℝ)
    (uObsSamples : Fin nG → Fin nF → Fin n → ℝ) : ℝ :=
  ((nG * nF : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin nG, ∑ j : Fin nF,
      max ((Finset.univ.sup' Finset.univ_nonempty fun l : Fin q ↦ uSamples i j l) -
        (Finset.univ.sup' Finset.univ_nonempty fun l : Fin n ↦ uObsSamples i j l)) 0

theorem mcQNEIUU_def {nG nF q n : ℕ} [NeZero q] [NeZero n]
    (uSamples : Fin nG → Fin nF → Fin q → ℝ)
    (uObsSamples : Fin nG → Fin nF → Fin n → ℝ) :
    mcQNEIUU uSamples uObsSamples =
      ((nG * nF : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin nG, ∑ j : Fin nF,
          max ((Finset.univ.sup' Finset.univ_nonempty fun l : Fin q ↦ uSamples i j l) -
            (Finset.univ.sup' Finset.univ_nonempty fun l : Fin n ↦ uObsSamples i j l)) 0 := by
  unfold mcQNEIUU
  rfl

/-- Nonnegativity of the Monte Carlo `qNEIUU` estimator. -/
theorem mcQNEIUU_nonneg {nG nF q n : ℕ} [NeZero q] [NeZero n]
    (uSamples : Fin nG → Fin nF → Fin q → ℝ)
    (uObsSamples : Fin nG → Fin nF → Fin n → ℝ) :
    0 ≤ mcQNEIUU uSamples uObsSamples := by
  rw [mcQNEIUU_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Monte Carlo Bayesian Active Learning by Disagreement (`MC-BALD`) acquisition function
(`sm.tex`, Algorithm `\ref{alg:bald}`), using Mathlib's `Real.binEntropy`. -/
noncomputable def mcBALD {nMC : ℕ} (μ σSq : ℝ) (samples : Fin nMC → ℝ) : ℝ :=
  Real.binEntropy (cdf (gaussianReal 0 1) (μ / Real.sqrt (σSq + 1))) -
    (nMC : ℝ)⁻¹ * ∑ i : Fin nMC, Real.binEntropy (cdf (gaussianReal 0 1) (samples i))

theorem mcBALD_def {nMC : ℕ} (μ σSq : ℝ) (samples : Fin nMC → ℝ) :
    mcBALD μ σSq samples =
      Real.binEntropy (cdf (gaussianReal 0 1) (μ / Real.sqrt (σSq + 1))) -
        (nMC : ℝ)⁻¹ * ∑ i : Fin nMC, Real.binEntropy (cdf (gaussianReal 0 1) (samples i)) := by
  unfold mcBALD
  rfl

end AcquisitionFunctions

section BenchmarkUtilities

/-- Piecewise linear multi-attribute utility function (`sm.tex`, Section 4.2.1):
`g(y; β₁, β₂, t) = ∑_{i=1}^k h_i(y_i)` with slope `β₁,ᵢ` below `t_i` and `β₂,ᵢ` above `t_i`. -/
noncomputable def piecewiseLinearUtility {k : ℕ} (β₁ β₂ t y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, if y i < t i then β₁ i * y i + (β₂ i - β₁ i) * t i else β₂ i * y i

theorem piecewiseLinearUtility_def {k : ℕ} (β₁ β₂ t y : Fin k → ℝ) :
    piecewiseLinearUtility β₁ β₂ t y =
      ∑ i : Fin k, if y i < t i then β₁ i * y i + (β₂ i - β₁ i) * t i else β₂ i * y i := by
  unfold piecewiseLinearUtility
  rfl

/-- Continuity of `piecewiseLinearUtility` in the outcome vector `y`. -/
theorem continuous_piecewiseLinearUtility {k : ℕ} (β₁ β₂ t : Fin k → ℝ) :
    Continuous (piecewiseLinearUtility β₁ β₂ t) := by
  have heq : piecewiseLinearUtility β₁ β₂ t =
      fun y : Fin k → ℝ ↦ ∑ i : Fin k,
        (β₂ i * y i + (β₁ i - β₂ i) * min (y i - t i) 0) := by
    ext y
    rw [piecewiseLinearUtility_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : y i < t i
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), min_eq_left (by linarith)]
      ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), min_eq_right (by linarith)]
      ring
  rw [heq]
  fun_prop

/-- Linear multi-attribute utility function `g(y; β) = βᵀ y` (`sm.tex`, Section 4.2.2). -/
def linearUtility {k : ℕ} (β y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, β i * y i

theorem linearUtility_def {k : ℕ} (β y : Fin k → ℝ) :
    linearUtility β y = ∑ i : Fin k, β i * y i := by
  unfold linearUtility
  rfl

/-- Continuity of `linearUtility` in the outcome vector `y`. -/
theorem continuous_linearUtility {k : ℕ} (β : Fin k → ℝ) :
    Continuous (linearUtility β) := by
  have heq : linearUtility β = fun y : Fin k → ℝ ↦ ∑ i : Fin k, β i * y i := by
    ext y
    exact linearUtility_def β y
  rw [heq]
  fun_prop

/-- Product of Kumaraswamy distribution CDFs utility function
`g(y; a, b) = ∏_{i=1}^k F_i(y_i)` (`sm.tex`, Section 4.2.3), expressed via
`ProbabilityTheory.cdf (TauCeti.Probability.kumaraswamyMeasure (a i) (b i))`. -/
noncomputable def kumaraswamyProdUtility {k : ℕ} (a b y : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, cdf (TauCeti.Probability.kumaraswamyMeasure (a i) (b i)) (y i)

theorem kumaraswamyProdUtility_def {k : ℕ} (a b y : Fin k → ℝ) :
    kumaraswamyProdUtility a b y =
      ∏ i : Fin k, cdf (TauCeti.Probability.kumaraswamyMeasure (a i) (b i)) (y i) := by
  unfold kumaraswamyProdUtility
  rfl

/-- Bounds `0 ≤ kumaraswamyProdUtility a b y ≤ 1` for arbitrary shape vectors `a, b`. -/
theorem kumaraswamyProdUtility_mem_Icc {k : ℕ} (a b y : Fin k → ℝ) :
    kumaraswamyProdUtility a b y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [kumaraswamyProdUtility_def, Set.mem_Icc]
  exact Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ h₁ h₂ ↦ by constructor <;> nlinarith)
    ⟨zero_le_one, le_rfl⟩
    fun i _ ↦ ⟨cdf_nonneg (TauCeti.Probability.kumaraswamyMeasure (a i) (b i)) (y i),
      cdf_le_one (TauCeti.Probability.kumaraswamyMeasure (a i) (b i)) (y i)⟩

/-- Continuity of `kumaraswamyProdUtility` for positive shape parameters `a, b > 0`. -/
theorem continuous_kumaraswamyProdUtility {k : ℕ} {a b : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Continuous (kumaraswamyProdUtility a b) := by
  have heq : kumaraswamyProdUtility a b =
      fun y : Fin k → ℝ ↦
        ∏ i : Fin k, cdf (TauCeti.Probability.kumaraswamyMeasure (a i) (b i)) (y i) := by
    ext y
    exact kumaraswamyProdUtility_def a b y
  rw [heq]
  have hprod : Continuous (∏ i : Fin k, fun y : Fin k → ℝ ↦
      cdf (TauCeti.Probability.kumaraswamyMeasure (a i) (b i)) (y i)) :=
    Finset.prod_induction _ (fun f : (Fin k → ℝ) → ℝ ↦ Continuous f)
      (fun _ _ hf hg ↦ hf.mul hg) continuous_const fun i _ ↦
        (TauCeti.Probability.continuous_cdf_kumaraswamyMeasure (ha i) (hb i)).comp
          (continuous_apply i)
  convert hprod using 1
  ext y
  simp

/-- Negative `L¹` distance utility `g(y; y^PO) = -∑_{i=1}^k |y_i - y^PO_i|` from a
Pareto-optimal outcome `y^PO` (`sm.tex`, Section 4.2.4). -/
def negL1Utility {k : ℕ} (yPO y : Fin k → ℝ) : ℝ :=
  -∑ i : Fin k, |y i - yPO i|

theorem negL1Utility_def {k : ℕ} (yPO y : Fin k → ℝ) :
    negL1Utility yPO y = -∑ i : Fin k, |y i - yPO i| := by
  unfold negL1Utility
  rfl

theorem negL1Utility_nonpos {k : ℕ} (yPO y : Fin k → ℝ) :
    negL1Utility yPO y ≤ 0 := by
  rw [negL1Utility_def]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
theorem negL1Utility_self {k : ℕ} (yPO : Fin k → ℝ) :
    negL1Utility yPO yPO = 0 := by
  rw [negL1Utility_def]
  simp

/-- Continuity of `negL1Utility` in the outcome vector `y`. -/
theorem continuous_negL1Utility {k : ℕ} (yPO : Fin k → ℝ) :
    Continuous (negL1Utility yPO) := by
  have heq : negL1Utility yPO = fun y : Fin k → ℝ ↦ -∑ i : Fin k, |y i - yPO i| := by
    ext y
    exact negL1Utility_def yPO y
  rw [heq]
  fun_prop

/-- Exponential objective sum with sigmoid constraint penalties for the 8-outcome OSY benchmark
`g(y) = (exp y₀ + exp y₁) * ∏_{j=2}^7 Real.sigmoid (50 * y_j / s_j)` (`sm.tex`, Section 4.2.5). -/
noncomputable def expSigmoidUtility (scale : Fin 6 → ℝ) (y : Fin 8 → ℝ) : ℝ :=
  (Real.exp (y 0) + Real.exp (y 1)) *
    ∏ j : Fin 6, Real.sigmoid (50 * y (Fin.natAdd 2 j) / scale j)

theorem expSigmoidUtility_def (scale : Fin 6 → ℝ) (y : Fin 8 → ℝ) :
    expSigmoidUtility scale y =
      (Real.exp (y 0) + Real.exp (y 1)) *
        ∏ j : Fin 6, Real.sigmoid (50 * y (Fin.natAdd 2 j) / scale j) := by
  unfold expSigmoidUtility
  rfl

theorem expSigmoidUtility_pos (scale : Fin 6 → ℝ) (y : Fin 8 → ℝ) :
    0 < expSigmoidUtility scale y := by
  rw [expSigmoidUtility_def]
  exact mul_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
    (Finset.prod_pos fun j _ ↦ Real.sigmoid_pos _)

/-- Continuity of `expSigmoidUtility` in the outcome vector `y`. -/
theorem continuous_expSigmoidUtility (scale : Fin 6 → ℝ) :
    Continuous (expSigmoidUtility scale) := by
  have heq : expSigmoidUtility scale =
      fun y : Fin 8 → ℝ ↦
        (Real.exp (y 0) + Real.exp (y 1)) *
          ∏ j : Fin 6, Real.sigmoid (50 * y (Fin.natAdd 2 j) / scale j) := by
    ext y
    exact expSigmoidUtility_def scale y
  rw [heq]
  fun_prop

end BenchmarkUtilities

section NonVacuityWitness

/-- Concrete non-degenerate 2D Gaussian-process witness demonstrating joint satisfiability of
Theorem 1 (`theorem_1_euclidean`) and Theorem 2 (`theorem_2_euclidean`) over the compact
nonempty unit square `[0, 1]² ⊆ EuclideanSpace ℝ (Fin 2)` with positive `EUBO_0`. -/
theorem exists_nondegenerate_bope_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2) → ℝ))
      (g : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ)
      (μ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (K₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (𝒮 : Set (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure P ∧
      IsGaussianProcess g P ∧
      Continuous μ₀ ∧
      Continuous (Function.uncurry K₀) ∧
      IsCompact 𝒮 ∧
      𝒮.Nonempty ∧
      0 < eubo P g 0 (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![0, 0]) ∧
      (argmaxSet (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮)).Nonempty ∧
      argmaxSet (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮) ⊆
        argmaxSet (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          valueOfInfo P g 0 𝒮 p.1 p.2) Set.univ ∧
      ∀ y₁_star y₂_star : EuclideanSpace ℝ (Fin 2),
        (y₁_star, y₂_star) ∈ argmaxSet (fun p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮) →
        (∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮,
          valueOfInfo P g 0 𝒮 y₁ y₂ - 1 * probitNoiseConstant ≤
            valueOfInfo P g 1 𝒮 y₁_star y₂_star) := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y.ofLp 0 + 2 * y.ofLp 1
  let K₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun y₁ y₂ ↦ ⟪y₁, y₂⟫_ℝ
  have hK₀ : IsCovarianceKernel K₀ := isCovarianceKernel_inner id
  let P : Measure (EuclideanSpace ℝ (Fin 2) → ℝ) := gaussianProcessLaw μ₀ K₀ hK₀
  let g : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ := fun y ω ↦ ω y
  let 𝒮 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y.ofLp i ∈ Set.Icc (0 : ℝ) 1}
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hg_meas : ∀ y, Measurable (g y) := fun y ↦ measurable_pi_apply y
  have hGP : IsGaussianProcess g P := isGaussianProcess_eval_gaussianProcessLaw μ₀ K₀ hK₀
  have hμ₀_cont : Continuous μ₀ := by
    have heq : μ₀ = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ y) 0 + 2 * (EuclideanSpace.equiv (Fin 2) ℝ y) 1 := rfl
    rw [heq]
    fun_prop
  have hK₀_cont : Continuous (Function.uncurry K₀) :=
    continuous_fst.inner continuous_snd
  have hmean_eq : (fun y ↦ ∫ ω, g y ω ∂P) = μ₀ :=
    funext fun y ↦ integral_eval_gaussianProcessLaw μ₀ K₀ hK₀ y
  have hcov_eq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      cov[g p.1, g p.2; P]) = Function.uncurry K₀ :=
    funext fun p ↦ covariance_eval_gaussianProcessLaw μ₀ K₀ hK₀ p.1 p.2
  have hμ_cont : Continuous fun y ↦ ∫ ω, g y ω ∂P := by
    rw [hmean_eq]
    exact hμ₀_cont
  have hK_cont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      cov[g p.1, g p.2; P] := by
    rw [hcov_eq]
    exact hK₀_cont
  have h𝒮 : IsCompact 𝒮 := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hpre : 𝒮 = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
      ext y
      simp only [𝒮, mem_ofPred_eq, mem_preimage, mem_univ_pi]
      rfl
    rw [hpre]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage hbox
  have h𝒮_ne : 𝒮.Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0], fun i ↦ ?_⟩
    fin_cases i <;> simp
  have heubo_pos : 0 < eubo P g 0 (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![0, 0]) := by
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    have h0 := eubo_zero_eq P (hg_meas y₁).aestronglyMeasurable (hg_meas y₂).aestronglyMeasurable
    have hint₁ : Integrable (g y₁) P := (hGP.hasGaussianLaw_eval y₁).integrable
    have hint₂ : Integrable (g y₂) P := (hGP.hasGaussianLaw_eval y₂).integrable
    have hle : ∫ ω, g y₁ ω ∂P ≤ ∫ ω, max (g y₁ ω) (g y₂ ω) ∂P :=
      integral_mono hint₁ (hint₁.sup hint₂) fun ω ↦ le_max_left _ _
    have hval : ∫ ω, g y₁ ω ∂P = 3 := by
      rw [integral_eval_gaussianProcessLaw μ₀ K₀ hK₀ y₁]
      norm_num [μ₀, y₁]
    change 0 < eubo P g 0 y₁ y₂
    rw [h0]
    linarith
  rcases theorem_1_euclidean h𝒮 h𝒮_ne hg_meas hGP hμ_cont hK_cont with ⟨hargmax_ne, hargmax_sub⟩
  refine ⟨P, g, μ₀, K₀, 𝒮, hP_prob, hGP, hμ₀_cont, hK₀_cont, h𝒮, h𝒮_ne, heubo_pos,
    hargmax_ne, hargmax_sub, fun y₁_star y₂_star hstar ↦ ?_⟩
  exact (theorem_2_euclidean h𝒮 zero_lt_one hstar
    (fun y _ ↦ (hGP.hasGaussianLaw_eval y).integrable) hμ_cont.continuousOn
    (fun y₁ _ y₂ _ b ↦
      (continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ_cont hK_cont 1 y₁ y₂
        b).continuousOn)
    (fun y₁ _ y₂ _ b ↦
      (continuous_condExpectedUtility_of_isGaussianProcess hg_meas hGP hμ_cont hK_cont 0 y₁ y₂
        b).continuousOn)).1

end NonVacuityWitness

end Papers.arxiv_2203_11382
