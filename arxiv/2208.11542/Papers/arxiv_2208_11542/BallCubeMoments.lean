module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v1), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2208_11542.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ball–Cube Intersection Moments, Berry–Esseen CLT, and Petrov–Edgeworth Definitions

This module formalizes the moment and cumulant structure of the squared Euclidean distance
`‖U - X‖ ^ 2` between `U ∈ ℝ^d` and `X ~ Unif(C_δ)`, derives the quantitative Berry–Esseen central
limit bound for `ballCubeProb d δ U r`, and defines the standardized cumulants, partition sets,
Chebyshev–Hermite terms, and partial sums of Petrov's Edgeworth expansion for Noonan and
Zhigljavsky, *Improving exploration strategies in large dimensions and rate of convergence of
global random search algorithms*, `arXiv:2208.11542v1`, under standard Lean axioms.

## Main declarations

* `coordSqDist`, `ballSqDist`, `ballSqDist_eq_sum_coordSqDist`, `ballCubeProb_eq_sq_prob`,
  `ballCubeProb_eq_sum_sq_prob`.
* `coordMean`, `coordVar`, `coordCentralMoment`, `coordCumulant`, `coordMean_eq`, `coordVar_eq`,
  `coordCentralMoment_three_eq`, `counterexample_coordCentralMoment_three_paper_formula`,
  `coordCentralMoment_four_eq`, `coordCumulant_four_eq`.
* `ballSqMean`, `ballSqVar`, `ballSqStd`, `ballSqThirdCentralMoment`, `ballSqCumulant`,
  `ballSqCumulant_eq_sum`, `ballSqMean_eq`, `ballSqVar_eq`, `ballSqThirdCentralMoment_eq`.
* `normalBallCubeApprox`, `berryEsseen_ballSqDist_le`, `berryEsseen_ballCubeProb_le`,
  `exists_normalBallCubeApprox_uniform_bound`, `exists_normalBallCubeApprox_unitCube_bound`.
* `petrovStdCumulant`, `petrovPartitionSet`, `petrovPoly`, `petrovExpansion`.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`),
Section 5 (`\label{Petrov_section}`, lines 1135–1226), Equations `(5.1)–(5.8)`:
`Eq. (5.1)` (`\label{eq:prob_u}`), `Eq. (5.2)` (`\label{Beta_density}`),
`Eq. (5.3)` (`\label{1eq:inters1c}`), `Eq. (5.4)` (`\label{1eq:inters1c2}`),
`Eq. (5.5)` (`\label{1eq:inters1c3}`), `Eq. (5.6)` (`\label{third_central}`),
`Eq. (5.7)` (`\label{1eq:inters2f1}`), and `Eq. (5.8)` (`\label{petrov_approx}`).

## Formalization notes

In `arXiv:2208.11542v1`, Section 5, `Eq. (5.5)` (`\label{1eq:inters1c3}`, lines 1160–1163) writes
the prefactor of `μ_u^{(3)}` as `4 δ^4 / 15`, whereas the exact prefactor (used consistently in
`Eq. (5.6)`, `\label{third_central}`, lines 1186–1189) is `δ^4 / 15`; see
`counterexample_coordCentralMoment_three_paper_formula`, `coordCentralMoment_three_eq`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Metric Set Real

/-! ### 1. Squared-distance representation of `ballCubeProb` -/

/-- One-dimensional squared distance `η_{u, δ}(z) = (z - u) ^ 2` from `u : ℝ` to `z : ℝ`. -/
def coordSqDist (u z : ℝ) : ℝ := (z - u) ^ 2
theorem coordSqDist_def (u z : ℝ) : coordSqDist u z = (z - u) ^ 2 := by rfl
theorem coordSqDist_nonneg (u z : ℝ) : 0 ≤ coordSqDist u z := sq_nonneg _
theorem coordSqDist_symm (u z : ℝ) : coordSqDist u z = (u - z) ^ 2 := by
  rw [coordSqDist_def]; ring

theorem continuous_coordSqDist (u : ℝ) : Continuous (coordSqDist u) := by
  rw [show coordSqDist u = fun z : ℝ ↦ (z - u) ^ 2 from rfl]; fun_prop
theorem measurable_coordSqDist (u : ℝ) : Measurable (coordSqDist u) :=
  (continuous_coordSqDist u).measurable

/-- Squared Euclidean distance `‖U - X‖ ^ 2` between `U` and `X` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ballSqDist {d : ℕ} (U X : EuclideanSpace ℝ (Fin d)) : ℝ := ‖U - X‖ ^ 2
theorem ballSqDist_def {d : ℕ} (U X : EuclideanSpace ℝ (Fin d)) :
    ballSqDist U X = ‖U - X‖ ^ 2 := by rfl
theorem ballSqDist_nonneg {d : ℕ} (U X : EuclideanSpace ℝ (Fin d)) : 0 ≤ ballSqDist U X :=
  sq_nonneg _

/-- Decomposition of `ballSqDist U X` into the sum of coordinatewise `coordSqDist` terms. -/
theorem ballSqDist_eq_sum_coordSqDist {d : ℕ} (U X : EuclideanSpace ℝ (Fin d)) :
    ballSqDist U X = ∑ j : Fin d, coordSqDist (U j) (X j) := by
  rw [ballSqDist_def, norm_sub_sq_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (coordSqDist_symm (U j) (X j)).symm

/-- Coordinatewise `(U j - X j) ^ 2` sum expansion of `ballSqDist U X`. -/
theorem ballSqDist_eq_sum_sq {d : ℕ} (U X : EuclideanSpace ℝ (Fin d)) :
    ballSqDist U X = ∑ j : Fin d, (U j - X j) ^ 2 := by rw [ballSqDist_def, norm_sub_sq_eq_sum]

/-- Squared-norm sublevel representation of `ballCubeProb d δ U r` for nonnegative radius `r`. -/
theorem ballCubeProb_eq_sq_prob (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    ballCubeProb d δ U r = (deltaCubeMeasure d δ).real {X | ballSqDist U X ≤ r ^ 2} := by
  rw [ballCubeProb_def]; congr 1; ext X
  simp only [mem_closedBall, dist_comm, dist_eq_norm, mem_ofPred_eq, ballSqDist_def]
  exact (sq_le_sq₀ (norm_nonneg _) hr).symm

/-- Coordinate-sum squared-distance representation of `ballCubeProb d δ U r` for `0 ≤ r`. -/
theorem ballCubeProb_eq_sum_sq_prob (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    ballCubeProb d δ U r =
      (deltaCubeMeasure d δ).real {X | ∑ j : Fin d, (U j - X j) ^ 2 ≤ r ^ 2} := by
  rw [ballCubeProb_eq_sq_prob d δ U hr]
  congr 1; ext X; simp only [mem_ofPred_eq, ballSqDist_eq_sum_sq]

/-! ### 2. Exact 1D moments, cumulants, and third-moment discrepancy -/

/-- One-dimensional expectation `μ_u^{(1)} = E_{z ~ coordUniformMeasure δ}[(z - u) ^ 2]`. -/
noncomputable def coordMean (δ u : ℝ) : ℝ := ∫ z, coordSqDist u z ∂(coordUniformMeasure δ)
theorem coordMean_def (δ u : ℝ) :
    coordMean δ u = ∫ z, coordSqDist u z ∂(coordUniformMeasure δ) := by rfl

/-- One-dimensional variance `μ_u^{(2)} = Var_{z ~ coordUniformMeasure δ}((z - u) ^ 2)`. -/
noncomputable def coordVar (δ u : ℝ) : ℝ := variance (coordSqDist u) (coordUniformMeasure δ)
theorem coordVar_def (δ u : ℝ) :
    coordVar δ u = variance (coordSqDist u) (coordUniformMeasure δ) := by rfl

/-- One-dimensional `p`-th central moment of `(z - u) ^ 2` under `coordUniformMeasure δ`. -/
noncomputable def coordCentralMoment (δ u : ℝ) (p : ℕ) : ℝ :=
  centralMoment (coordSqDist u) p (coordUniformMeasure δ)
theorem coordCentralMoment_def (δ u : ℝ) (p : ℕ) :
    coordCentralMoment δ u p = centralMoment (coordSqDist u) p (coordUniformMeasure δ) := by rfl

/-- One-dimensional `ν`-th cumulant `γ_{ν, u}` of `(z - u) ^ 2` under `coordUniformMeasure δ`. -/
noncomputable def coordCumulant (δ u : ℝ) (ν : ℕ) : ℝ :=
  cumulant (coordSqDist u) ν (coordUniformMeasure δ)
theorem coordCumulant_def (δ u : ℝ) (ν : ℕ) :
    coordCumulant δ u ν = cumulant (coordSqDist u) ν (coordUniformMeasure δ) := by rfl

/-- The exponential-integrability domain of `coordSqDist u` under `coordUniformMeasure δ` is
`Set.univ`. -/
@[simp]
theorem integrableExpSet_coordSqDist (δ u : ℝ) :
    integrableExpSet (coordSqDist u) (coordUniformMeasure δ) = Set.univ := by
  ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
  refine integrable_exp_mul_of_mem_Icc (a := 0) (b := (|u - 1 / 2| + |δ| / 2) ^ 2)
    (measurable_coordSqDist u).aemeasurable ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 / 2 - δ / 2)
    (b := 1 / 2 + δ / 2)] with z hz
  refine ⟨coordSqDist_nonneg u z, ?_⟩
  rw [coordSqDist_def, ← sq_abs (z - u)]
  have hz_abs : |z - 1 / 2| ≤ |δ| / 2 := by
    rw [abs_of_nonneg (by linarith [hz.1, hz.2] : 0 ≤ δ), abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact pow_le_pow_left₀ (abs_nonneg _) ((by ring_nf : |z - u| = |(z - 1 / 2) - (u - 1 / 2)|) ▸
    (abs_sub _ _).trans (by linarith)) 2

/-- The origin lies in `interior (integrableExpSet (coordSqDist u) (coordUniformMeasure δ))`. -/
theorem zero_mem_interior_integrableExpSet_coordSqDist (δ u : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (coordSqDist u) (coordUniformMeasure δ)) := by simp

private lemma integral_coordUniformMeasure_poly8 {δ : ℝ} (hδ : 0 < δ)
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ) {g : ℝ → ℝ}
    (hg : ∀ z : ℝ, g z =
      a₀ + a₁ * (z - 1 / 2) + a₂ * (z - 1 / 2) ^ 2 + a₃ * (z - 1 / 2) ^ 3 +
        a₄ * (z - 1 / 2) ^ 4 + a₅ * (z - 1 / 2) ^ 5 + a₆ * (z - 1 / 2) ^ 6 +
        a₇ * (z - 1 / 2) ^ 7 + a₈ * (z - 1 / 2) ^ 8) :
    ∫ z, g z ∂coordUniformMeasure δ =
      a₀ + a₂ * δ ^ 2 / 12 + a₄ * δ ^ 4 / 80 + a₆ * δ ^ 6 / 448 + a₈ * δ ^ 8 / 2304 := by
  let G (w : ℝ) : ℝ := a₀ * w + a₁ * w ^ 2 / 2 + a₂ * w ^ 3 / 3 + a₃ * w ^ 4 / 4 +
    a₄ * w ^ 5 / 5 + a₅ * w ^ 6 / 6 + a₆ * w ^ 7 / 7 + a₇ * w ^ 8 / 8 + a₈ * w ^ 9 / 9
  have hG (y : ℝ) : HasDerivAt G (a₀ + a₁ * y + a₂ * y ^ 2 + a₃ * y ^ 3 + a₄ * y ^ 4 +
      a₅ * y ^ 5 + a₆ * y ^ 6 + a₇ * y ^ 7 + a₈ * y ^ 8) y := by
    have hdk (c : ℝ) (k : ℕ) : HasDerivAt (fun w : ℝ ↦ c * w ^ (k + 1) / ((k : ℝ) + 1))
        (c * (((k + 1 : ℕ) : ℝ) * y ^ k) / ((k : ℝ) + 1)) y :=
      (((hasDerivAt_pow (k + 1) y).const_mul c).div_const ((k : ℝ) + 1))
    have hsum := (((((((((hasDerivAt_id y).const_mul a₀).add (hdk a₁ 1)).add (hdk a₂ 2)).add
      (hdk a₃ 3)).add (hdk a₄ 4)).add (hdk a₅ 5)).add (hdk a₆ 6)).add (hdk a₇ 7)).add (hdk a₈ 8)
    have hsum' : HasDerivAt _ (a₀ + a₁ * y + a₂ * y ^ 2 + a₃ * y ^ 3 + a₄ * y ^ 4 +
        a₅ * y ^ 5 + a₆ * y ^ 6 + a₇ * y ^ 7 + a₈ * y ^ 8) y :=
      hsum.congr_deriv (by push_cast; ring)
    exact hsum'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [G, Pi.add_apply, id_eq]; push_cast; ring)
  have hF (z : ℝ) (_ : z ∈ Set.uIcc (1 / 2 - δ / 2) (1 / 2 + δ / 2)) :
      HasDerivAt (fun x : ℝ ↦ G (x - 1 / 2)) (g z) z := by
    have hcomp := (hG (z - 1 / 2)).comp z ((hasDerivAt_id z).sub_const (1 / 2))
    exact hcomp.congr_deriv (by rw [hg z]; ring)
  have hg_cont : Continuous g := by
    rw [show g = fun z : ℝ ↦ a₀ + a₁ * (z - 1 / 2) + a₂ * (z - 1 / 2) ^ 2 +
      a₃ * (z - 1 / 2) ^ 3 + a₄ * (z - 1 / 2) ^ 4 + a₅ * (z - 1 / 2) ^ 5 +
      a₆ * (z - 1 / 2) ^ 6 + a₇ * (z - 1 / 2) ^ 7 + a₈ * (z - 1 / 2) ^ 8 from funext hg]
    fun_prop
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : 1 / 2 - δ / 2 ≤ 1 / 2 + δ / 2),
    smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hg_cont.intervalIntegrable _ _)]
  dsimp only [G]
  rw [show 1 / 2 + δ / 2 - (1 / 2 - δ / 2) = δ by ring]
  field_simp [hδ.ne']; ring

/-- Closed-form 1D expectation of `(z - u) ^ 2` under `coordUniformMeasure δ` (`δ > 0`). -/
theorem coordMean_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordMean δ u = (u - 1 / 2) ^ 2 + δ ^ 2 / 12 := by
  rw [coordMean_def, integral_coordUniformMeasure_poly8 hδ ((u - 1 / 2) ^ 2) (-2 * (u - 1 / 2))
    1 0 0 0 0 0 0 fun z ↦ by rw [coordSqDist_def]; ring]; ring

/-- First cumulant of `coordSqDist u` under `coordUniformMeasure δ` (`δ > 0`). -/
theorem coordCumulant_one_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCumulant δ u 1 = coordMean δ u := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [coordCumulant_def,
    cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_coordSqDist δ u), coordMean_def]

theorem coordCentralMoment_two_eq_coordVar (δ u : ℝ) :
    coordCentralMoment δ u 2 = coordVar δ u := by
  rw [coordCentralMoment_def, coordVar_def,
    centralMoment_two_eq_variance (measurable_coordSqDist u).aemeasurable]

/-- Closed-form 1D second central moment of `(z - u) ^ 2` for `0 < δ`. -/
theorem coordCentralMoment_two_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCentralMoment δ u 2 = (δ ^ 2 / 3) * ((u - 1 / 2) ^ 2 + δ ^ 2 / 60) := by
  let b : ℝ := u - 1 / 2; let c : ℝ := δ ^ 2 / 12
  have hm : (coordUniformMeasure δ)[coordSqDist u] = b ^ 2 + c := coordMean_eq hδ u
  rw [coordCentralMoment_def, centralMoment,
    integral_coordUniformMeasure_poly8 hδ (c ^ 2) (4 * b * c) (4 * b ^ 2 - 2 * c) (-4 * b)
      1 0 0 0 0 fun z ↦ by
        simp only [Pi.pow_apply, Pi.sub_apply]; rw [hm, coordSqDist_def]; dsimp only [b, c]; ring]
  dsimp only [b, c]; ring

/-- Closed-form 1D variance of `(z - u) ^ 2` under `coordUniformMeasure δ` (`δ > 0`). -/
theorem coordVar_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordVar δ u = (δ ^ 2 / 3) * ((u - 1 / 2) ^ 2 + δ ^ 2 / 60) := by
  rw [← coordCentralMoment_two_eq_coordVar, coordCentralMoment_two_eq hδ u]

/-- Strict positivity of the 1D variance `coordVar δ u` for `0 < δ`. -/
theorem coordVar_pos {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 < coordVar δ u := by
  rw [coordVar_eq hδ u]; positivity

/-- Second cumulant of `coordSqDist u` under `coordUniformMeasure δ` (`δ > 0`). -/
theorem coordCumulant_two_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCumulant δ u 2 = coordVar δ u := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [coordCumulant_def,
    cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_coordSqDist δ u), coordVar_def]

/-- Repaired closed-form 1D third central moment of `(z - u) ^ 2` for `0 < δ`. -/
theorem coordCentralMoment_three_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCentralMoment δ u 3 = (δ ^ 4 / 15) * ((u - 1 / 2) ^ 2 + δ ^ 2 / 252) := by
  let b : ℝ := u - 1 / 2; let c : ℝ := δ ^ 2 / 12
  have hm : (coordUniformMeasure δ)[coordSqDist u] = b ^ 2 + c := coordMean_eq hδ u
  rw [coordCentralMoment_def, centralMoment,
    integral_coordUniformMeasure_poly8 hδ (-c ^ 3) (-6 * b * c ^ 2) (3 * c ^ 2 - 12 * b ^ 2 * c)
      (12 * b * c - 8 * b ^ 3) (12 * b ^ 2 - 3 * c) (-6 * b) 1 0 0 fun z ↦ by
        simp only [Pi.pow_apply, Pi.sub_apply]; rw [hm, coordSqDist_def]; dsimp only [b, c]; ring]
  dsimp only [b, c]; ring

/-- Third cumulant of `coordSqDist u` under `coordUniformMeasure δ` (`δ > 0`). -/
theorem coordCumulant_three_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCumulant δ u 3 = coordCentralMoment δ u 3 := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [coordCumulant_def,
    cumulant_three_eq_centralMoment (zero_mem_interior_integrableExpSet_coordSqDist δ u),
    coordCentralMoment_def]

/-- Exact evaluation of the 1D third central moment at `δ = 1` and `u = 1 / 2`. -/
theorem coordCentralMoment_three_one_half : coordCentralMoment 1 (1 / 2) 3 = 1 / 3780 := by
  rw [coordCentralMoment_three_eq zero_lt_one (1 / 2)]; norm_num

/-- Genuine-carrier witness showing that at `δ = 1` (`0 < δ ≤ 1`) and `u = 1 / 2`, the 1D third
central moment equals `1 / 3780` rather than `1 / 945`. -/
theorem counterexample_coordCentralMoment_three_paper_formula :
    coordCentralMoment 1 (1 / 2) 3 ≠
      (4 * (1 : ℝ) ^ 4 / 15) * (((1 / 2 : ℝ) - 1 / 2) ^ 2 + (1 : ℝ) ^ 2 / 252) := by
  rw [coordCentralMoment_three_one_half]; norm_num

/-- Closed-form 1D fourth central moment of `(z - u) ^ 2` for `0 < δ`. -/
theorem coordCentralMoment_four_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCentralMoment δ u 4 =
      (δ ^ 4 / 5) * (u - 1 / 2) ^ 4 + (11 * δ ^ 6 / 630) * (u - 1 / 2) ^ 2 + δ ^ 8 / 15120 := by
  let b : ℝ := u - 1 / 2; let c : ℝ := δ ^ 2 / 12
  have hm : (coordUniformMeasure δ)[coordSqDist u] = b ^ 2 + c := coordMean_eq hδ u
  rw [coordCentralMoment_def, centralMoment,
    integral_coordUniformMeasure_poly8 hδ (c ^ 4) (8 * b * c ^ 3) (24 * b ^ 2 * c ^ 2 - 4 * c ^ 3)
      (32 * b ^ 3 * c - 24 * b * c ^ 2) (16 * b ^ 4 - 48 * b ^ 2 * c + 6 * c ^ 2)
      (24 * b * c - 32 * b ^ 3) (24 * b ^ 2 - 4 * c) (-8 * b) 1 fun z ↦ by
        simp only [Pi.pow_apply, Pi.sub_apply]; rw [hm, coordSqDist_def]; dsimp only [b, c]; ring]
  dsimp only [b, c]; ring

/-- Closed-form 1D fourth cumulant of `(z - u) ^ 2` for `0 < δ`. -/
theorem coordCumulant_four_eq {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    coordCumulant δ u 4 =
      -(2 * δ ^ 4 / 15) * (u - 1 / 2) ^ 4 + (2 * δ ^ 6 / 315) * (u - 1 / 2) ^ 2 -
        δ ^ 8 / 37800 := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [coordCumulant_def,
    cumulant_four_eq_centralMoment (zero_mem_interior_integrableExpSet_coordSqDist δ u),
    ← coordCentralMoment_def, ← coordCentralMoment_def, coordCentralMoment_four_eq hδ u,
    coordCentralMoment_two_eq hδ u]; ring

/-- Almost-everywhere uniform bound on `|coordSqDist u z - coordMean δ u|` (`0 < δ`). -/
theorem ae_abs_coordSqDist_sub_coordMean_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    ∀ᵐ z ∂coordUniformMeasure δ,
      |coordSqDist u z - coordMean δ u| ≤ δ * |u - 1 / 2| + δ ^ 2 / 6 := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 / 2 - δ / 2)
    (b := 1 / 2 + δ / 2)] with z hz
  rw [coordSqDist_def, coordMean_eq hδ u]
  have hy_abs : |z - 1 / 2| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hy_sq : (z - 1 / 2) ^ 2 ≤ δ ^ 2 / 4 := by
    rw [← sq_abs (z - 1 / 2)]; exact (pow_le_pow_left₀ (abs_nonneg _) hy_abs 2).trans_eq (by ring)
  have h1 : |(z - 1 / 2) ^ 2 - δ ^ 2 / 12| ≤ δ ^ 2 / 6 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (z - 1 / 2)], by linarith⟩
  have h2 : |2 * (u - 1 / 2) * (z - 1 / 2)| ≤ δ * |u - 1 / 2| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_left hy_abs (by positivity : 0 ≤ 2 * |u - 1 / 2|)]
  rw [show (z - u) ^ 2 - ((u - 1 / 2) ^ 2 + δ ^ 2 / 12) =
      ((z - 1 / 2) ^ 2 - δ ^ 2 / 12) - 2 * (u - 1 / 2) * (z - 1 / 2) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem integrable_abs_coordSqDist_sub_coordMean_pow_three {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    Integrable (fun z ↦ |coordSqDist u z - coordMean δ u| ^ 3) (coordUniformMeasure δ) := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine Integrable.of_bound
    (((continuous_coordSqDist u).sub continuous_const).abs.pow 3).aestronglyMeasurable
    ((δ * |u - 1 / 2| + δ ^ 2 / 6) ^ 3) ?_
  filter_upwards [ae_abs_coordSqDist_sub_coordMean_le hδ u] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  exact pow_le_pow_left₀ (abs_nonneg _) hz 3

/-- Upper bound on the 1D third absolute central moment of `coordSqDist u` (`0 < δ`). -/
theorem integral_abs_coordSqDist_sub_coordMean_pow_three_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    ∫ z, |coordSqDist u z - coordMean δ u| ^ 3 ∂coordUniformMeasure δ ≤
      (δ * |u - 1 / 2| + δ ^ 2 / 6) ^ 3 := by
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine (integral_mono_ae (integrable_abs_coordSqDist_sub_coordMean_pow_three hδ u)
    (integrable_const ((δ * |u - 1 / 2| + δ ^ 2 / 6) ^ 3)) ?_).trans_eq (by simp [probReal_univ])
  filter_upwards [ae_abs_coordSqDist_sub_coordMean_le hδ u] with z hz
  exact pow_le_pow_left₀ (abs_nonneg _) hz 3

/-! ### 3. Exact `d`-dimensional moments and cumulants of `‖U - X‖ ^ 2` -/

/-- `d`-dimensional expectation `μ_{d, δ, U} = E_{X ~ Unif(C_δ)}[‖U - X‖ ^ 2]`. -/
noncomputable def ballSqMean (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ X, ballSqDist U X ∂(deltaCubeMeasure d δ)
theorem ballSqMean_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqMean d δ U = ∫ X, ballSqDist U X ∂(deltaCubeMeasure d δ) := by rfl

/-- `d`-dimensional variance `σ_{d, δ, U}^2 = Var_{X ~ Unif(C_δ)}(‖U - X‖ ^ 2)`. -/
noncomputable def ballSqVar (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) : ℝ :=
  variance (ballSqDist U) (deltaCubeMeasure d δ)
theorem ballSqVar_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqVar d δ U = variance (ballSqDist U) (deltaCubeMeasure d δ) := by rfl

/-- `d`-dimensional standard deviation `σ_{d, δ, U} = √(ballSqVar d δ U)`. -/
noncomputable def ballSqStd (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(ballSqVar d δ U)
theorem ballSqStd_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqStd d δ U = √(ballSqVar d δ U) := by rfl

/-- `d`-dimensional third central moment `μ_{d, δ, U}^{(3)}` under `deltaCubeMeasure d δ`. -/
noncomputable def ballSqThirdCentralMoment (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) : ℝ :=
  centralMoment (ballSqDist U) 3 (deltaCubeMeasure d δ)
theorem ballSqThirdCentralMoment_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqThirdCentralMoment d δ U =
      centralMoment (ballSqDist U) 3 (deltaCubeMeasure d δ) := by rfl

/-- `d`-dimensional `ν`-th classical cumulant of `‖U - X‖ ^ 2` under `deltaCubeMeasure d δ`. -/
noncomputable def ballSqCumulant (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) : ℝ :=
  cumulant (ballSqDist U) ν (deltaCubeMeasure d δ)
theorem ballSqCumulant_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) :
    ballSqCumulant d δ U ν = cumulant (ballSqDist U) ν (deltaCubeMeasure d δ) := by rfl

theorem iIndepFun_coordSqDist_deltaCubeMeasure (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) :
    iIndepFun (fun j (X : EuclideanSpace ℝ (Fin d)) ↦ coordSqDist (U j) (X j))
      (deltaCubeMeasure d δ) :=
  (iIndepFun_coords_deltaCubeMeasure d hδ).comp (fun j ↦ coordSqDist (U j))
    (fun j ↦ measurable_coordSqDist (U j))

theorem identDistrib_coordSqDist_deltaCubeMeasure (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    IdentDistrib (fun X : EuclideanSpace ℝ (Fin d) ↦ coordSqDist (U j) (X j))
      (coordSqDist (U j)) (deltaCubeMeasure d δ) (coordUniformMeasure δ) := by
  have hlaw := hasLaw_coord_deltaCubeMeasure d hδ j
  exact (IdentDistrib.mk hlaw.aemeasurable aemeasurable_id
    (hlaw.map_eq.trans Measure.map_id.symm)).comp (measurable_coordSqDist (U j))

private lemma zero_mem_interior_coordSqDist_deltaCube (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (0 : ℝ) ∈ interior (integrableExpSet
      (fun X : EuclideanSpace ℝ (Fin d) ↦ coordSqDist (U j) (X j)) (deltaCubeMeasure d δ)) := by
  have heq : integrableExpSet (fun X : EuclideanSpace ℝ (Fin d) ↦ coordSqDist (U j) (X j))
      (deltaCubeMeasure d δ) = Set.univ := by
    ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
    have hmem : t ∈ integrableExpSet (coordSqDist (U j)) (coordUniformMeasure δ) := by simp
    exact ((identDistrib_coordSqDist_deltaCubeMeasure d hδ U j).comp
      (u := fun y : ℝ ↦ Real.exp (t * y)) (by fun_prop)).integrable_iff.mpr hmem
  simp [heq]

theorem zero_mem_interior_integrableExpSet_ballSqDist (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) :
    (0 : ℝ) ∈ interior (integrableExpSet (ballSqDist U) (deltaCubeMeasure d δ)) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [show ballSqDist U = ∑ j ∈ (Finset.univ : Finset (Fin d)),
      fun X : EuclideanSpace ℝ (Fin d) ↦ coordSqDist (U j) (X j) by
    ext X; simp [ballSqDist_eq_sum_coordSqDist]]
  exact (iIndepFun_coordSqDist_deltaCubeMeasure d hδ U).zero_mem_interior_integrableExpSet_sum
    fun j _ ↦ zero_mem_interior_coordSqDist_deltaCube d hδ U j

/-- Additivity of cumulants of `‖U - X‖ ^ 2` across coordinates (`0 < δ`). -/
theorem ballSqCumulant_eq_sum (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) :
    ballSqCumulant d δ U ν = ∑ j : Fin d, coordCumulant δ (U j) ν := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [ballSqCumulant_def, funext (ballSqDist_eq_sum_coordSqDist U),
    (iIndepFun_coordSqDist_deltaCubeMeasure d hδ U).cumulant_fun_sum
      (fun j _ ↦ zero_mem_interior_coordSqDist_deltaCube d hδ U j) ν]
  exact Finset.sum_congr rfl fun j _ ↦
    cumulant_congr_identDistrib (identDistrib_coordSqDist_deltaCubeMeasure d hδ U j) ν

/-- Closed-form `d`-dimensional expectation of `‖U - X‖ ^ 2` (`0 < δ`). -/
theorem ballSqMean_eq (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqMean d δ U = ‖U - constVec d (1 / 2)‖ ^ 2 + (d : ℝ) * δ ^ 2 / 12 := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [ballSqMean_def,
    ← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_ballSqDist d hδ U),
    ← ballSqCumulant_def, ballSqCumulant_eq_sum d hδ U 1]
  simp_rw [coordCumulant_one_eq hδ, coordMean_eq hδ, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← norm_sub_constVec_sq]; ring

/-- Coordinate-sum representation of `ballSqVar d δ U` (`0 < δ`). -/
theorem ballSqVar_eq_sum (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqVar d δ U = ∑ j : Fin d, coordVar δ (U j) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [ballSqVar_def,
    ← cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_ballSqDist d hδ U),
    ← ballSqCumulant_def, ballSqCumulant_eq_sum d hδ U 2]
  exact Finset.sum_congr rfl fun j _ ↦ coordCumulant_two_eq hδ (U j)

/-- Closed-form `d`-dimensional variance of `‖U - X‖ ^ 2` (`0 < δ`). -/
theorem ballSqVar_eq (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqVar d δ U = (δ ^ 2 / 3) * (‖U - constVec d (1 / 2)‖ ^ 2 + (d : ℝ) * δ ^ 2 / 60) := by
  rw [ballSqVar_eq_sum d hδ U]
  simp_rw [coordVar_eq hδ, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← norm_sub_constVec_sq]; ring

/-- Strict positivity of `ballSqVar d δ U` for `1 ≤ d` and `0 < δ`. -/
theorem ballSqVar_pos {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    0 < ballSqVar d δ U := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : 0 ≤ ‖U - constVec d (1 / 2)‖ ^ 2 := sq_nonneg _
  rw [ballSqVar_eq d hδ U]; positivity

/-- Strict positivity of `ballSqStd d δ U` for `1 ≤ d` and `0 < δ`. -/
theorem ballSqStd_pos {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    0 < ballSqStd d δ U := Real.sqrt_pos.mpr (ballSqVar_pos hd hδ U)

@[simp]
theorem ballSqStd_sq (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqStd d δ U ^ 2 = ballSqVar d δ U := Real.sq_sqrt (variance_nonneg _ _)

/-- Coordinate-sum decomposition of `ballSqThirdCentralMoment d δ U` (`0 < δ`). -/
theorem ballSqThirdCentralMoment_eq_sum (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) :
    ballSqThirdCentralMoment d δ U = ∑ j : Fin d, coordCentralMoment δ (U j) 3 := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [ballSqThirdCentralMoment_def,
    ← cumulant_three_eq_centralMoment (zero_mem_interior_integrableExpSet_ballSqDist d hδ U),
    ← ballSqCumulant_def, ballSqCumulant_eq_sum d hδ U 3]
  exact Finset.sum_congr rfl fun j _ ↦ coordCumulant_three_eq hδ (U j)

/-- Closed-form `d`-dimensional third central moment of `‖U - X‖ ^ 2` (`0 < δ`). -/
theorem ballSqThirdCentralMoment_eq (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    ballSqThirdCentralMoment d δ U =
      (δ ^ 4 / 15) * (‖U - constVec d (1 / 2)‖ ^ 2 + (d : ℝ) * δ ^ 2 / 252) := by
  rw [ballSqThirdCentralMoment_eq_sum d hδ U]
  simp_rw [coordCentralMoment_three_eq hδ, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← norm_sub_constVec_sq]; ring

/-! ### 4. Normal CLT approximation and quantitative `O(d^{-1/2})` Berry–Esseen bound -/

/-- Normal CLT approximation `Φ((r ^ 2 - μ_{d, δ, U}) / σ_{d, δ, U})` to `ballCubeProb`. -/
noncomputable def normalBallCubeApprox (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U)
theorem normalBallCubeApprox_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    normalBallCubeApprox d δ U r =
      cdf (gaussianReal 0 1) ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U) := by rfl

private lemma sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range d, f k = ∑ j : Fin d, f j.1 :=
  Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩) (fun _ _ ↦ rfl)

/-- Non-asymptotic Berry–Esseen inequality for `(ballSqDist U X - ballSqMean d δ U) /
ballSqStd d δ U` under `deltaCubeMeasure d δ` (`1 ≤ d`, `0 < δ`). -/
theorem berryEsseen_ballSqDist_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    |(deltaCubeMeasure d δ).real
        {X | (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U ≤ t} -
      cdf (gaussianReal 0 1) t| ≤
      27 * (∑ j : Fin d, ∫ z, |coordSqDist (U j) z - coordMean δ (U j)| ^ 3
          ∂coordUniformMeasure δ) / (ballSqStd d δ U) ^ 3 := by
  let P : Measure (EuclideanSpace ℝ (Fin d)) := deltaCubeMeasure d δ
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let Z (j : Fin d) (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
    coordSqDist (U j) (X j) - coordMean δ (U j)
  let Y (k : ℕ) (X : EuclideanSpace ℝ (Fin d)) : ℝ := if hk : k < d then Z ⟨k, hk⟩ X else 0
  have hY_eq (k : ℕ) (hk : k < d) : Y k = Z ⟨k, hk⟩ := by ext X; simp [Y, hk]
  have hZ_indep : iIndepFun Z P :=
    (iIndepFun_coordSqDist_deltaCubeMeasure d hδ U).comp
      (fun j y ↦ y - coordMean δ (U j)) (fun _ ↦ measurable_sub_const _)
  have hZ_ident (j : Fin d) :
      IdentDistrib (Z j) (fun z ↦ coordSqDist (U j) z - coordMean δ (U j))
        P (coordUniformMeasure δ) :=
    (identDistrib_coordSqDist_deltaCubeMeasure d hδ U j).comp (measurable_sub_const _)
  have hrestr : (Finset.range d).restrict Y = fun k ↦ Z ⟨k.1, Finset.mem_range.mp k.2⟩ :=
    funext fun k ↦ hY_eq k.1 (Finset.mem_range.mp k.2)
  have hind : iIndepFun ((Finset.range d).restrict Y) P :=
    hrestr ▸ hZ_indep.precomp fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  have hY_aem (k : ℕ) (hk : k < d) : AEMeasurable (Y k) P :=
    hY_eq k hk ▸ (hZ_ident ⟨k, hk⟩).aemeasurable_fst
  have hint3 (k : ℕ) (hk : k < d) : Integrable (fun X ↦ |Y k X| ^ 3) P := by
    simp only [hY_eq k hk]
    exact ((hZ_ident ⟨k, hk⟩).comp (u := fun y : ℝ ↦ |y| ^ 3)
      (continuous_abs.pow 3).measurable).integrable_iff.mpr
        (integrable_abs_coordSqDist_sub_coordMean_pow_three hδ (U ⟨k, hk⟩))
  have hmean (k : ℕ) (hk : k < d) : ∫ X, Y k X ∂P = 0 := by
    rw [hY_eq k hk, (hZ_ident ⟨k, hk⟩).integral_eq,
      integral_sub ((integrable_pow_of_zero_mem_interior_integrableExpSet
        (zero_mem_interior_integrableExpSet_coordSqDist δ (U ⟨k, hk⟩)) 1).congr
          (ae_of_all _ fun _ ↦ pow_one _)) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← coordMean_def, sub_self]
  have hsum_var : ∑ k ∈ Finset.range d, ∫ X, Y k X ^ 2 ∂P = ballSqVar d δ U := by
    rw [sum_range_eq_sum_fin, ballSqVar_eq_sum d hδ U]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hY_eq j.1 j.2]
    simpa only [Function.comp_apply, coordVar_def,
      variance_eq_integral (measurable_coordSqDist (U j)).aemeasurable, coordMean_def] using
      ((hZ_ident j).comp (u := fun y : ℝ ↦ y ^ 2) (measurable_id.pow_const 2)).integral_eq
  have hsum_cube : ∑ k ∈ Finset.range d, ∫ X, |Y k X| ^ 3 ∂P =
      ∑ j : Fin d, ∫ z, |coordSqDist (U j) z - coordMean δ (U j)| ^ 3 ∂coordUniformMeasure δ := by
    rw [sum_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hY_eq j.1 j.2]
    simpa only [Function.comp_apply] using
      ((hZ_ident j).comp (u := fun y : ℝ ↦ |y| ^ 3) (continuous_abs.pow 3).measurable).integral_eq
  have hsum_pt (X : EuclideanSpace ℝ (Fin d)) :
      ∑ k ∈ Finset.range d, Y k X = ballSqDist U X - ballSqMean d δ U := by
    rw [sum_range_eq_sum_fin, Finset.sum_congr rfl fun j _ ↦ congrFun (hY_eq j.1 j.2) X,
      Finset.sum_sub_distrib, ← ballSqDist_eq_sum_coordSqDist]
    congr 1; symm
    rw [ballSqMean_def,
      ← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_ballSqDist d hδ U),
      ← ballSqCumulant_def, ballSqCumulant_eq_sum d hδ U 1]
    exact Finset.sum_congr rfl fun j _ ↦ coordCumulant_one_eq hδ (U j)
  have hB : 0 < ∑ k ∈ Finset.range d, ∫ X, Y k X ^ 2 ∂P := hsum_var.symm ▸ ballSqVar_pos hd hδ U
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hY_aem hind hint3 hmean hB t
  have hset : {X | (√(∑ k ∈ Finset.range d, ∫ X', Y k X' ^ 2 ∂P))⁻¹ *
      ∑ k ∈ Finset.range d, Y k X ≤ t} =
      {X | (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U ≤ t} := by
    ext X; simp only [mem_ofPred_eq, hsum_var, hsum_pt, ← ballSqStd_def, inv_mul_eq_div]
  have hrpow : (ballSqVar d δ U) ^ (-(3 / 2 : ℝ)) = ((ballSqStd d δ U) ^ 3)⁻¹ := by
    have hv : 0 ≤ ballSqVar d δ U := (ballSqVar_pos hd hδ U).le
    rw [Real.rpow_neg hv, ballSqStd_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hv]; norm_num
  rw [← hset]; refine hbe.trans_eq ?_; rw [hsum_var, hsum_cube, hrpow]; ring

/-- Non-asymptotic Berry–Esseen bound comparing `ballCubeProb d δ U r` directly to
`normalBallCubeApprox d δ U r` (`1 ≤ d`, `0 < δ`, `0 ≤ r`). -/
theorem berryEsseen_ballCubeProb_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    |ballCubeProb d δ U r - normalBallCubeApprox d δ U r| ≤
      27 * (∑ j : Fin d, ∫ z, |coordSqDist (U j) z - coordMean δ (U j)| ^ 3
          ∂coordUniformMeasure δ) / (ballSqStd d δ U) ^ 3 := by
  have hstd : 0 < ballSqStd d δ U := ballSqStd_pos hd hδ U
  have hset : {X : EuclideanSpace ℝ (Fin d) | ballSqDist U X ≤ r ^ 2} =
      {X | (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U ≤
        (r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U} := by
    ext X; simp only [mem_ofPred_eq, div_le_div_iff_of_pos_right hstd, sub_le_sub_iff_right]
  rw [ballCubeProb_eq_sq_prob d δ U hr, hset, normalBallCubeApprox_def]
  exact berryEsseen_ballSqDist_le hd hδ U ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U)

/-- Explicit `O(d^{-1/2})` Berry–Esseen rate for `ballCubeProb` uniformly over centers `U` with
`|U j - 1 / 2| ≤ M` (`1 ≤ d`, `0 < δ`, `0 ≤ M`, `0 ≤ r`). -/
theorem abs_ballCubeProb_sub_normalBallCubeApprox_le_div_sqrt {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) {U : EuclideanSpace ℝ (Fin d)}
    (hU : ∀ j : Fin d, |U j - 1 / 2| ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    |ballCubeProb d δ U r - normalBallCubeApprox d δ U r| ≤
      27 * (16 * (M + δ / 6) / δ) ^ 3 / √(d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnum : ∑ j : Fin d, ∫ z, |coordSqDist (U j) z - coordMean δ (U j)| ^ 3
      ∂coordUniformMeasure δ ≤ (d : ℝ) * (δ * M + δ ^ 2 / 6) ^ 3 := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    exact (integral_abs_coordSqDist_sub_coordMean_pow_three_le hδ (U j)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left (hU j) hδ.le]) 3)
  have hstd_ge : √(d : ℝ) * (δ ^ 2 / 16) ≤ ballSqStd d δ U := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hd_pos.le, ballSqVar_eq d hδ U]
    have h180 : (d : ℝ) * (δ ^ 2 / 16) ^ 2 ≤ (δ ^ 2 / 3) * ((d : ℝ) * δ ^ 2 / 60) := by
      have hdδ : 0 ≤ (d : ℝ) * δ ^ 4 := by positivity
      linarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ δ ^ 2 / 3) (sq_nonneg ‖U - constVec d (1 / 2)‖)]
  have hden_ge : (d : ℝ) * √(d : ℝ) * (δ ^ 2 / 16) ^ 3 ≤ (ballSqStd d δ U) ^ 3 := by
    calc (d : ℝ) * √(d : ℝ) * (δ ^ 2 / 16) ^ 3
        = (√(d : ℝ) * (δ ^ 2 / 16)) ^ 3 := by
            rw [mul_pow, show (√(d : ℝ)) ^ 3 = (√(d : ℝ)) ^ 2 * √(d : ℝ) by ring,
              Real.sq_sqrt hd_pos.le]
      _ ≤ (ballSqStd d δ U) ^ 3 := pow_le_pow_left₀ (by positivity) hstd_ge 3
  refine (berryEsseen_ballCubeProb_le hd hδ U hr).trans
    ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
      (by positivity) hden_ge).trans_eq ?_)
  have hsqd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  field_simp [hδ.ne', hd_pos.ne', hsqd_ne]

/-- Uniform `O(d^{-1/2})` normal CLT error bound for `ballCubeProb d δ U r` over centers
satisfying `∀ j, |U j - 1 / 2| ≤ M` and all radii `0 ≤ r`. -/
theorem exists_normalBallCubeApprox_uniform_bound {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
      (∀ j : Fin d, |U j - 1 / 2| ≤ M) → ∀ r : ℝ, 0 ≤ r →
        |ballCubeProb d δ U r - normalBallCubeApprox d δ U r| ≤ C / √(d : ℝ) :=
  ⟨27 * (16 * (M + δ / 6) / δ) ^ 3, by positivity, fun _ hd _ hU _ hr ↦
    abs_ballCubeProb_sub_normalBallCubeApprox_le_div_sqrt hd hδ hM hU hr⟩

/-- Uniform `O(d^{-1/2})` normal CLT error bound for `ballCubeProb d δ U r` across all
`U ∈ EuclideanSpace.unitCube d` and all `0 ≤ r`. -/
theorem exists_normalBallCubeApprox_unitCube_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ U ∈ EuclideanSpace.unitCube d, ∀ r : ℝ, 0 ≤ r →
      |ballCubeProb d δ U r - normalBallCubeApprox d δ U r| ≤ C / √(d : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_normalBallCubeApprox_uniform_bound hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨C, hC_pos, fun d hd U hU r hr ↦ hC d hd U (fun j ↦ ?_) r hr⟩
  have hj := EuclideanSpace.mem_unitCube_iff.mp hU j
  exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-! ### 5. Canonical definitions of Petrov's Edgeworth expansion -/

/-- Petrov's dimension-scaled standardized cumulant
`λ_{ν, d} = d ^ ((ν - 2) / 2) / σ_{d, δ, U} ^ ν * ∑_{j = 1}^d γ_{ν, j}`. -/
noncomputable def petrovStdCumulant (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) : ℝ :=
  (d : ℝ) ^ (((ν : ℝ) - 2) / 2) / (ballSqStd d δ U) ^ ν * ∑ j : Fin d, coordCumulant δ (U j) ν
theorem petrovStdCumulant_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) :
    petrovStdCumulant d δ U ν =
      (d : ℝ) ^ (((ν : ℝ) - 2) / 2) / (ballSqStd d δ U) ^ ν *
        ∑ j : Fin d, coordCumulant δ (U j) ν := by rfl

/-- Identification of `petrovStdCumulant d δ U ν` (`δ > 0`) with `ballSqCumulant d δ U ν`. -/
theorem petrovStdCumulant_eq_ballSqCumulant (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) :
    petrovStdCumulant d δ U ν =
      (d : ℝ) ^ (((ν : ℝ) - 2) / 2) / (ballSqStd d δ U) ^ ν * ballSqCumulant d δ U ν := by
  rw [petrovStdCumulant_def, ballSqCumulant_eq_sum d hδ U ν]

/-- Third standardized Petrov cumulant `λ_{3, d}` via `ballSqThirdCentralMoment` (`δ > 0`). -/
theorem petrovStdCumulant_three_eq (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    petrovStdCumulant d δ U 3 =
      √(d : ℝ) * ballSqThirdCentralMoment d δ U / (ballSqStd d δ U) ^ 3 := by
  rw [petrovStdCumulant_def, show ((3 : ℕ) : ℝ) = 3 by norm_num,
    show ((3 : ℝ) - 2) / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
    ballSqThirdCentralMoment_eq_sum d hδ U,
    Finset.sum_congr rfl fun j _ ↦ coordCumulant_three_eq hδ (U j)]
  ring

/-- Finite index set of nonnegative integer tuples `k : Fin ν → ℕ` solving the partition equation
`k_1 + 2 k_2 + ⋯ + ν k_ν = ν` (`∑ m : Fin ν, (m.1 + 1) * k m = ν`). -/
def petrovPartitionSet (ν : ℕ) : Finset (Fin ν → ℕ) :=
  (Fintype.piFinset fun _ : Fin ν ↦ Finset.range (ν + 1)).filter
    fun k ↦ ∑ m : Fin ν, (m.1 + 1) * k m = ν
theorem petrovPartitionSet_def (ν : ℕ) :
    petrovPartitionSet ν =
      (Fintype.piFinset fun _ : Fin ν ↦ Finset.range (ν + 1)).filter
        fun k ↦ ∑ m : Fin ν, (m.1 + 1) * k m = ν := by rfl

/-- Membership in `petrovPartitionSet ν` is equivalent to `∑ m : Fin ν, (m.1 + 1) * k m = ν`. -/
@[simp]
theorem mem_petrovPartitionSet {ν : ℕ} {k : Fin ν → ℕ} :
    k ∈ petrovPartitionSet ν ↔ ∑ m : Fin ν, (m.1 + 1) * k m = ν := by
  rw [petrovPartitionSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun m ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have hle1 : k m ≤ (m.1 + 1) * k m := Nat.le_mul_of_pos_left (k m) (Nat.succ_pos m.1)
  have hle2 : (m.1 + 1) * k m ≤ ∑ m' : Fin ν, (m'.1 + 1) * k m' :=
    Finset.single_le_sum (f := fun m' : Fin ν ↦ (m'.1 + 1) * k m')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
  omega

/-- Petrov's `ν`-th Edgeworth correction term `Q_{ν, d}(t)` built from standard Gaussian density
`φ(t)`, probabilist's Hermite polynomials `TauCeti.hermiteℝ`, and standardized cumulants
`petrovStdCumulant`. -/
noncomputable def petrovPoly (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (ν : ℕ) (t : ℝ) : ℝ :=
  -gaussianPDFReal 0 1 t *
    ∑ k ∈ petrovPartitionSet ν,
      (TauCeti.hermiteℝ (ν + 2 * (∑ m : Fin ν, k m) - 1)).eval t *
        ∏ m : Fin ν,
          (1 / ((k m).factorial : ℝ)) *
            (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m
theorem petrovPoly_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (ν : ℕ) (t : ℝ) :
    petrovPoly d δ U ν t =
      -gaussianPDFReal 0 1 t *
        ∑ k ∈ petrovPartitionSet ν,
          (TauCeti.hermiteℝ (ν + 2 * (∑ m : Fin ν, k m) - 1)).eval t *
            ∏ m : Fin ν,
              (1 / ((k m).factorial : ℝ)) *
                (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m := by rfl

/-- `K`-term truncated Petrov–Edgeworth CDF expansion
`Φ(t) + ∑_{ν = 1}^K Q_{ν, d}(t) / d ^ (ν / 2)`. -/
noncomputable def petrovExpansion (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t + ∑ ν ∈ Finset.Icc 1 K, petrovPoly d δ U ν t / (d : ℝ) ^ ((ν : ℝ) / 2)
theorem petrovExpansion_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (K : ℕ) (t : ℝ) :
    petrovExpansion d δ U K t =
      cdf (gaussianReal 0 1) t +
        ∑ ν ∈ Finset.Icc 1 K, petrovPoly d δ U ν t / (d : ℝ) ^ ((ν : ℝ) / 2) := by rfl

/-- Zeroth-order Petrov expansion coincides with the standard normal CDF `Φ(t)`. -/
@[simp]
theorem petrovExpansion_zero (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    petrovExpansion d δ U 0 t = cdf (gaussianReal 0 1) t := by simp [petrovExpansion_def]

/-- First-order Petrov expansion `Φ(t) + Q_{1, d}(t) / √d`. -/
theorem petrovExpansion_one (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    petrovExpansion d δ U 1 t =
      cdf (gaussianReal 0 1) t + petrovPoly d δ U 1 t / √(d : ℝ) := by
  rw [petrovExpansion_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
    ← Real.sqrt_eq_rpow]

/-- One-step recursion for `petrovExpansion` at truncation order `K + 1`. -/
theorem petrovExpansion_succ (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (K : ℕ) (t : ℝ) :
    petrovExpansion d δ U (K + 1) t =
      petrovExpansion d δ U K t +
        petrovPoly d δ U (K + 1) t / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
  rw [petrovExpansion_def, petrovExpansion_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), ← add_assoc]

end Papers.arxiv_2208_11542
