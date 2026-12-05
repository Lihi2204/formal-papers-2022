module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Correlated Gaussian Databases: Probabilistic Model, Detection, and Recovery

This module formalizes the probabilistic model of correlated Gaussian databases, the binary
hypothesis testing problem, the sum-of-inner-products threshold test, and the permutation
recovery problem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.FeatureVec`, `Database`, `DatabasePair`: finite-dimensional
  Euclidean feature vectors, `n`-user databases, and database pairs `(X^n, Y^n)`.
* `Papers.arxiv_2206_12011.vecInner`, `vecNormSq`: Euclidean inner product and squared norm on
  feature vectors.
* `Papers.arxiv_2206_12011.stdGaussianRow`, `stdDatabaseMeasure`, `nullMeasure`: standard normal
  row law, `n`-row database product law, and independent null joint law `P_0`.
* `Papers.arxiv_2206_12011.corrStep`, `corrMap`, `altMeasure`: correlated Gaussian generative
  map and alternate joint law `P_{1 | sigma}` indexed by a user permutation `sigma`.
* `Papers.arxiv_2206_12011.bivariatePairDensity`, `stdNormalDensity`, `pairLikelihoodRatio`,
  `likelihoodRatio`: exact Gaussian densities, per-pair likelihood ratio, and full joint
  likelihood ratio `L_sigma(X^n, Y^n)`, together with the Radon-Nikodym change-of-variables
  bridge (`lintegral_mul_likelihoodRatio_eq_altMeasure`,
  `integral_mul_likelihoodRatio_eq_altMeasure`, `altMeasure_eq_withDensity`) and row-permutation
  equivariance (`permPairMap`, `map_permPairMap_altMeasure`, `likelihoodRatio_permPair`).
* `Papers.arxiv_2206_12011.DetectionTest`, `falseAlarmProb`, `missedDetectionProb`,
  `detectionRisk`, `minimaxDetectionRisk`, `bayesDetectionRisk`, `minimaxBayesDetectionRisk`:
  binary hypothesis tests, minimax detection risk, and Bayes detection risk.
* `Papers.arxiv_2206_12011.sumInnerProducts`, `thresholdTest`, `optThresholdDetectionRisk`:
  the sum-of-inner-products statistic and its optimal threshold test.
* `Papers.arxiv_2206_12011.PermDecoder`, `recoveryError`, `minimaxRecoveryError`:
  permutation decoders and minimax recovery error probability.

## Source correspondence

* `2-Problem.tex`: probabilistic model of correlated Gaussian
  databases, null hypothesis `P_0`, alternate hypothesis `P_{1 | sigma}`, detection risk, minimax
  detection risk, permutation decoders, and minimax recovery error probability.
* `3-Results.tex`: sum-of-inner-products statistic `T`, threshold
  test `phi_{T, t}`, and optimal threshold test risk `R(phi_T)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_12011

/-! ### Canonical Database Carriers and Euclidean Geometry -/

/-- A `d`-dimensional real feature vector for a single database user. -/
abbrev FeatureVec (d : ℕ) : Type := Fin d → ℝ

/-- Defining equality for `FeatureVec`. -/
theorem FeatureVec_def (d : ℕ) : FeatureVec d = (Fin d → ℝ) := rfl

/-- A database of `n` users, each represented by a `d`-dimensional feature vector. -/
abbrev Database (d n : ℕ) : Type := Fin n → FeatureVec d

/-- Defining equality for `Database`. -/
theorem Database_def (d n : ℕ) : Database d n = (Fin n → FeatureVec d) := rfl

/-- A pair of `n`-user, `d`-feature databases `(X^n, Y^n)`. -/
abbrev DatabasePair (d n : ℕ) : Type := Database d n × Database d n

/-- Defining equality for `DatabasePair`. -/
theorem DatabasePair_def (d n : ℕ) : DatabasePair d n = (Database d n × Database d n) := rfl

/-- Standard Euclidean inner product on `FeatureVec d`. -/
def vecInner {d : ℕ} (u v : FeatureVec d) : ℝ :=
  ∑ k : Fin d, u k * v k

/-- Defining formula for `vecInner`. -/
theorem vecInner_def {d : ℕ} (u v : FeatureVec d) :
    vecInner u v = ∑ k : Fin d, u k * v k := rfl

/-- Evaluation of `vecInner` as a coordinate sum. -/
@[simp, grind =]
theorem vecInner_apply {d : ℕ} (u v : FeatureVec d) :
    vecInner u v = ∑ k : Fin d, u k * v k := rfl

/-- Squared Euclidean norm on `FeatureVec d`. -/
def vecNormSq {d : ℕ} (u : FeatureVec d) : ℝ :=
  ∑ k : Fin d, u k ^ 2

/-- Defining formula for `vecNormSq`. -/
theorem vecNormSq_def {d : ℕ} (u : FeatureVec d) :
    vecNormSq u = ∑ k : Fin d, u k ^ 2 := rfl

/-- Evaluation of `vecNormSq` as a sum of squared coordinates. -/
@[simp, grind =]
theorem vecNormSq_apply {d : ℕ} (u : FeatureVec d) :
    vecNormSq u = ∑ k : Fin d, u k ^ 2 := rfl

/-- Symmetry of the Euclidean inner product on `FeatureVec d`. -/
theorem vecInner_comm {d : ℕ} (u v : FeatureVec d) : vecInner u v = vecInner v u := by
  simp only [vecInner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The inner product of a vector with itself equals its squared Euclidean norm. -/
theorem vecInner_self {d : ℕ} (u : FeatureVec d) : vecInner u u = vecNormSq u := by
  simp only [vecInner_apply, vecNormSq_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {d : ℕ} (u : FeatureVec d) : 0 ≤ vecNormSq u := by
  rw [vecNormSq_def]
  exact Finset.sum_nonneg fun k _ => sq_nonneg (u k)

/-- Left zero identity for `vecInner`. -/
theorem vecInner_zero_left {d : ℕ} (v : FeatureVec d) : vecInner 0 v = 0 := by
  simp [vecInner_apply]

/-- Right zero identity for `vecInner`. -/
theorem vecInner_zero_right {d : ℕ} (u : FeatureVec d) : vecInner u 0 = 0 := by
  simp [vecInner_apply]

/-- Left additivity of `vecInner`. -/
theorem vecInner_add_left {d : ℕ} (u₁ u₂ v : FeatureVec d) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by
  simp only [vecInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `vecInner`. -/
theorem vecInner_add_right {d : ℕ} (u v₁ v₂ : FeatureVec d) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by
  simp only [vecInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar compatibility of `vecInner`. -/
theorem vecInner_smul_left {d : ℕ} (c : ℝ) (u v : FeatureVec d) :
    vecInner (c • u) v = c * vecInner u v := by
  simp only [vecInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Right scalar compatibility of `vecInner`. -/
theorem vecInner_smul_right {d : ℕ} (c : ℝ) (u v : FeatureVec d) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Expansion of `vecNormSq (u + v)`. -/
theorem vecNormSq_add {d : ℕ} (u v : FeatureVec d) :
    vecNormSq (u + v) = vecNormSq u + 2 * vecInner u v + vecNormSq v := by
  simp only [vecNormSq_apply, vecInner_apply, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Expansion of `vecNormSq (u - v)`. -/
theorem vecNormSq_sub {d : ℕ} (u v : FeatureVec d) :
    vecNormSq (u - v) = vecNormSq u - 2 * vecInner u v + vecNormSq v := by
  simp only [vecNormSq_apply, vecInner_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Scaling of `vecNormSq` under scalar multiplication. -/
theorem vecNormSq_smul {d : ℕ} (c : ℝ) (u : FeatureVec d) :
    vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
  simp only [vecNormSq_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Measurability of `vecInner` on pairs of feature vectors. -/
@[fun_prop]
theorem measurable_vecInner (d : ℕ) :
    Measurable (fun p : FeatureVec d × FeatureVec d => vecInner p.1 p.2) := by
  simp only [vecInner_apply]
  fun_prop

/-- Measurability of `vecNormSq` on feature vectors. -/
@[fun_prop]
theorem measurable_vecNormSq (d : ℕ) : Measurable (vecNormSq (d := d)) := by
  have h : vecNormSq (d := d) = fun u => ∑ k : Fin d, u k ^ 2 := rfl
  rw [h]
  fun_prop

/-! ### Null and Alternate Database Measures -/

/-- Standard multivariate normal distribution `N(0_d, I_d)` on `FeatureVec d`. -/
def stdGaussianRow (d : ℕ) : Measure (FeatureVec d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- Defining formula for `stdGaussianRow`. -/
theorem stdGaussianRow_def (d : ℕ) :
    stdGaussianRow d = Measure.pi fun _ : Fin d => gaussianReal 0 1 := rfl

/-- Unfolding equality for `stdGaussianRow`. -/
@[simp, grind =]
theorem stdGaussianRow_eq (d : ℕ) :
    stdGaussianRow d = Measure.pi fun _ : Fin d => gaussianReal 0 1 := rfl

/-- `stdGaussianRow d` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianRow (d : ℕ) :
    IsProbabilityMeasure (stdGaussianRow d) := by
  rw [stdGaussianRow_def]
  infer_instance

/-- Standard i.i.d. Gaussian database distribution `P_X^{\otimes n}` on `Database d n`. -/
def stdDatabaseMeasure (d n : ℕ) : Measure (Database d n) :=
  Measure.pi fun _ : Fin n => stdGaussianRow d

/-- Defining formula for `stdDatabaseMeasure`. -/
theorem stdDatabaseMeasure_def (d n : ℕ) :
    stdDatabaseMeasure d n = Measure.pi fun _ : Fin n => stdGaussianRow d := rfl

/-- Unfolding equality for `stdDatabaseMeasure`. -/
@[simp, grind =]
theorem stdDatabaseMeasure_eq (d n : ℕ) :
    stdDatabaseMeasure d n = Measure.pi fun _ : Fin n => stdGaussianRow d := rfl

/-- `stdDatabaseMeasure d n` is a probability measure. -/
instance instIsProbabilityMeasureStdDatabaseMeasure (d n : ℕ) :
    IsProbabilityMeasure (stdDatabaseMeasure d n) := by
  rw [stdDatabaseMeasure_def]
  infer_instance

/-- Null hypothesis distribution `P_0 = P_X^{\otimes n} \otimes P_Y^{\otimes n}` on pairs of
databases. -/
def nullMeasure (d n : ℕ) : Measure (DatabasePair d n) :=
  (stdDatabaseMeasure d n).prod (stdDatabaseMeasure d n)

/-- Defining formula for `nullMeasure`. -/
theorem nullMeasure_def (d n : ℕ) :
    nullMeasure d n = (stdDatabaseMeasure d n).prod (stdDatabaseMeasure d n) := rfl

/-- Unfolding equality for `nullMeasure`. -/
@[simp, grind =]
theorem nullMeasure_eq (d n : ℕ) :
    nullMeasure d n = (stdDatabaseMeasure d n).prod (stdDatabaseMeasure d n) := rfl

/-- `nullMeasure d n` is a probability measure. -/
instance instIsProbabilityMeasureNullMeasure (d n : ℕ) :
    IsProbabilityMeasure (nullMeasure d n) := by
  rw [nullMeasure_def]
  infer_instance

/-- Coordinatewise Gaussian correlation channel `z \mapsto \rho u + \sqrt{1 - \rho^2} z`. -/
def corrStep {d : ℕ} (ρ : ℝ) (u z : FeatureVec d) : FeatureVec d :=
  fun k => ρ * u k + Real.sqrt (1 - ρ ^ 2) * z k

/-- Defining formula for `corrStep`. -/
theorem corrStep_def {d : ℕ} (ρ : ℝ) (u z : FeatureVec d) :
    corrStep ρ u z = fun k => ρ * u k + Real.sqrt (1 - ρ ^ 2) * z k := rfl

/-- Coordinatewise evaluation of `corrStep`. -/
@[simp, grind =]
theorem corrStep_apply {d : ℕ} (ρ : ℝ) (u z : FeatureVec d) (k : Fin d) :
    corrStep ρ u z k = ρ * u k + Real.sqrt (1 - ρ ^ 2) * z k := rfl

/-- Measurability of `corrStep` on pairs of feature vectors. -/
@[fun_prop]
theorem measurable_corrStep (d : ℕ) (ρ : ℝ) :
    Measurable (fun p : FeatureVec d × FeatureVec d => corrStep ρ p.1 p.2) := by
  simp only [corrStep_def]
  fun_prop

/-- Generative map taking an independent standard normal pair `(X^n, Z^n)` to a pair
`(X^n, Y^n)` where `(X_i, Y_{\sigma_i}) = (X_i, \rho X_i + \sqrt{1 - \rho^2} Z_i)` are i.i.d.
bivariate normal across `i`. -/
def corrMap {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    DatabasePair d n :=
  (p.1, fun j => corrStep ρ (p.1 (σ⁻¹ j)) (p.2 (σ⁻¹ j)))

/-- Defining formula for `corrMap`. -/
theorem corrMap_def {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    corrMap ρ σ p = (p.1, fun j => corrStep ρ (p.1 (σ⁻¹ j)) (p.2 (σ⁻¹ j))) := rfl

/-- Unfolding equality for `corrMap`. -/
@[simp, grind =]
theorem corrMap_apply {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    corrMap ρ σ p = (p.1, fun j => corrStep ρ (p.1 (σ⁻¹ j)) (p.2 (σ⁻¹ j))) := rfl

/-- Measurability of `corrMap ρ σ`. -/
@[fun_prop]
theorem measurable_corrMap {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    Measurable (corrMap (d := d) (n := n) ρ σ) := by
  have h : corrMap (d := d) (n := n) ρ σ =
      fun p => (p.1, fun j => corrStep ρ (p.1 (σ⁻¹ j)) (p.2 (σ⁻¹ j))) := rfl
  rw [h]
  fun_prop

/-- Alternate hypothesis distribution `P_{1 | sigma}` obtained as the pushforward of
`nullMeasure d n` along `corrMap ρ σ`. -/
def altMeasure (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) : Measure (DatabasePair d n) :=
  (nullMeasure d n).map (corrMap ρ σ)

/-- Defining formula for `altMeasure`. -/
theorem altMeasure_def (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    altMeasure d n ρ σ = (nullMeasure d n).map (corrMap ρ σ) := rfl

/-- Unfolding equality for `altMeasure`. -/
@[simp, grind =]
theorem altMeasure_eq (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    altMeasure d n ρ σ = (nullMeasure d n).map (corrMap ρ σ) := rfl

/-- `altMeasure d n ρ σ` is a probability measure. -/
instance instIsProbabilityMeasureAltMeasure (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (altMeasure d n ρ σ) := by
  rw [altMeasure_def]
  have hmeas : AEMeasurable (corrMap (d := d) (n := n) ρ σ) (nullMeasure d n) :=
    (measurable_corrMap ρ σ).aemeasurable
  exact inferInstance

/-! ### Row Permutations and Permutation Equivariance -/

/-- Permutes the rows of the first database by `tau_1` and the rows of the second database by
`tau_2`. -/
def permPairMap {d n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    DatabasePair d n :=
  (fun i => p.1 (τ₁ i), fun j => p.2 (τ₂ j))

/-- Defining formula for `permPairMap`. -/
theorem permPairMap_def {d n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    permPairMap τ₁ τ₂ p = (fun i => p.1 (τ₁ i), fun j => p.2 (τ₂ j)) := rfl

/-- Unfolding equality for `permPairMap`. -/
@[simp, grind =]
theorem permPairMap_apply {d n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    permPairMap τ₁ τ₂ p = (fun i => p.1 (τ₁ i), fun j => p.2 (τ₂ j)) := rfl

/-- Measurability of `permPairMap`. -/
@[fun_prop]
theorem measurable_permPairMap {d n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    Measurable (permPairMap (d := d) τ₁ τ₂) := by
  have h : permPairMap (d := d) τ₁ τ₂ = fun p => (fun i => p.1 (τ₁ i), fun j => p.2 (τ₂ j)) :=
    rfl
  rw [h]
  fun_prop

/-- Composition law for `permPairMap`. -/
theorem permPairMap_comp {d n : ℕ} (τ₁ τ₂ σ₁ σ₂ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    permPairMap τ₁ τ₂ (permPairMap σ₁ σ₂ p) = permPairMap (σ₁ * τ₁) (σ₂ * τ₂) p := by
  simp [Equiv.Perm.mul_apply]

/-- Identity law for `permPairMap`. -/
theorem permPairMap_one {d n : ℕ} (p : DatabasePair d n) :
    permPairMap (1 : Equiv.Perm (Fin n)) 1 p = p := by
  ext <;> simp

/-- Row permutations preserve `stdDatabaseMeasure d n`. -/
theorem measurePreserving_perm_stdDatabaseMeasure (d n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Database d n => fun i => x (τ i))
      (stdDatabaseMeasure d n) (stdDatabaseMeasure d n) := by
  rw [stdDatabaseMeasure_def]
  convert MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin n => stdGaussianRow d) τ.symm using 1
  ext x i k
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp

/-- Independent row permutations of both databases preserve `nullMeasure d n`. -/
theorem measurePreserving_permPairMap_null (d n : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permPairMap (d := d) τ₁ τ₂) (nullMeasure d n) (nullMeasure d n) := by
  rw [nullMeasure_def]
  exact (measurePreserving_perm_stdDatabaseMeasure d n τ₁).prod
    (measurePreserving_perm_stdDatabaseMeasure d n τ₂)

/-- Pushing forward `nullMeasure d n` by `permPairMap` yields `nullMeasure d n`. -/
theorem map_permPairMap_null (d n : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    (nullMeasure d n).map (permPairMap (d := d) τ₁ τ₂) = nullMeasure d n :=
  (measurePreserving_permPairMap_null d n τ₁ τ₂).map_eq

/-- Algebraic equivariance between `permPairMap` and `corrMap`. -/
theorem permPairMap_corrMap {d n : ℕ} (ρ : ℝ) (τ₁ τ₂ σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    permPairMap τ₁ τ₂ (corrMap ρ σ p) =
      corrMap ρ (τ₂⁻¹ * σ * τ₁) (permPairMap τ₁ τ₁ p) := by
  ext i k <;> simp [mul_assoc, Equiv.Perm.mul_apply]

/-- Pushing forward `altMeasure d n ρ σ` by `permPairMap τ₁ τ₂` yields
`altMeasure d n ρ (τ₂⁻¹ * σ * τ₁)`. -/
theorem map_permPairMap_altMeasure (d n : ℕ) (ρ : ℝ) (τ₁ τ₂ σ : Equiv.Perm (Fin n)) :
    (altMeasure d n ρ σ).map (permPairMap (d := d) τ₁ τ₂) =
      altMeasure d n ρ (τ₂⁻¹ * σ * τ₁) := by
  rw [altMeasure_def, Measure.map_map (measurable_permPairMap τ₁ τ₂) (measurable_corrMap ρ σ)]
  have hcomp : permPairMap (d := d) τ₁ τ₂ ∘ corrMap ρ σ =
      corrMap ρ (τ₂⁻¹ * σ * τ₁) ∘ permPairMap τ₁ τ₁ := by
    funext p
    exact permPairMap_corrMap ρ τ₁ τ₂ σ p
  rw [hcomp, ← Measure.map_map (measurable_corrMap ρ (τ₂⁻¹ * σ * τ₁))
    (measurable_permPairMap τ₁ τ₁), map_permPairMap_null, ← altMeasure_def]

/-- Permuting the first database by `σ⁻¹` maps `altMeasure d n ρ σ` to `altMeasure d n ρ 1`. -/
theorem map_permPairMap_altMeasure_one_left (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    (altMeasure d n ρ σ).map (permPairMap (d := d) σ⁻¹ 1) = altMeasure d n ρ 1 := by
  rw [map_permPairMap_altMeasure]
  simp

/-- Permuting the second database by `σ` maps `altMeasure d n ρ σ` to `altMeasure d n ρ 1`. -/
theorem map_permPairMap_altMeasure_one_right (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    (altMeasure d n ρ σ).map (permPairMap (d := d) 1 σ) = altMeasure d n ρ 1 := by
  rw [map_permPairMap_altMeasure]
  simp

/-- When `ρ = 0`, the alternate hypothesis distribution coincides with `nullMeasure d n`. -/
theorem altMeasure_zero_eq_nullMeasure (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    altMeasure d n 0 σ = nullMeasure d n := by
  rw [altMeasure_def]
  have hzero : corrMap (d := d) (n := n) 0 σ = permPairMap 1 σ⁻¹ := by
    funext p
    ext j k <;> simp
  rw [hzero, map_permPairMap_null]

/-! ### Exact Densities, Likelihood Ratio, and Radon-Nikodym Bridge -/

/-- Bivariate standard normal joint density with correlation `ρ`. -/
def bivariatePairDensity (ρ x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))))

/-- Defining formula for `bivariatePairDensity`. -/
theorem bivariatePairDensity_def (ρ x y : ℝ) :
    bivariatePairDensity ρ x y =
      (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := rfl

/-- Unfolding equality for `bivariatePairDensity`. -/
@[simp, grind =]
theorem bivariatePairDensity_apply (ρ x y : ℝ) :
    bivariatePairDensity ρ x y =
      (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := rfl

/-- Standard one-dimensional normal density `(2\pi)^{-1/2} \exp(-x^2 / 2)`. -/
def stdNormalDensity (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))

/-- Defining formula for `stdNormalDensity`. -/
theorem stdNormalDensity_def (x : ℝ) :
    stdNormalDensity x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) := rfl

/-- Unfolding equality for `stdNormalDensity`. -/
@[simp, grind =]
theorem stdNormalDensity_apply (x : ℝ) :
    stdNormalDensity x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) := rfl

/-- `stdNormalDensity` coincides with Mathlib's `gaussianPDFReal 0 1`. -/
theorem stdNormalDensity_eq_gaussianPDFReal (x : ℝ) :
    stdNormalDensity x = gaussianPDFReal 0 1 x := by
  rw [stdNormalDensity_def, TauCeti.Probability.gaussianPDFReal_zero_one, one_div]

/-- Positivity of `stdNormalDensity`. -/
theorem stdNormalDensity_pos (x : ℝ) : 0 < stdNormalDensity x := by
  rw [stdNormalDensity_def]
  positivity

/-- Nonnegativity of `stdNormalDensity`. -/
theorem stdNormalDensity_nonneg (x : ℝ) : 0 ≤ stdNormalDensity x :=
  (stdNormalDensity_pos x).le

/-- Nonnegativity of `bivariatePairDensity`. -/
theorem bivariatePairDensity_nonneg (ρ x y : ℝ) : 0 ≤ bivariatePairDensity ρ x y := by
  rw [bivariatePairDensity_def]
  positivity

/-- Positivity of `bivariatePairDensity` for `|ρ| < 1`. -/
theorem bivariatePairDensity_pos {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    0 < bivariatePairDensity ρ x y := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [bivariatePairDensity_def]
  positivity

/-- Factorization of `bivariatePairDensity ρ x y` into the product of marginal standard normal
densities and the one-dimensional likelihood ratio factor for `|ρ| < 1`. -/
theorem bivariatePairDensity_eq_mul {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariatePairDensity ρ x y =
      stdNormalDensity x * stdNormalDensity y *
        ((1 / Real.sqrt (1 - ρ ^ 2)) *
          Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1ne : 1 - ρ ^ 2 ≠ 0 := h1.ne'
  rw [bivariatePairDensity_def, stdNormalDensity_def, stdNormalDensity_def]
  have hsqrt : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  calc
    (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))))
      = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
          (1 / Real.sqrt (1 - ρ ^ 2)) *
          Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
        rw [hsqrt]
        ring
    _ = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
          (1 / Real.sqrt (1 - ρ ^ 2)) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) *
            Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
        congr 1
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring
    _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) *
          ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(y ^ 2 / 2))) *
          ((1 / Real.sqrt (1 - ρ ^ 2)) *
            Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
        ring

/-- Likelihood ratio of a matched feature-vector pair `(u, v) \in \mathbb{R}^d \times \mathbb{R}^d`
between `N^{\otimes d}(0, \Sigma_\rho)` and `N^{\otimes d}(0, I_2)`. -/
def pairLikelihoodRatio {d : ℕ} (ρ : ℝ) (u v : FeatureVec d) : ℝ :=
  ∏ k : Fin d, (1 / Real.sqrt (1 - ρ ^ 2)) *
    Real.exp (-((ρ ^ 2 * (u k ^ 2 + v k ^ 2) - 2 * ρ * u k * v k) / (2 * (1 - ρ ^ 2))))

/-- Defining formula for `pairLikelihoodRatio`. -/
theorem pairLikelihoodRatio_def {d : ℕ} (ρ : ℝ) (u v : FeatureVec d) :
    pairLikelihoodRatio ρ u v =
      ∏ k : Fin d, (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp (-((ρ ^ 2 * (u k ^ 2 + v k ^ 2) - 2 * ρ * u k * v k) /
          (2 * (1 - ρ ^ 2)))) := rfl

/-- Unfolding equality for `pairLikelihoodRatio`. -/
@[simp, grind =]
theorem pairLikelihoodRatio_apply {d : ℕ} (ρ : ℝ) (u v : FeatureVec d) :
    pairLikelihoodRatio ρ u v =
      ∏ k : Fin d, (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp (-((ρ ^ 2 * (u k ^ 2 + v k ^ 2) - 2 * ρ * u k * v k) /
          (2 * (1 - ρ ^ 2)))) := rfl

/-- Nonnegativity of `pairLikelihoodRatio`. -/
theorem pairLikelihoodRatio_nonneg {d : ℕ} (ρ : ℝ) (u v : FeatureVec d) :
    0 ≤ pairLikelihoodRatio ρ u v := by
  rw [pairLikelihoodRatio_def]
  exact Finset.prod_nonneg fun k _ => by positivity

/-- Positivity of `pairLikelihoodRatio` for `|ρ| < 1`. -/
theorem pairLikelihoodRatio_pos {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (u v : FeatureVec d) :
    0 < pairLikelihoodRatio ρ u v := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [pairLikelihoodRatio_def]
  exact Finset.prod_pos fun k _ => by positivity

/-- Measurability of `pairLikelihoodRatio` on pairs of feature vectors. -/
@[fun_prop]
theorem measurable_pairLikelihoodRatio (d : ℕ) (ρ : ℝ) :
    Measurable (fun p : FeatureVec d × FeatureVec d => pairLikelihoodRatio ρ p.1 p.2) := by
  simp only [pairLikelihoodRatio_def]
  fun_prop

/-- Closed-form exponential expression for `pairLikelihoodRatio` in terms of `vecNormSq` and
`vecInner`. -/
theorem pairLikelihoodRatio_eq_exp {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (u v : FeatureVec d) :
    pairLikelihoodRatio ρ u v =
      (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-((ρ ^ 2 * (vecNormSq u + vecNormSq v) - 2 * ρ * vecInner u v) /
          (2 * (1 - ρ ^ 2)))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [pairLikelihoodRatio_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hconst : (1 / Real.sqrt (1 - ρ ^ 2)) ^ d = (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [one_div, Real.inv_sqrt_pow_eq_rpow h1.le d]
  have hexp :
      ∑ k : Fin d, -((ρ ^ 2 * (u k ^ 2 + v k ^ 2) - 2 * ρ * u k * v k) / (2 * (1 - ρ ^ 2))) =
        -((ρ ^ 2 * (vecNormSq u + vecNormSq v) - 2 * ρ * vecInner u v) /
          (2 * (1 - ρ ^ 2))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    congr 2
    simp only [vecNormSq_apply, vecInner_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hconst, hexp]

/-- Joint likelihood ratio `L_\sigma(X^n, Y^n)` of `P_{1 | \sigma}` with respect to `P_0`. -/
def likelihoodRatio (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) : ℝ :=
  ∏ i : Fin n, pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i))

/-- Defining formula for `likelihoodRatio`. -/
theorem likelihoodRatio_def (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ p = ∏ i : Fin n, pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) := rfl

/-- Unfolding equality for `likelihoodRatio`. -/
@[simp, grind =]
theorem likelihoodRatio_apply (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ p = ∏ i : Fin n, pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) := rfl

/-- Nonnegativity of `likelihoodRatio`. -/
theorem likelihoodRatio_nonneg (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) : 0 ≤ likelihoodRatio d n ρ σ p := by
  rw [likelihoodRatio_def]
  exact Finset.prod_nonneg fun i _ => pairLikelihoodRatio_nonneg ρ (p.1 i) (p.2 (σ i))

/-- Positivity of `likelihoodRatio` for `|ρ| < 1`. -/
theorem likelihoodRatio_pos (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) : 0 < likelihoodRatio d n ρ σ p := by
  rw [likelihoodRatio_def]
  exact Finset.prod_pos fun i _ => pairLikelihoodRatio_pos hρ (p.1 i) (p.2 (σ i))

/-- Measurability of `likelihoodRatio d n ρ σ`. -/
@[fun_prop]
theorem measurable_likelihoodRatio (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    Measurable (likelihoodRatio d n ρ σ) := by
  have h : likelihoodRatio d n ρ σ =
      fun p => ∏ i : Fin n, pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) := rfl
  rw [h]
  fun_prop

/-- At `ρ = 0`, the likelihood ratio is identically `1`. -/
theorem likelihoodRatio_zero (d n : ℕ) (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    likelihoodRatio d n 0 σ p = 1 := by
  simp only [likelihoodRatio_apply, pairLikelihoodRatio_apply]
  norm_num

/-- Closed-form exponential expression for `likelihoodRatio` in terms of row norms and
matched inner products. -/
theorem likelihoodRatio_eq_exp (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ p =
      (1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ) / 2) *
        Real.exp (-((ρ ^ 2 * (∑ i : Fin n, vecNormSq (p.1 i) +
          ∑ i : Fin n, vecNormSq (p.2 i)) -
          2 * ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 (σ i))) / (2 * (1 - ρ ^ 2)))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [likelihoodRatio_def]
  simp_rw [pairLikelihoodRatio_eq_exp hρ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hconst : ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2)) ^ n = (1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    congr 1
    push_cast
    ring
  have hperm : ∑ i : Fin n, vecNormSq (p.2 (σ i)) = ∑ i : Fin n, vecNormSq (p.2 i) :=
    Equiv.sum_comp σ (fun i => vecNormSq (p.2 i))
  have hexp :
      ∑ i : Fin n, -((ρ ^ 2 * (vecNormSq (p.1 i) + vecNormSq (p.2 (σ i))) -
          2 * ρ * vecInner (p.1 i) (p.2 (σ i))) / (2 * (1 - ρ ^ 2))) =
        -((ρ ^ 2 * (∑ i : Fin n, vecNormSq (p.1 i) + ∑ i : Fin n, vecNormSq (p.2 i)) -
          2 * ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 (σ i))) / (2 * (1 - ρ ^ 2))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← hperm]
    congr 2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hconst, hexp]

/-- Permutation equivariance of `likelihoodRatio` under row permutations of both databases. -/
theorem likelihoodRatio_permPairMap (d n : ℕ) (ρ : ℝ) (τ₁ τ₂ σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ (permPairMap τ₁ τ₂ p) =
      likelihoodRatio d n ρ (τ₂ * σ * τ₁⁻¹) p := by
  simp only [likelihoodRatio_apply, permPairMap_apply]
  refine Equiv.prod_comp τ₁⁻¹
    (fun i => pairLikelihoodRatio ρ (p.1 (τ₁ i)) (p.2 (τ₂ (σ i)))) |>.symm.trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [mul_assoc, Equiv.Perm.mul_apply]

/-- Permutation equivariance of `likelihoodRatio` under row permutations of the second database. -/
theorem likelihoodRatio_permPair (d n : ℕ) (ρ : ℝ) (σ τ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ (permPairMap 1 τ p) = likelihoodRatio d n ρ (τ * σ) p := by
  rw [likelihoodRatio_permPairMap]
  simp

private def corrStep1D (ρ x z : ℝ) : ℝ :=
  ρ * x + Real.sqrt (1 - ρ ^ 2) * z

private def pairWeight1D (ρ x y : ℝ) : ℝ :=
  (1 / Real.sqrt (1 - ρ ^ 2)) *
    Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))

private lemma pairWeight1D_nonneg (ρ x y : ℝ) : 0 ≤ pairWeight1D ρ x y := by
  unfold pairWeight1D
  positivity

private lemma gaussianPDFReal_corr_eq {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0)
    (hv : (v : ℝ) = 1 - ρ ^ 2) (x y : ℝ) :
    gaussianPDFReal (ρ * x) v y = gaussianPDFReal 0 1 y * pairWeight1D ρ x y := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, hv]
  unfold pairWeight1D
  have h1ne : 1 - ρ ^ 2 ≠ 0 := h1.ne'
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2)) /
        Real.sqrt (1 - ρ ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - ρ ^ 2)) *
          Real.exp (-(((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - ρ ^ 2)) *
          (Real.exp (-(y ^ 2 / 2)) *
            Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        field_simp
        rw [hsq]
        ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
          ((1 / Real.sqrt (1 - ρ ^ 2)) *
            Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
        ring

private lemma map_corrStep1D_gaussianReal {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    (gaussianReal 0 1).map (corrStep1D ρ x) =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (pairWeight1D ρ x y)) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let v : ℝ≥0 := ⟨1 - ρ ^ 2, h1.le⟩
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    exact h1.ne'
  have hcomp : corrStep1D ρ x = (fun w => ρ * x + w) ∘ (fun z => Real.sqrt (1 - ρ ^ 2) * z) :=
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  have hv_eq : NNReal.mk (Real.sqrt (1 - ρ ^ 2) ^ 2) (sq_nonneg _) * 1 = v := by
    ext
    simp [v, Real.sq_sqrt h1.le]
    rfl
  have hmpw : Measurable (fun y => ENNReal.ofReal (pairWeight1D ρ x y)) := by
    unfold pairWeight1D
    fun_prop
  rw [mul_zero, zero_add, hv_eq, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hmpw]
  refine withDensity_congr_ae (.of_forall fun y => ?_)
  change ENNReal.ofReal (gaussianPDFReal (ρ * x) v y) =
    ENNReal.ofReal (gaussianPDFReal 0 1 y) * ENNReal.ofReal (pairWeight1D ρ x y)
  rw [gaussianPDFReal_corr_eq hρ v rfl x y, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]

private lemma map_corrStep_stdGaussianRow {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (u : FeatureVec d) :
    (stdGaussianRow d).map (corrStep ρ u) =
      (stdGaussianRow d).withDensity (fun w => ENNReal.ofReal (pairLikelihoodRatio ρ u w)) := by
  have hmeas1D : ∀ k : Fin d, Measurable (corrStep1D ρ (u k)) := fun k => by
    unfold corrStep1D
    fun_prop
  have hsf1 : ∀ k : Fin d, SigmaFinite ((gaussianReal 0 1).map (corrStep1D ρ (u k))) :=
    fun k => by
      have hae : AEMeasurable (corrStep1D ρ (u k)) (gaussianReal 0 1) :=
        (hmeas1D k).aemeasurable
      exact inferInstance
  rw [stdGaussianRow_def]
  have hcorr : corrStep ρ u = fun z k => corrStep1D ρ (u k) (z k) := rfl
  have hmap :
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (corrStep ρ u) =
        Measure.pi fun k : Fin d => (gaussianReal 0 1).map (corrStep1D ρ (u k)) := by
    rw [hcorr]
    exact Measure.pi_map_pi (μ := fun _ : Fin d => (gaussianReal 0 1 : Measure ℝ))
      (f := fun k => corrStep1D ρ (u k)) fun k => (hmeas1D k).aemeasurable
  rw [hmap]
  simp_rw [map_corrStep1D_gaussianReal hρ]
  have hsf2 : ∀ k : Fin d, SigmaFinite
      ((gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (pairWeight1D ρ (u k) y))) :=
    fun k => by
      rw [← map_corrStep1D_gaussianReal hρ]
      exact hsf1 k
  rw [TauCeti.pi_withDensity (fun _ : Fin d => (gaussianReal 0 1 : Measure ℝ))
    (f := fun k y => ENNReal.ofReal (pairWeight1D ρ (u k) y))
    (fun k => by unfold pairWeight1D; fun_prop)]
  refine withDensity_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [pairLikelihoodRatio_apply]
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ => pairWeight1D_nonneg ρ (u k) (w k)).symm

private lemma map_rowCorr_stdDatabaseMeasure {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (X : Database d n) :
    (stdDatabaseMeasure d n).map (fun Z : Database d n => fun i => corrStep ρ (X i) (Z i)) =
      (stdDatabaseMeasure d n).withDensity
        (fun Y => ENNReal.ofReal (likelihoodRatio d n ρ 1 (X, Y))) := by
  have hmeasRow : ∀ i : Fin n, Measurable (corrStep ρ (X i)) := fun i =>
    (measurable_corrStep d ρ).comp (measurable_const.prodMk measurable_id)
  have hsf1 : ∀ i : Fin n, SigmaFinite ((stdGaussianRow d).map (corrStep ρ (X i))) :=
    fun i => by
      have hae : AEMeasurable (corrStep ρ (X i)) (stdGaussianRow d) :=
        (hmeasRow i).aemeasurable
      exact inferInstance
  rw [stdDatabaseMeasure_def]
  have hmap :
      (Measure.pi fun _ : Fin n => stdGaussianRow d).map
          (fun Z : Database d n => fun i => corrStep ρ (X i) (Z i)) =
        Measure.pi fun i : Fin n => (stdGaussianRow d).map (corrStep ρ (X i)) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussianRow d)
      (f := fun i => corrStep ρ (X i)) fun i => (hmeasRow i).aemeasurable
  rw [hmap]
  simp_rw [map_corrStep_stdGaussianRow hρ]
  have hsf2 : ∀ i : Fin n, SigmaFinite ((stdGaussianRow d).withDensity
      (fun w => ENNReal.ofReal (pairLikelihoodRatio ρ (X i) w))) :=
    fun i => by
      rw [← map_corrStep_stdGaussianRow hρ]
      exact hsf1 i
  rw [TauCeti.pi_withDensity (fun _ : Fin n => stdGaussianRow d)
    (f := fun i w => ENNReal.ofReal (pairLikelihoodRatio ρ (X i) w))
    (fun i => ((measurable_pairLikelihoodRatio d ρ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal)]
  refine withDensity_congr_ae (.of_forall fun Y => ?_)
  dsimp only
  rw [likelihoodRatio_apply]
  simp only [Equiv.Perm.coe_one, id_eq]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ =>
    pairLikelihoodRatio_nonneg ρ (X i) (Y i)).symm

private lemma lintegral_altMeasure_one {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {f : DatabasePair d n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(altMeasure d n ρ 1) =
      ∫⁻ p, f p * ENNReal.ofReal (likelihoodRatio d n ρ 1 p) ∂(nullMeasure d n) := by
  rw [altMeasure_def, lintegral_map hf (measurable_corrMap ρ 1), nullMeasure_def, lintegral_prod]
  swap
  · exact (hf.comp (measurable_corrMap ρ 1)).aemeasurable
  have hrow : ∀ X : Database d n,
      (∫⁻ Z : Database d n, f (corrMap ρ 1 (X, Z)) ∂(stdDatabaseMeasure d n)) =
        ∫⁻ Y : Database d n, f (X, Y) * ENNReal.ofReal (likelihoodRatio d n ρ 1 (X, Y))
          ∂(stdDatabaseMeasure d n) := by
    intro X
    let g : Database d n → Database d n := fun Z i => corrStep ρ (X i) (Z i)
    have hmeasZ : Measurable g := by
      simp only [g, corrStep_def]
      fun_prop
    have hmeasY : Measurable (fun Y : Database d n => f (X, Y)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hcomp : ∀ Z : Database d n, f (corrMap ρ 1 (X, Z)) = (fun Y => f (X, Y)) (g Z) :=
      fun Z => by simp [g]
    simp_rw [hcomp]
    rw [← lintegral_map hmeasY hmeasZ, map_rowCorr_stdDatabaseMeasure hρ X,
      lintegral_withDensity_eq_lintegral_mul _
        (f := fun Y : Database d n => ENNReal.ofReal (likelihoodRatio d n ρ 1 (X, Y)))
        ((measurable_likelihoodRatio d n ρ 1).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal hmeasY]
    refine lintegral_congr fun Y => ?_
    exact mul_comm _ _
  simp_rw [hrow]
  symm
  rw [lintegral_prod]
  exact (hf.mul (measurable_likelihoodRatio d n ρ 1).ennreal_ofReal).aemeasurable

/-- Radon-Nikodym change-of-variables formula for Lebesgue integrals against `altMeasure d n ρ σ`
for `|ρ| < 1`. -/
theorem lintegral_mul_likelihoodRatio_eq_altMeasure {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) {f : DatabasePair d n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(altMeasure d n ρ σ) =
      ∫⁻ p, f p * ENNReal.ofReal (likelihoodRatio d n ρ σ p) ∂(nullMeasure d n) := by
  have halt : altMeasure d n ρ σ = (altMeasure d n ρ 1).map (permPairMap 1 σ⁻¹) := by
    rw [map_permPairMap_altMeasure]
    simp
  rw [halt, lintegral_map hf (measurable_permPairMap 1 σ⁻¹)]
  have h1 := lintegral_altMeasure_one hρ (hf.comp (measurable_permPairMap 1 σ⁻¹))
  dsimp only [Function.comp_apply] at h1
  have hm : Measurable (fun q : DatabasePair d n =>
      f (permPairMap 1 σ⁻¹ q) * ENNReal.ofReal (likelihoodRatio d n ρ 1 q)) :=
    (hf.comp (measurable_permPairMap 1 σ⁻¹)).mul
      (measurable_likelihoodRatio d n ρ 1).ennreal_ofReal
  rw [h1]
  conv_lhs =>
    rw [← (measurePreserving_permPairMap_null d n 1 σ).map_eq,
      lintegral_map hm (measurable_permPairMap 1 σ)]
  refine lintegral_congr fun p => ?_
  have hp1 : permPairMap (d := d) 1 σ⁻¹ (permPairMap 1 σ p) = p := by
    simp
  have hp2 : likelihoodRatio d n ρ 1 (permPairMap 1 σ p) = likelihoodRatio d n ρ σ p := by
    rw [likelihoodRatio_permPair, mul_one]
  rw [hp1, hp2]

/-- Exact Radon-Nikodym density representation of `altMeasure d n ρ σ` with respect to
`nullMeasure d n` for `|ρ| < 1`. -/
theorem altMeasure_eq_withDensity (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n)) :
    altMeasure d n ρ σ =
      (nullMeasure d n).withDensity (fun p => ENNReal.ofReal (likelihoodRatio d n ρ σ p)) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  have hind : ∀ p : DatabasePair d n,
      s.indicator (fun a => ENNReal.ofReal (likelihoodRatio d n ρ σ a)) p =
        s.indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (likelihoodRatio d n ρ σ p) := by
    intro p
    by_cases hp : p ∈ s <;> simp [hp]
  simp_rw [hind]
  rw [← lintegral_mul_likelihoodRatio_eq_altMeasure hρ σ (measurable_const.indicator hs),
    lintegral_indicator hs, setLIntegral_one]

/-- Bochner integrability equivalence between `altMeasure d n ρ σ` and `nullMeasure d n` weighted
by `likelihoodRatio d n ρ σ` for `|ρ| < 1`. -/
theorem integrable_altMeasure_iff {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) {g : DatabasePair d n → ℝ} :
    Integrable g (altMeasure d n ρ σ) ↔
      Integrable (fun p => likelihoodRatio d n ρ σ p * g p) (nullMeasure d n) := by
  rw [altMeasure_eq_withDensity d n hρ σ,
    integrable_withDensity_iff_integrable_smul'
      (measurable_likelihoodRatio d n ρ σ).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (likelihoodRatio_nonneg d n ρ σ p), smul_eq_mul]

/-- Bochner integral change-of-variables formula against `altMeasure d n ρ σ` for `|ρ| < 1`. -/
theorem integral_mul_likelihoodRatio_eq_altMeasure {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (g : DatabasePair d n → ℝ) :
    ∫ p, g p ∂(altMeasure d n ρ σ) =
      ∫ p, likelihoodRatio d n ρ σ p * g p ∂(nullMeasure d n) := by
  rw [altMeasure_eq_withDensity d n hρ σ,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_likelihoodRatio d n ρ σ).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (likelihoodRatio_nonneg d n ρ σ p), smul_eq_mul]

/-- The likelihood ratio has expectation `1` under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integral_likelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∫ p, likelihoodRatio d n ρ σ p ∂(nullMeasure d n) = 1 := by
  have h := integral_mul_likelihoodRatio_eq_altMeasure (d := d) (n := n) hρ σ (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

/-- The likelihood ratio is integrable under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integrable_likelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    Integrable (likelihoodRatio d n ρ σ) (nullMeasure d n) := by
  have h := (integrable_altMeasure_iff (d := d) (n := n) hρ σ (g := fun _ => (1 : ℝ))).mp
    (integrable_const (1 : ℝ))
  simpa only [mul_one] using h

/-! ### Binary Hypothesis Tests, Minimax Risk, and Bayes Risk -/

/-- A binary hypothesis test mapping a database pair to `true` (`H_1`) or `false` (`H_0`). -/
abbrev DetectionTest (d n : ℕ) : Type := DatabasePair d n → Bool

/-- Defining equality for `DetectionTest`. -/
theorem DetectionTest_def (d n : ℕ) : DetectionTest d n = (DatabasePair d n → Bool) := rfl

/-- False-alarm probability `P_0(\phi(X^n, Y^n) = 1)` of a detection test `φ`. -/
def falseAlarmProb {d n : ℕ} (φ : DetectionTest d n) : ℝ :=
  (nullMeasure d n).real {p | φ p = true}

/-- Defining formula for `falseAlarmProb`. -/
theorem falseAlarmProb_def {d n : ℕ} (φ : DetectionTest d n) :
    falseAlarmProb φ = (nullMeasure d n).real {p | φ p = true} := rfl

/-- Unfolding equality for `falseAlarmProb`. -/
@[simp, grind =]
theorem falseAlarmProb_eq {d n : ℕ} (φ : DetectionTest d n) :
    falseAlarmProb φ = (nullMeasure d n).real {p | φ p = true} := rfl

/-- Nonnegativity of `falseAlarmProb`. -/
theorem falseAlarmProb_nonneg {d n : ℕ} (φ : DetectionTest d n) :
    0 ≤ falseAlarmProb φ := by
  rw [falseAlarmProb_def]
  exact measureReal_nonneg

/-- Upper bound `falseAlarmProb φ ≤ 1`. -/
theorem falseAlarmProb_le_one {d n : ℕ} (φ : DetectionTest d n) :
    falseAlarmProb φ ≤ 1 := by
  rw [falseAlarmProb_def]
  exact measureReal_le_one

/-- Missed-detection probability `P_{1 | \sigma}(\phi(X^n, Y^n) = 0)` under permutation `σ`. -/
def missedDetectionProb {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (φ : DetectionTest d n) : ℝ :=
  (altMeasure d n ρ σ).real {p | φ p = false}

/-- Defining formula for `missedDetectionProb`. -/
theorem missedDetectionProb_def {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (φ : DetectionTest d n) :
    missedDetectionProb ρ σ φ = (altMeasure d n ρ σ).real {p | φ p = false} := rfl

/-- Unfolding equality for `missedDetectionProb`. -/
@[simp, grind =]
theorem missedDetectionProb_eq {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (φ : DetectionTest d n) :
    missedDetectionProb ρ σ φ = (altMeasure d n ρ σ).real {p | φ p = false} := rfl

/-- Nonnegativity of `missedDetectionProb`. -/
theorem missedDetectionProb_nonneg {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (φ : DetectionTest d n) : 0 ≤ missedDetectionProb ρ σ φ := by
  rw [missedDetectionProb_def]
  exact measureReal_nonneg

/-- Upper bound `missedDetectionProb ρ σ φ ≤ 1`. -/
theorem missedDetectionProb_le_one {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (φ : DetectionTest d n) : missedDetectionProb ρ σ φ ≤ 1 := by
  rw [missedDetectionProb_def]
  exact measureReal_le_one

/-- Worst-case detection risk `R(\phi) = P_0(\phi = 1) + \sup_\sigma P_{1 | \sigma}(\phi = 0)`. -/
def detectionRisk {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) : ℝ :=
  falseAlarmProb φ + ⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ

/-- Defining formula for `detectionRisk`. -/
theorem detectionRisk_def {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    detectionRisk ρ φ =
      falseAlarmProb φ + ⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ := rfl

/-- Unfolding equality for `detectionRisk`. -/
@[simp, grind =]
theorem detectionRisk_eq {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    detectionRisk ρ φ =
      falseAlarmProb φ + ⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ := rfl

/-- The range of `missedDetectionProb ρ · φ` over `Equiv.Perm (Fin n)` is bounded above. -/
theorem bddAbove_missedDetectionProb {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    BddAbove (Set.range fun σ : Equiv.Perm (Fin n) => missedDetectionProb ρ σ φ) :=
  (Set.finite_range _).bddAbove

/-- Every permutation's missed-detection probability is bounded by the supremum over `S_n`. -/
theorem missedDetectionProb_le_ciSup {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (φ : DetectionTest d n) :
    missedDetectionProb ρ σ φ ≤ ⨆ τ : Equiv.Perm (Fin n), missedDetectionProb ρ τ φ :=
  le_ciSup (bddAbove_missedDetectionProb ρ φ) σ

/-- The supremum of `missedDetectionProb ρ · φ` over `Equiv.Perm (Fin n)` is attained by some
permutation. -/
theorem exists_eq_ciSup_missedDetectionProb {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    ∃ σ : Equiv.Perm (Fin n),
      missedDetectionProb ρ σ φ = ⨆ τ : Equiv.Perm (Fin n), missedDetectionProb ρ τ φ :=
  exists_eq_ciSup_of_finite

/-- The supremum of `missedDetectionProb ρ · φ` equals the finite maximum over `Finset.univ`. -/
theorem ciSup_missedDetectionProb_eq_sup' {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    (⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) => missedDetectionProb ρ σ φ) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun σ => Finset.le_sup' (fun τ => missedDetectionProb ρ τ φ)
      (Finset.mem_univ σ)
  · refine Finset.sup'_le _ _ fun σ _ => missedDetectionProb_le_ciSup ρ σ φ

/-- Nonnegativity of `detectionRisk`. -/
theorem detectionRisk_nonneg {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    0 ≤ detectionRisk ρ φ := by
  rw [detectionRisk_def]
  have hsup : 0 ≤ ⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ :=
    le_trans (missedDetectionProb_nonneg ρ 1 φ) (missedDetectionProb_le_ciSup ρ 1 φ)
  exact add_nonneg (falseAlarmProb_nonneg φ) hsup

/-- Upper bound `detectionRisk ρ φ ≤ 2`. -/
theorem detectionRisk_le_two {d n : ℕ} (ρ : ℝ) (φ : DetectionTest d n) :
    detectionRisk ρ φ ≤ 2 := by
  rw [detectionRisk_def]
  have hsup : (⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ) ≤ 1 :=
    ciSup_le fun σ => missedDetectionProb_le_one ρ σ φ
  linarith [falseAlarmProb_le_one φ]

/-- Minimax detection risk `R^* = \inf_{\phi} R(\phi)` over all measurable detection tests. -/
def minimaxDetectionRisk (d n : ℕ) (ρ : ℝ) : ℝ :=
  sInf {r | ∃ φ : DetectionTest d n, Measurable φ ∧ detectionRisk ρ φ = r}

/-- Defining formula for `minimaxDetectionRisk`. -/
theorem minimaxDetectionRisk_def (d n : ℕ) (ρ : ℝ) :
    minimaxDetectionRisk d n ρ =
      sInf {r | ∃ φ : DetectionTest d n, Measurable φ ∧ detectionRisk ρ φ = r} := rfl

/-- Unfolding equality for `minimaxDetectionRisk`. -/
@[simp, grind =]
theorem minimaxDetectionRisk_eq (d n : ℕ) (ρ : ℝ) :
    minimaxDetectionRisk d n ρ =
      sInf {r | ∃ φ : DetectionTest d n, Measurable φ ∧ detectionRisk ρ φ = r} := rfl

/-- Nonnegativity of `minimaxDetectionRisk`. -/
theorem minimaxDetectionRisk_nonneg (d n : ℕ) (ρ : ℝ) :
    0 ≤ minimaxDetectionRisk d n ρ := by
  rw [minimaxDetectionRisk_def]
  refine le_csInf ⟨detectionRisk ρ (fun _ => false), fun _ => false, measurable_const, rfl⟩ ?_
  rintro r ⟨φ, _, rfl⟩
  exact detectionRisk_nonneg ρ φ

/-- Any measurable test `φ` upper bounds `minimaxDetectionRisk d n ρ` by `detectionRisk ρ φ`. -/
theorem minimaxDetectionRisk_le {d n : ℕ} (ρ : ℝ) {φ : DetectionTest d n} (hφ : Measurable φ) :
    minimaxDetectionRisk d n ρ ≤ detectionRisk ρ φ := by
  rw [minimaxDetectionRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨φ, hφ, rfl⟩
  rintro r ⟨ψ, _, rfl⟩
  exact detectionRisk_nonneg ρ ψ

/-- Upper bound `minimaxDetectionRisk d n ρ ≤ 1` (attained by the trivial null test). -/
theorem minimaxDetectionRisk_le_one (d n : ℕ) (ρ : ℝ) :
    minimaxDetectionRisk d n ρ ≤ 1 := by
  let φ₀ : DetectionTest d n := fun _ => false
  refine le_trans (minimaxDetectionRisk_le ρ (φ := φ₀) measurable_const) ?_
  rw [detectionRisk_def, falseAlarmProb_def]
  have hfa : (nullMeasure d n).real {p | φ₀ p = true} = 0 := by
    simp [φ₀]
  have hmd : (⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ₀) ≤ 1 :=
    ciSup_le fun σ => missedDetectionProb_le_one ρ σ φ₀
  linarith

/-- Bayes detection risk
`R_\pi(\phi) = P_0(\phi = 1) + \mathbb{E}_{\sigma \sim \pi}[P_{1 | \sigma}(\phi = 0)]`
with respect to a prior `π` on `Equiv.Perm (Fin n)`. -/
def bayesDetectionRisk {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (φ : DetectionTest d n) : ℝ :=
  falseAlarmProb φ + ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * missedDetectionProb ρ σ φ

/-- Defining formula for `bayesDetectionRisk`. -/
theorem bayesDetectionRisk_def {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (φ : DetectionTest d n) :
    bayesDetectionRisk ρ π φ =
      falseAlarmProb φ +
        ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * missedDetectionProb ρ σ φ := rfl

/-- Unfolding equality for `bayesDetectionRisk`. -/
@[simp, grind =]
theorem bayesDetectionRisk_eq {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (φ : DetectionTest d n) :
    bayesDetectionRisk ρ π φ =
      falseAlarmProb φ +
        ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * missedDetectionProb ρ σ φ := rfl

/-- Nonnegativity of `bayesDetectionRisk`. -/
theorem bayesDetectionRisk_nonneg {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (φ : DetectionTest d n) : 0 ≤ bayesDetectionRisk ρ π φ := by
  rw [bayesDetectionRisk_def]
  refine add_nonneg (falseAlarmProb_nonneg φ) (Finset.sum_nonneg fun σ _ => ?_)
  exact mul_nonneg ENNReal.toReal_nonneg (missedDetectionProb_nonneg ρ σ φ)

/-- The Bayes detection risk for any prior `π` is bounded above by the minimax detection risk
of the same test. -/
theorem bayesDetectionRisk_le_detectionRisk {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (φ : DetectionTest d n) : bayesDetectionRisk ρ π φ ≤ detectionRisk ρ φ := by
  rw [bayesDetectionRisk_def, detectionRisk_def]
  set M : ℝ := ⨆ σ : Equiv.Perm (Fin n), missedDetectionProb ρ σ φ
  have hle : ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * missedDetectionProb ρ σ φ ≤
      ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * M := by
    refine Finset.sum_le_sum fun σ _ => ?_
    exact mul_le_mul_of_nonneg_left (missedDetectionProb_le_ciSup ρ σ φ) ENNReal.toReal_nonneg
  have hsum : ∑ σ : Equiv.Perm (Fin n), (π σ).toReal = 1 := by
    have hpi : ∑ σ : Equiv.Perm (Fin n), π σ = 1 := by
      simpa using π.tsum_coe
    rw [← ENNReal.toReal_sum (fun σ _ => π.apply_ne_top σ), hpi, ENNReal.toReal_one]
  rw [← Finset.sum_mul _ _ M, hsum, one_mul] at hle
  exact add_le_add_right hle (falseAlarmProb φ)

/-- Minimax Bayes detection risk `R^*_\pi = \inf_\phi R_\pi(\phi)` over measurable tests. -/
def minimaxBayesDetectionRisk (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) : ℝ :=
  sInf {r | ∃ φ : DetectionTest d n, Measurable φ ∧ bayesDetectionRisk ρ π φ = r}

/-- Defining formula for `minimaxBayesDetectionRisk`. -/
theorem minimaxBayesDetectionRisk_def (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    minimaxBayesDetectionRisk d n ρ π =
      sInf {r | ∃ φ : DetectionTest d n, Measurable φ ∧ bayesDetectionRisk ρ π φ = r} := rfl

/-- Unfolding equality for `minimaxBayesDetectionRisk`. -/
@[simp, grind =]
theorem minimaxBayesDetectionRisk_eq (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    minimaxBayesDetectionRisk d n ρ π =
      sInf {r | ∃ φ : DetectionTest d n, Measurable φ ∧ bayesDetectionRisk ρ π φ = r} := rfl

/-- Nonnegativity of `minimaxBayesDetectionRisk`. -/
theorem minimaxBayesDetectionRisk_nonneg (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    0 ≤ minimaxBayesDetectionRisk d n ρ π := by
  rw [minimaxBayesDetectionRisk_def]
  refine le_csInf ⟨bayesDetectionRisk ρ π (fun _ => false), fun _ => false,
    measurable_const, rfl⟩ ?_
  rintro r ⟨φ, _, rfl⟩
  exact bayesDetectionRisk_nonneg ρ π φ

/-- Any measurable test `φ` upper bounds `minimaxBayesDetectionRisk d n ρ π` by
`bayesDetectionRisk ρ π φ`. -/
theorem minimaxBayesDetectionRisk_le {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    {φ : DetectionTest d n} (hφ : Measurable φ) :
    minimaxBayesDetectionRisk d n ρ π ≤ bayesDetectionRisk ρ π φ := by
  rw [minimaxBayesDetectionRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨φ, hφ, rfl⟩
  rintro r ⟨ψ, _, rfl⟩
  exact bayesDetectionRisk_nonneg ρ π ψ

/-- Minimax Bayes detection risk lower bounds minimax detection risk for every prior `π`. -/
theorem minimaxBayesDetectionRisk_le_minimaxDetectionRisk (d n : ℕ) (ρ : ℝ)
    (π : PMF (Equiv.Perm (Fin n))) :
    minimaxBayesDetectionRisk d n ρ π ≤ minimaxDetectionRisk d n ρ := by
  rw [minimaxDetectionRisk_def]
  refine le_csInf ⟨detectionRisk ρ (fun _ => false), fun _ => false, measurable_const, rfl⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  exact le_trans (minimaxBayesDetectionRisk_le ρ π hφ) (bayesDetectionRisk_le_detectionRisk ρ π φ)

/-! ### Sum-of-Inner-Products Statistic and Threshold Test -/

/-- Sum-of-inner-products detection statistic
`T(X^n, Y^n) = \mathrm{sign}(\rho) \sum_{i, j} X_i^\mathsf{T} Y_j`. -/
def sumInnerProducts {d n : ℕ} (ρ : ℝ) (p : DatabasePair d n) : ℝ :=
  Real.sign ρ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, p.1 i k * p.2 j k

/-- Defining formula for `sumInnerProducts`. -/
theorem sumInnerProducts_def {d n : ℕ} (ρ : ℝ) (p : DatabasePair d n) :
    sumInnerProducts ρ p =
      Real.sign ρ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, p.1 i k * p.2 j k := rfl

/-- Unfolding equality for `sumInnerProducts`. -/
@[simp, grind =]
theorem sumInnerProducts_apply {d n : ℕ} (ρ : ℝ) (p : DatabasePair d n) :
    sumInnerProducts ρ p =
      Real.sign ρ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, p.1 i k * p.2 j k := rfl

/-- Expressing `sumInnerProducts` in terms of `vecInner`. -/
theorem sumInnerProducts_eq_sum_vecInner {d n : ℕ} (ρ : ℝ) (p : DatabasePair d n) :
    sumInnerProducts ρ p = Real.sign ρ * ∑ i : Fin n, ∑ j : Fin n, vecInner (p.1 i) (p.2 j) :=
  rfl

/-- Measurability of `sumInnerProducts ρ`. -/
@[fun_prop]
theorem measurable_sumInnerProducts (d n : ℕ) (ρ : ℝ) :
    Measurable (sumInnerProducts (d := d) (n := n) ρ) := by
  have h : sumInnerProducts (d := d) (n := n) ρ =
      fun p => Real.sign ρ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, p.1 i k * p.2 j k := rfl
  rw [h]
  fun_prop

/-- Invariance of `sumInnerProducts ρ` under arbitrary row permutations of both databases. -/
theorem sumInnerProducts_permPairMap {d n : ℕ} (ρ : ℝ) (τ₁ τ₂ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    sumInnerProducts ρ (permPairMap τ₁ τ₂ p) = sumInnerProducts ρ p := by
  simp only [sumInnerProducts_apply, permPairMap_apply]
  congr 1
  rw [Equiv.sum_comp τ₁ (fun i => ∑ j : Fin n, ∑ k : Fin d, p.1 i k * p.2 (τ₂ j) k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp τ₂ (fun j => ∑ k : Fin d, p.1 i k * p.2 j k)

/-- Threshold test `\phi_{T, t}` comparing `sumInnerProducts ρ p` against threshold `t`. -/
def thresholdTest {d n : ℕ} (ρ t : ℝ) : DetectionTest d n :=
  fun p => decide (t ≤ sumInnerProducts ρ p)

/-- Defining formula for `thresholdTest`. -/
theorem thresholdTest_def {d n : ℕ} (ρ t : ℝ) :
    thresholdTest (d := d) (n := n) ρ t = fun p => decide (t ≤ sumInnerProducts ρ p) := rfl

/-- Evaluation of `thresholdTest` at a database pair `p`. -/
@[simp, grind =]
theorem thresholdTest_apply {d n : ℕ} (ρ t : ℝ) (p : DatabasePair d n) :
    thresholdTest ρ t p = decide (t ≤ sumInnerProducts ρ p) := rfl

/-- Measurability of `thresholdTest ρ t`. -/
theorem measurable_thresholdTest (d n : ℕ) (ρ t : ℝ) :
    Measurable (thresholdTest (d := d) (n := n) ρ t) := by
  have heq : thresholdTest (d := d) (n := n) ρ t =
      fun p => if t ≤ sumInnerProducts ρ p then true else false := by
    funext p
    by_cases hp : t ≤ sumInnerProducts ρ p <;>
      simp only [thresholdTest_apply, hp, decide_true, decide_false, ite_true, ite_false]
  rw [heq]
  exact Measurable.ite
    (measurableSet_le measurable_const (measurable_sumInnerProducts d n ρ))
    measurable_const measurable_const

/-- False-alarm probability of `thresholdTest ρ t`. -/
theorem falseAlarmProb_thresholdTest {d n : ℕ} (ρ t : ℝ) :
    falseAlarmProb (thresholdTest (d := d) (n := n) ρ t) =
      (nullMeasure d n).real {p | t ≤ sumInnerProducts ρ p} := by
  rw [falseAlarmProb_def]
  simp only [thresholdTest_apply, decide_eq_true_eq]

/-- Missed-detection probability of `thresholdTest ρ t` under permutation `σ`. -/
theorem missedDetectionProb_thresholdTest {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    missedDetectionProb ρ σ (thresholdTest (d := d) (n := n) ρ t) =
      (altMeasure d n ρ σ).real {p | sumInnerProducts ρ p < t} := by
  rw [missedDetectionProb_def]
  simp only [thresholdTest_apply, decide_eq_false_iff_not, not_le]

/-- Permutation invariance of the missed-detection probability of `thresholdTest ρ t`. -/
theorem missedDetectionProb_thresholdTest_eq_one {d n : ℕ} (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    missedDetectionProb ρ σ (thresholdTest (d := d) (n := n) ρ t) =
      missedDetectionProb ρ 1 (thresholdTest (d := d) (n := n) ρ t) := by
  rw [missedDetectionProb_thresholdTest, missedDetectionProb_thresholdTest,
    ← map_permPairMap_altMeasure_one_right d n ρ σ]
  have hmeas : MeasurableSet {p : DatabasePair d n | sumInnerProducts ρ p < t} :=
    measurableSet_lt (measurable_sumInnerProducts d n ρ) measurable_const
  simp only [Measure.real, Measure.map_apply (measurable_permPairMap 1 σ) hmeas]
  congr 2
  ext p
  simp only [Set.preimage_ofPred_eq, sumInnerProducts_permPairMap]

/-- Detection risk of the threshold test `thresholdTest ρ t`. -/
theorem detectionRisk_thresholdTest {d n : ℕ} (ρ t : ℝ) :
    detectionRisk ρ (thresholdTest (d := d) (n := n) ρ t) =
      falseAlarmProb (thresholdTest (d := d) (n := n) ρ t) +
        missedDetectionProb ρ 1 (thresholdTest (d := d) (n := n) ρ t) := by
  rw [detectionRisk_def]
  congr 1
  simp_rw [missedDetectionProb_thresholdTest_eq_one ρ _ t]
  exact ciSup_const

/-- Optimal threshold detection risk `R(\phi_T) = \inf_t R(\phi_{T, t})`. -/
def optThresholdDetectionRisk (d n : ℕ) (ρ : ℝ) : ℝ :=
  ⨅ t : ℝ, detectionRisk ρ (thresholdTest (d := d) (n := n) ρ t)

/-- Defining formula for `optThresholdDetectionRisk`. -/
theorem optThresholdDetectionRisk_def (d n : ℕ) (ρ : ℝ) :
    optThresholdDetectionRisk d n ρ =
      ⨅ t : ℝ, detectionRisk ρ (thresholdTest (d := d) (n := n) ρ t) := rfl

/-- Unfolding equality for `optThresholdDetectionRisk`. -/
@[simp, grind =]
theorem optThresholdDetectionRisk_eq (d n : ℕ) (ρ : ℝ) :
    optThresholdDetectionRisk d n ρ =
      ⨅ t : ℝ, detectionRisk ρ (thresholdTest (d := d) (n := n) ρ t) := rfl

/-- The range of threshold detection risks is bounded below by `0`. -/
theorem bddBelow_thresholdDetectionRisk (d n : ℕ) (ρ : ℝ) :
    BddBelow (Set.range fun t : ℝ => detectionRisk ρ (thresholdTest (d := d) (n := n) ρ t)) :=
  ⟨0, by rintro r ⟨t, rfl⟩; exact detectionRisk_nonneg ρ _⟩

/-- Nonnegativity of `optThresholdDetectionRisk`. -/
theorem optThresholdDetectionRisk_nonneg (d n : ℕ) (ρ : ℝ) :
    0 ≤ optThresholdDetectionRisk d n ρ := by
  rw [optThresholdDetectionRisk_def]
  exact le_ciInf fun t => detectionRisk_nonneg ρ _

/-- Every threshold `t : ℝ` upper bounds `optThresholdDetectionRisk d n ρ`. -/
theorem optThresholdDetectionRisk_le (d n : ℕ) (ρ t : ℝ) :
    optThresholdDetectionRisk d n ρ ≤ detectionRisk ρ (thresholdTest (d := d) (n := n) ρ t) := by
  rw [optThresholdDetectionRisk_def]
  exact ciInf_le (bddBelow_thresholdDetectionRisk d n ρ) t

/-- Minimax detection risk is bounded above by the optimal threshold test risk. -/
theorem minimaxDetectionRisk_le_optThresholdDetectionRisk (d n : ℕ) (ρ : ℝ) :
    minimaxDetectionRisk d n ρ ≤ optThresholdDetectionRisk d n ρ := by
  rw [optThresholdDetectionRisk_def]
  exact le_ciInf fun t => minimaxDetectionRisk_le ρ (measurable_thresholdTest d n ρ t)

/-! ### Permutation Decoders and Recovery Risk -/

/-- Discrete measurable space on permutations of `Fin n`. -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- A permutation decoder mapping an observed database pair to a candidate permutation in `S_n`. -/
abbrev PermDecoder (d n : ℕ) : Type := DatabasePair d n → Equiv.Perm (Fin n)

/-- Defining equality for `PermDecoder`. -/
theorem PermDecoder_def (d n : ℕ) :
    PermDecoder d n = (DatabasePair d n → Equiv.Perm (Fin n)) := rfl

/-- Worst-case probability of error
`P_{\mathrm{err}}(\hat{\sigma}) = \max_\sigma P_{1|\sigma}(\hat{\sigma} \neq \sigma)`
of a permutation decoder. -/
def recoveryError {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) : ℝ :=
  ⨆ σ : Equiv.Perm (Fin n), (altMeasure d n ρ σ).real {p | dec p ≠ σ}

/-- Defining formula for `recoveryError`. -/
theorem recoveryError_def {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) :
    recoveryError ρ dec =
      ⨆ σ : Equiv.Perm (Fin n), (altMeasure d n ρ σ).real {p | dec p ≠ σ} := rfl

/-- Unfolding equality for `recoveryError`. -/
@[simp, grind =]
theorem recoveryError_eq {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) :
    recoveryError ρ dec =
      ⨆ σ : Equiv.Perm (Fin n), (altMeasure d n ρ σ).real {p | dec p ≠ σ} := rfl

/-- The range of per-permutation recovery error probabilities is bounded above. -/
theorem bddAbove_recoveryError {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) :
    BddAbove (Set.range fun σ : Equiv.Perm (Fin n) =>
      (altMeasure d n ρ σ).real {p | dec p ≠ σ}) :=
  (Set.finite_range _).bddAbove

/-- Nonnegativity of `recoveryError`. -/
theorem recoveryError_nonneg {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) :
    0 ≤ recoveryError ρ dec := by
  rw [recoveryError_def]
  exact le_trans measureReal_nonneg (le_ciSup (bddAbove_recoveryError ρ dec) 1)

/-- Upper bound `recoveryError ρ dec ≤ 1`. -/
theorem recoveryError_le_one {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) :
    recoveryError ρ dec ≤ 1 := by
  rw [recoveryError_def]
  exact ciSup_le fun σ => measureReal_le_one

/-- Minimax recovery error probability
`P^*_{\mathrm{err}} = \inf_{\hat{\sigma}} P_{\mathrm{err}}(\hat{\sigma})`
over all measurable decoders. -/
def minimaxRecoveryError (d n : ℕ) (ρ : ℝ) : ℝ :=
  sInf {e | ∃ dec : PermDecoder d n, Measurable dec ∧ recoveryError ρ dec = e}

/-- Defining formula for `minimaxRecoveryError`. -/
theorem minimaxRecoveryError_def (d n : ℕ) (ρ : ℝ) :
    minimaxRecoveryError d n ρ =
      sInf {e | ∃ dec : PermDecoder d n, Measurable dec ∧ recoveryError ρ dec = e} := rfl

/-- Unfolding equality for `minimaxRecoveryError`. -/
@[simp, grind =]
theorem minimaxRecoveryError_eq (d n : ℕ) (ρ : ℝ) :
    minimaxRecoveryError d n ρ =
      sInf {e | ∃ dec : PermDecoder d n, Measurable dec ∧ recoveryError ρ dec = e} := rfl

/-- Nonnegativity of `minimaxRecoveryError`. -/
theorem minimaxRecoveryError_nonneg (d n : ℕ) (ρ : ℝ) :
    0 ≤ minimaxRecoveryError d n ρ := by
  rw [minimaxRecoveryError_def]
  refine le_csInf ⟨recoveryError ρ (fun _ => 1), fun _ => 1, measurable_const, rfl⟩ ?_
  rintro e ⟨dec, _, rfl⟩
  exact recoveryError_nonneg ρ dec

/-- Any measurable decoder `dec` upper bounds `minimaxRecoveryError d n ρ` by
`recoveryError ρ dec`. -/
theorem minimaxRecoveryError_le {d n : ℕ} (ρ : ℝ) {dec : PermDecoder d n} (hdec : Measurable dec) :
    minimaxRecoveryError d n ρ ≤ recoveryError ρ dec := by
  rw [minimaxRecoveryError_def]
  refine csInf_le ⟨0, ?_⟩ ⟨dec, hdec, rfl⟩
  rintro e ⟨dec', _, rfl⟩
  exact recoveryError_nonneg ρ dec'

/-- Upper bound `minimaxRecoveryError d n ρ ≤ 1`. -/
theorem minimaxRecoveryError_le_one (d n : ℕ) (ρ : ℝ) :
    minimaxRecoveryError d n ρ ≤ 1 :=
  le_trans (minimaxRecoveryError_le ρ (dec := fun _ => 1) measurable_const)
    (recoveryError_le_one ρ _)

end Papers.arxiv_2206_12011

end
