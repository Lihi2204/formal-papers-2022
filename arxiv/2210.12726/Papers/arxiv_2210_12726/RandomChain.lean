module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Ya-Qian Zheng, Xin-Bei Peng,
   "The statistical analysis for Sombor indices in a random polygonal chain networks",
   arXiv:2210.12726 (v1), https://arxiv.org/abs/2210.12726. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2210_12726.PolygonalChain
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Random Polygonal Chains: Multinomial Laws, Expectations, and Variances

This module formalizes Sections 2, 3, and 4 of `arXiv:2210.12726v1`:
* `Definition 1` (`randomChainMeasure`): the i.i.d. categorical product measure on step-wise
  attachment sequences `ω : Fin (n - 2) → Fin k` with transition simplex `p : StdSimplex NNReal
  (Fin k)`.
* `Proposition 2.1` (`hasLaw_sum_multinomialMeasure`): addition rule for independent multinomial
  random vectors with common cell probabilities `p`.
* `Proposition 2.2` (`hasLaw_coord_of_hasLaw_multinomialMeasure`): binomial marginal laws of
  multinomial coordinate counts.
* `Lemma 2.3` (`integral_affine_euclidean_add`, `integral_affine_euclidean`,
  `covMatrix_map_affine_euclidean`, and the scalar multinomial specializations
  `integral_linear_multinomialMeasure`, `variance_linear_multinomialMeasure`): expectation and
  covariance matrix of matrix-vector affine transforms `A X + b` of arbitrary square-integrable
  random vectors, together with scalar linear observables under `multinomialMeasure`.
* `Theorem 2.4` (`integral_generalSomborIndex_randomChain_three_types`): binomial reduction for
  3-type chains.
* `Theorem 3.1` (`hasLaw_typeCount_multinomialMeasure`) and `Theorem 4.1`
  (`integral_generalSomborIndex_randomChain`, `variance_generalSomborIndex_randomChain`): general
  multinomial representation, expectation, and variance for `l`-polygonal chains (`l ≥ 4`, `n ≥ 2`).
* Repaired `Corollaries 3.2`, `3.3`, `4.2`, and `4.3`: exact closed-form Sombor index
  distributions (`somborIndex_oddPolygonalChain`, `reducedSomborIndex_oddPolygonalChain`,
  `averageSomborIndex_oddPolygonalChain`, `somborIndex_evenPolygonalChain`,
  `reducedSomborIndex_evenPolygonalChain`, `averageSomborIndex_evenPolygonalChain`),
  expectations, and variances for `(2k + 1)`- and `2k`-polygonal chains (`k ≥ 2`, `n ≥ 2`),
  including the ordinary (`a = 0`), reduced (`a = 1`), and average
  (`a = 2 |E(PC_n)| / |V(PC_n)|`) specializations.

## Main declarations

* `Papers.arxiv_2210_12726.randomChainMeasure`, `Papers.arxiv_2210_12726.typeOneCount`.
* `Papers.arxiv_2210_12726.hasLaw_sum_multinomialMeasure`,
  `Papers.arxiv_2210_12726.hasLaw_coord_of_hasLaw_multinomialMeasure`,
  `Papers.arxiv_2210_12726.integral_affine_euclidean_add`,
  `Papers.arxiv_2210_12726.integral_affine_euclidean`,
  `Papers.arxiv_2210_12726.covMatrix_map_affine_euclidean`,
  `Papers.arxiv_2210_12726.integral_linear_multinomialMeasure`,
  `Papers.arxiv_2210_12726.variance_linear_multinomialMeasure`.
* `Papers.arxiv_2210_12726.hasLaw_typeCount_multinomialMeasure`,
  `Papers.arxiv_2210_12726.hasLaw_typeOneCount_binomial`.
* `Papers.arxiv_2210_12726.somborIndex_oddPolygonalChain`,
  `Papers.arxiv_2210_12726.reducedSomborIndex_oddPolygonalChain`,
  `Papers.arxiv_2210_12726.averageSomborIndex_oddPolygonalChain`,
  `Papers.arxiv_2210_12726.somborIndex_evenPolygonalChain`,
  `Papers.arxiv_2210_12726.reducedSomborIndex_evenPolygonalChain`,
  `Papers.arxiv_2210_12726.averageSomborIndex_evenPolygonalChain`.
* `Papers.arxiv_2210_12726.integral_generalSomborIndex_randomChain`,
  `Papers.arxiv_2210_12726.variance_generalSomborIndex_randomChain`,
  `Papers.arxiv_2210_12726.integral_generalSomborIndex_randomChain_eq`,
  `Papers.arxiv_2210_12726.variance_generalSomborIndex_randomChain_eq`.
* `Papers.arxiv_2210_12726.integral_and_variance_somborIndex_oddPolygonalChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_reducedSomborIndex_oddPolygonalChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_averageSomborIndex_oddPolygonalChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_somborIndex_evenPolygonalChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_reducedSomborIndex_evenPolygonalChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_averageSomborIndex_evenPolygonalChain`,
  `Papers.arxiv_2210_12726.integral_and_variance_averageSomborIndex_randomChain`.

## Source correspondence

`test.tex` (`arXiv:2210.12726v1`):
* Section 2 (`defi`, line 149): `randomChainMeasure`.
* Section 2 (`prop`, lines 183, 190; `lem`, line 196; `thm`, line 210):
  `hasLaw_sum_multinomialMeasure`, `hasLaw_coord_of_hasLaw_multinomialMeasure`,
  `integral_affine_euclidean_add`, `integral_affine_euclidean`,
  `covMatrix_map_affine_euclidean`, `integral_linear_multinomialMeasure`,
  `variance_linear_multinomialMeasure`, `integral_generalSomborIndex_randomChain_three_types`.
* Section 3 (`thm`, line 284; `cor`, lines 295, 346) & Section 4 (`thm`, line 400; `cor`,
  lines 422, 484): `hasLaw_typeCount_multinomialMeasure`, `hasLaw_typeOneCount_binomial`,
  `somborIndex_oddPolygonalChain`, `reducedSomborIndex_oddPolygonalChain`,
  `averageSomborIndex_oddPolygonalChain`, `somborIndex_evenPolygonalChain`,
  `reducedSomborIndex_evenPolygonalChain`, `averageSomborIndex_evenPolygonalChain`,
  `integral_generalSomborIndex_randomChain`, `variance_generalSomborIndex_randomChain`,
  `integral_generalSomborIndex_randomChain_eq`, `variance_generalSomborIndex_randomChain_eq`, and
  the odd/even expectation and variance specializations.

## Formalization Notes

In `arXiv:2210.12726v1`, the display of Theorem 4.1 omits the factor `(n - 2)` in the variance
(which is present in its proof), and Corollaries 3.2, 3.3, 4.2, and 4.3 contain sign/arithmetic
typos in several closed-form coefficients; all results here state and prove the exact formulas.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open TauCeti (covMatrix covMatrix_apply)
open scoped ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2210_12726

/-! ### 1. Probability Space of Random Polygonal Chains (`Definition 1`) -/

/-- Canonical probability measure `Definition 1` on attachment sequences `ω : Fin (n - 2) → Fin k`
for a random polygonal chain of length `n` with transition simplex `p : StdSimplex NNReal (Fin k)`:
at each step `m ∈ {0, ..., n - 3}`, attachment type `i : Fin k` is chosen independently with
probability `p.weights i`. -/
def randomChainMeasure {k : ℕ} (n : ℕ) (p : StdSimplex NNReal (Fin k)) :
    Measure (Fin (n - 2) → Fin k) :=
  Measure.pi fun _ : Fin (n - 2) ↦ categoricalMeasure p

instance instIsProbabilityMeasureRandomChainMeasure {k : ℕ} (n : ℕ)
    (p : StdSimplex NNReal (Fin k)) : IsProbabilityMeasure (randomChainMeasure n p) := by
  dsimp [randomChainMeasure]
  infer_instance

/-- Count `X_1(ω)` of type-1 (ortho/adjacent) attachments in `ω : Fin m → Fin k`. -/
def typeOneCount {k m : ℕ} [NeZero k] (ω : Fin m → Fin k) : ℕ :=
  typeCount ω 0

theorem typeOneCount_def {k m : ℕ} [NeZero k] (ω : Fin m → Fin k) :
    typeOneCount ω = typeCount ω 0 := by rfl

/-! ### 2. Multinomial Addition, Marginals, and Linear Moments
(`Propositions 2.1–2.2`, `Lemma 2.3`) -/

/-- **Addition Rule (`Proposition 2.1`)**: a finite sum of mutually independent multinomial random
vectors `X_j ~ M(sizes j, p)` with common simplex parameter `p` has law
`M(∑ j, sizes j, p)`. -/
theorem hasLaw_sum_multinomialMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (p : StdSimplex NNReal ι) {m : ℕ} (sizes : Fin m → ℕ)
    {X : Fin m → Ω → (ι → ℕ)} (hindep : iIndepFun X P)
    (hX : ∀ j : Fin m, HasLaw (X j) (multinomialMeasure (sizes j) p) P) :
    HasLaw (∑ j : Fin m, X j) (multinomialMeasure (∑ j : Fin m, sizes j) p) P := by
  classical
  have hmain : ∀ s : Finset (Fin m),
      HasLaw (∑ j ∈ s, X j) (multinomialMeasure (∑ j ∈ s, sizes j) p) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, multinomialMeasure_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ by simp)
    | @insert j s hj ih =>
      have hindep' : IndepFun (∑ i ∈ s, X i) (X j) P :=
        hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX i).aemeasurable) hj
      have := isProbabilityMeasure_multinomialMeasure (∑ i ∈ s, sizes i) p
      have := isProbabilityMeasure_multinomialMeasure (sizes j) p
      have := isProbabilityMeasure_multinomialMeasure 1 p
      have hconv := IndepFun.hasLaw_add ih (hX j) hindep'
      have hpow : (multinomialMeasure (∑ i ∈ s, sizes i) p) ∗
          (multinomialMeasure (sizes j) p) =
          multinomialMeasure ((∑ i ∈ s, sizes i) + sizes j) p := by
        rw [← convolutionPower_multinomialMeasure_one (∑ i ∈ s, sizes i) p,
          ← convolutionPower_multinomialMeasure_one (sizes j) p,
          ← convolutionPower_multinomialMeasure_one ((∑ i ∈ s, sizes i) + sizes j) p,
          ← Measure.convolutionPower_add]
      rw [hpow] at hconv
      simpa only [Finset.sum_insert hj, add_comm] using hconv
  simpa using hmain Finset.univ

/-- **Marginal Distribution (`Proposition 2.2`)**: if `X ~ M(m, p)`, then each coordinate count
`X_i` has the binomial distribution `Bin(m, p_i)`. -/
theorem hasLaw_coord_of_hasLaw_multinomialMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {m : ℕ} {p : StdSimplex NNReal ι} {X : Ω → (ι → ℕ)}
    (hX : HasLaw X (multinomialMeasure m p) P) (i : ι) :
    HasLaw (fun ω ↦ X ω i) Bin(m, p.multinomialCellProbability i) P := by
  have hcoord : HasLaw (fun k : ι → ℕ ↦ k i) Bin(m, p.multinomialCellProbability i)
      (multinomialMeasure m p) :=
    ⟨(measurable_pi_apply i).aemeasurable, map_eval_multinomialMeasure m p i⟩
  exact hcoord.fun_comp hX

/-- **Linear Expectation (`Lemma 2.3`, general random shift)**: for integrable random vectors
`X : Ω → EuclideanSpace ℝ ι` and `b : Ω → EuclideanSpace ℝ κ` on a probability space `P`, and
any matrix `A : Matrix κ ι ℝ`, `𝔼[A X + b] = A 𝔼[X] + 𝔼[b]`. -/
theorem integral_affine_euclidean_add {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : Integrable X P)
    (A : Matrix κ ι ℝ) {b : Ω → EuclideanSpace ℝ κ} (hb : Integrable b P) :
    ∫ ω, A.toEuclideanLin (X ω) + b ω ∂P =
      A.toEuclideanLin (∫ ω, X ω ∂P) + ∫ ω, b ω ∂P := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    A.toEuclideanLin.toContinuousLinearMap
  have hL_eq : ∀ x, L x = A.toEuclideanLin x := fun x ↦
    congrArg (fun f ↦ f x) (LinearMap.coe_toContinuousLinearMap' A.toEuclideanLin)
  have hL_int : Integrable (fun ω ↦ A.toEuclideanLin (X ω)) P := by
    simpa only [← hL_eq] using L.integrable_comp hX
  rw [integral_add hL_int hb]
  simp_rw [← hL_eq]
  rw [L.integral_comp_comm hX]

/-- **Linear Expectation (`Lemma 2.3`, deterministic shift)**: for an integrable random vector
`X : Ω → EuclideanSpace ℝ ι` on a probability space `P`, matrix `A : Matrix κ ι ℝ`, and constant
vector `b : EuclideanSpace ℝ κ`, `𝔼[A X + b] = A 𝔼[X] + b`. -/
theorem integral_affine_euclidean {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : Integrable X P)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    ∫ ω, A.toEuclideanLin (X ω) + b ∂P = A.toEuclideanLin (∫ ω, X ω ∂P) + b := by
  rw [integral_affine_euclidean_add hX A (integrable_const b), integral_const, probReal_univ,
    one_smul]

/-- **Linear Covariance Matrix (`Lemma 2.3`, general matrix-vector form)**: for a
square-integrable random vector `X : Ω → EuclideanSpace ℝ ι` on a probability space `P`, matrix
`A : Matrix κ ι ℝ`, and constant vector `b : EuclideanSpace ℝ κ`,
`covMatrix (P.map (A X + b)) = A * covMatrix (P.map X) * Aᵀ`. -/
theorem covMatrix_map_affine_euclidean {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Finite κ] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    covMatrix (P.map fun ω ↦ A.toEuclideanLin (X ω) + b) =
      A * covMatrix (P.map X) * Aᵀ := by
  let : Fintype κ := Fintype.ofFinite κ
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    A.toEuclideanLin.toContinuousLinearMap
  let Y : Ω → EuclideanSpace ℝ κ := fun ω ↦ A.toEuclideanLin (X ω) + b
  have hY_eq : Y = fun ω ↦ L (X ω) + b := by
    funext ω
    simp [Y, L, LinearMap.coe_toContinuousLinearMap']
  have hXaem : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hYaem : AEMeasurable Y P := by
    rw [hY_eq]
    exact (L.continuous.add continuous_const).measurable.comp_aemeasurable hXaem
  have hcoord_mem : ∀ j : ι, MemLp (fun ω ↦ X ω j) 2 P := fun j ↦ by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hprojκ : ∀ i : κ, AEStronglyMeasurable (fun z : EuclideanSpace ℝ κ ↦ z i) (P.map Y) :=
    fun i ↦ by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  have hprojι : ∀ i : ι, AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z i) (P.map X) :=
    fun i ↦ by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  ext r s
  change covMatrix (P.map Y) r s = (A * covMatrix (P.map X) * Aᵀ) r s
  rw [covMatrix_apply, covariance_map (hprojκ r) (hprojκ s) hYaem]
  have hYr : (fun ω ↦ Y ω r) = fun ω ↦ (∑ j : ι, A r j * X ω j) + b r := by
    ext ω
    simp [Y, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hYs : (fun ω ↦ Y ω s) = fun ω ↦ (∑ j : ι, A s j * X ω j) + b s := by
    ext ω
    simp [Y, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hr_mem : ∀ j : ι, MemLp (fun ω ↦ A r j * X ω j) 2 P :=
    fun j ↦ (hcoord_mem j).const_mul (A r j)
  have hs_mem : ∀ k : ι, MemLp (fun ω ↦ A s k * X ω k) 2 P :=
    fun k ↦ (hcoord_mem k).const_mul (A s k)
  have hr_int : Integrable (fun ω ↦ ∑ j : ι, A r j * X ω j) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hr_mem j).integrable one_le_two
  have hs_int : Integrable (fun ω ↦ ∑ k : ι, A s k * X ω k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hs_mem k).integrable one_le_two
  change cov[fun ω ↦ Y ω r, fun ω ↦ Y ω s; P] = _
  rw [hYr, hYs, covariance_add_const_left hr_int, covariance_add_const_right hs_int,
    covariance_fun_sum_fun_sum hr_mem hs_mem]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hcov : ∀ j k : ι, cov[fun ω ↦ X ω j, fun ω ↦ X ω k; P] = covMatrix (P.map X) j k := by
    intro j k
    rw [covMatrix_apply, covariance_map (hprojι j) (hprojι k) hXaem]
    rfl
  simp_rw [hcov]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Linear Expectation (`Lemma 2.3`, scalar form)**: for `X ~ M(m, p)`, weights `w : ι → ℝ`,
and shift `c : ℝ`, `𝔼[∑ i, w_i X_i + c] = (∑ i, w_i p_i) * m + c`. -/
theorem integral_linear_multinomialMeasure {ι : Type*} [Fintype ι] (m : ℕ)
    (p : StdSimplex NNReal ι) (w : ι → ℝ) (c : ℝ) :
    ∫ k : ι → ℕ, ((∑ i, w i * (k i : ℝ)) + c) ∂multinomialMeasure m p =
      (∑ i, w i * (p.weights i : ℝ)) * (m : ℝ) + c := by
  have := isProbabilityMeasure_multinomialMeasure m p
  have hint_coord : ∀ i : ι, Integrable (fun k : ι → ℕ ↦ w i * (k i : ℝ))
      (multinomialMeasure m p) :=
    fun i ↦ integrable_multinomialMeasure _ m p
  rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i)
      (integrable_const c),
    integral_finsetSum Finset.univ fun i _ ↦ hint_coord i, integral_const, probReal_univ,
    one_smul]
  simp_rw [integral_const_mul, integral_cast_apply_multinomialMeasure]
  rw [Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Linear Variance (`Lemma 2.3`, scalar form)**: for `X ~ M(m, p)`, weights `w : ι → ℝ`, and
shift `c : ℝ`, `Var(∑ i, w_i X_i + c) = (∑ i, w i ^ 2 * p_i - (∑ i, w_i p_i)²) * m`. -/
theorem variance_linear_multinomialMeasure {ι : Type*} [Fintype ι] (m : ℕ)
    (p : StdSimplex NNReal ι) (w : ι → ℝ) (c : ℝ) :
    Var[fun k : ι → ℕ ↦ (∑ i, w i * (k i : ℝ)) + c; multinomialMeasure m p] =
      (∑ i, w i ^ 2 * (p.weights i : ℝ) - (∑ i, w i * (p.weights i : ℝ)) ^ 2) * (m : ℝ) := by
  have := isProbabilityMeasure_multinomialMeasure m p
  have hmem : ∀ i : ι, MemLp (fun k : ι → ℕ ↦ w i * (k i : ℝ)) 2 (multinomialMeasure m p) :=
    fun i ↦ (memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_multinomialMeasure _ m p)
  rw [variance_add_const Measurable.of_discrete.aestronglyMeasurable,
    ← covariance_self Measurable.of_discrete.aemeasurable,
    covariance_fun_sum_fun_sum hmem hmem]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_cast_apply_multinomialMeasure]
  classical
  have hdiag : (∑ i : ι, ∑ j : ι, w i * (w j * ((m : ℝ) *
      ((if i = j then (p.weights i : ℝ) else 0) - (p.weights i : ℝ) * (p.weights j : ℝ))))) =
      (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) - (∑ i : ι, w i * (p.weights i : ℝ)) ^ 2) *
        (m : ℝ) := by
    have hsplit : ∀ i j : ι,
        w i * (w j * ((m : ℝ) *
          ((if i = j then (p.weights i : ℝ) else 0) - (p.weights i : ℝ) * (p.weights j : ℝ)))) =
        (if i = j then w i ^ 2 * (p.weights i : ℝ) * (m : ℝ) else 0) -
          (w i * (p.weights i : ℝ)) * (w j * (p.weights j : ℝ)) * (m : ℝ) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq, sub_mul]
  exact hdiag

/-! ### 3. Multinomial and Binomial Laws of `typeCount` and `typeOneCount`
(`Theorems 2.4 & 3.1`) -/

/-- Under `randomChainMeasure n p`, the attachment-type count vector `typeCount ω` has the
multinomial distribution `multinomialMeasure (n - 2) p` (`Theorem 3.1`). -/
theorem hasLaw_typeCount_multinomialMeasure {k : ℕ} (n : ℕ) (p : StdSimplex NNReal (Fin k)) :
    HasLaw (fun ω : Fin (n - 2) → Fin k ↦ typeCount ω)
      (multinomialMeasure (n - 2) p) (randomChainMeasure n p) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  have hfn : (fun ω : Fin (n - 2) → Fin k ↦ typeCount ω) =
      fun ω i ↦ (Finset.univ.filter fun j : Fin (n - 2) ↦ ω j = i).card := by
    funext ω i; exact typeCount_apply ω i
  rw [hfn, randomChainMeasure]
  simpa only [Fintype.card_fin] using
    map_card_filter_pi_categoricalMeasure (J := Fin (n - 2)) p

/-- Under `randomChainMeasure n p` (`[NeZero k]`), the type-1 attachment count `typeOneCount ω` has
the binomial distribution `Bin(n - 2, p_1)` (`Theorem 2.4`, `Corollaries 3.2–3.3`). -/
theorem hasLaw_typeOneCount_binomial {k : ℕ} [NeZero k] (n : ℕ)
    (p : StdSimplex NNReal (Fin k)) :
    HasLaw (fun ω : Fin (n - 2) → Fin k ↦ typeOneCount ω)
      Bin(n - 2, p.multinomialCellProbability 0) (randomChainMeasure n p) :=
  hasLaw_coord_of_hasLaw_multinomialMeasure (hasLaw_typeCount_multinomialMeasure n p) 0

/-- **Theorem 2.4 (3-type random polygonal chain)**: when `l ≥ 4` has `l / 2 = 3` (`l = 6` or
`l = 7`), `n ≥ 2`, and `p : StdSimplex NNReal (Fin 3)`, `SO_a(PC_n)` reduces to an affine
function of `X_1 ~ Bin(n - 2, p_1)` with exact expectation and variance. -/
theorem integral_generalSomborIndex_randomChain_three_types (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (hk : l / 2 = 3) (p : StdSimplex NNReal (Fin (l / 2))) (a : ℝ) :
    (∫ ω, (polygonalChainGraph l n hl ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      ((p.weights ⟨0, by omega⟩ : ℝ) * slopeCoeffA a + linearCoeffB l a) * ((n - 2 : ℕ) : ℝ) +
        (2 * linearCoeffB l a + constCoeffC a)) ∧
    (Var[fun ω ↦ (polygonalChainGraph l n hl ω).shiftedSomborIndex a; randomChainMeasure n p] =
      (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ))) := by
  have _ := hk
  let i₀ : Fin (l / 2) := ⟨0, by omega⟩
  have hlaw := hasLaw_typeCount_multinomialMeasure n p
  let f : (Fin (l / 2) → ℕ) → ℝ := fun k ↦
    slopeCoeffA a * (k i₀ : ℝ) + linearCoeffB l a * (n : ℝ) + constCoeffC a
  have hlin : (fun ω : Fin (n - 2) → Fin (l / 2) ↦
      (polygonalChainGraph l n hl ω).shiftedSomborIndex a) = f ∘ (fun ω ↦ typeCount ω) := by
    ext ω
    exact shiftedSomborIndex_polygonalChainGraph l n hl hn ω a
  have hint_map : ∫ k : Fin (l / 2) → ℕ, f k ∂((randomChainMeasure n p).map (fun ω ↦ typeCount ω)) =
      ∫ ω, f (typeCount ω) ∂randomChainMeasure n p :=
    integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  have hsum_form : f = fun k : Fin (l / 2) → ℕ ↦
      (∑ i : Fin (l / 2), (if i = i₀ then slopeCoeffA a else 0) * (k i : ℝ)) +
        (linearCoeffB l a * (n : ℝ) + constCoeffC a) := by
    ext k
    dsimp [f]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hlin, ← variance_map Measurable.of_discrete.aemeasurable hlaw.aemeasurable,
    Function.comp_def, ← hint_map, hlaw.map_eq, hsum_form]
  rw [integral_linear_multinomialMeasure, variance_linear_multinomialMeasure]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hn2]
  constructor <;> ring

/-! ### 4. General Expectation and Variance (`Theorem 4.1`) -/

/-- **Theorem 4.1 (General Expectation)**: for any `l ≥ 4`, `n ≥ 2`, and transition simplex `p`,
`𝔼[SO_a(PC_n)] = (∑ i, A_{i+1} p_{i+1}) (n - 2) + SO_a(PC_2)`. -/
theorem integral_generalSomborIndex_randomChain (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin (l / 2))) (a : ℝ) :
    ∫ ω, (polygonalChainGraph l n hl ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      (∑ i : Fin (l / 2), attachIncrement l a i * (p.weights i : ℝ)) * ((n - 2 : ℕ) : ℝ) +
        (polygonalChainGraph l 2 hl ![]).shiftedSomborIndex a := by
  have hlaw := hasLaw_typeCount_multinomialMeasure n p
  let f : (Fin (l / 2) → ℕ) → ℝ := fun k ↦
    (∑ i : Fin (l / 2), attachIncrement l a i * (k i : ℝ)) +
      (((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a +
        somborWeight33 a)
  have hlin : (fun ω : Fin (n - 2) → Fin (l / 2) ↦
      (polygonalChainGraph l n hl ω).shiftedSomborIndex a) = f ∘ (fun ω ↦ typeCount ω) := by
    ext ω
    exact shiftedSomborIndex_polygonalChainGraph_eq_sum l n hl hn ω a
  have hint_map : ∫ k : Fin (l / 2) → ℕ, f k ∂((randomChainMeasure n p).map (fun ω ↦ typeCount ω)) =
      ∫ ω, f (typeCount ω) ∂randomChainMeasure n p :=
    integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [hlin, Function.comp_def, ← hint_map, hlaw.map_eq, integral_linear_multinomialMeasure,
    shiftedSomborIndex_polygonalChainGraph_two]

/-- **Theorem 4.1 (General Variance)**: for any `l ≥ 4`, `n ≥ 2`, and transition simplex `p`,
`Var(SO_a(PC_n)) = (∑ i, A_{i+1}² p_{i+1} - (∑ i, A_{i+1} p_{i+1})²) (n - 2)`. -/
theorem variance_generalSomborIndex_randomChain (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin (l / 2))) (a : ℝ) :
    Var[fun ω ↦ (polygonalChainGraph l n hl ω).shiftedSomborIndex a; randomChainMeasure n p] =
      (∑ i : Fin (l / 2), (attachIncrement l a i) ^ 2 * (p.weights i : ℝ) -
        (∑ i : Fin (l / 2), attachIncrement l a i * (p.weights i : ℝ)) ^ 2) *
        ((n - 2 : ℕ) : ℝ) := by
  have hlaw := hasLaw_typeCount_multinomialMeasure n p
  have hlin : (fun ω : Fin (n - 2) → Fin (l / 2) ↦
      (polygonalChainGraph l n hl ω).shiftedSomborIndex a) =
      (fun k : Fin (l / 2) → ℕ ↦
        (∑ i : Fin (l / 2), attachIncrement l a i * (k i : ℝ)) +
          (((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a +
            somborWeight33 a)) ∘ (fun ω ↦ typeCount ω) := by
    ext ω
    exact shiftedSomborIndex_polygonalChainGraph_eq_sum l n hl hn ω a
  rw [hlin, ← variance_map Measurable.of_discrete.aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, variance_linear_multinomialMeasure]

/-- Closed-form two-parameter expectation for any `l ≥ 4`, `n ≥ 2`:
`𝔼[SO_a(PC_n)] = (p_1 A(a) + B(l, a)) n + (C(a) - 2 p_1 A(a))`. -/
theorem integral_generalSomborIndex_randomChain_eq (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin (l / 2))) (a : ℝ) :
    ∫ ω, (polygonalChainGraph l n hl ω).shiftedSomborIndex a ∂randomChainMeasure n p =
      ((p.weights ⟨0, by omega⟩ : ℝ) * slopeCoeffA a + linearCoeffB l a) * (n : ℝ) +
        (constCoeffC a - 2 * (p.weights ⟨0, by omega⟩ : ℝ) * slopeCoeffA a) := by
  let i₀ : Fin (l / 2) := ⟨0, by omega⟩
  have hlaw := hasLaw_typeCount_multinomialMeasure n p
  let f : (Fin (l / 2) → ℕ) → ℝ := fun k ↦
    (∑ i : Fin (l / 2), (if i = i₀ then slopeCoeffA a else 0) * (k i : ℝ)) +
      (linearCoeffB l a * (n : ℝ) + constCoeffC a)
  have hlin : (fun ω : Fin (n - 2) → Fin (l / 2) ↦
      (polygonalChainGraph l n hl ω).shiftedSomborIndex a) = f ∘ (fun ω ↦ typeCount ω) := by
    ext ω
    dsimp [f]
    rw [shiftedSomborIndex_polygonalChainGraph l n hl hn ω a]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hint_map : ∫ k : Fin (l / 2) → ℕ, f k ∂((randomChainMeasure n p).map (fun ω ↦ typeCount ω)) =
      ∫ ω, f (typeCount ω) ∂randomChainMeasure n p :=
    integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [hlin, Function.comp_def, ← hint_map, hlaw.map_eq, integral_linear_multinomialMeasure]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hn2]
  ring

/-- Closed-form two-parameter variance for any `l ≥ 4`, `n ≥ 2`:
`Var(SO_a(PC_n)) = A(a)² (n - 2) p_1 (1 - p_1)`. -/
theorem variance_generalSomborIndex_randomChain_eq (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin (l / 2))) (a : ℝ) :
    Var[fun ω ↦ (polygonalChainGraph l n hl ω).shiftedSomborIndex a; randomChainMeasure n p] =
      (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ)) := by
  let i₀ : Fin (l / 2) := ⟨0, by omega⟩
  have hlaw := hasLaw_typeCount_multinomialMeasure n p
  have hlin : (fun ω : Fin (n - 2) → Fin (l / 2) ↦
      (polygonalChainGraph l n hl ω).shiftedSomborIndex a) =
      (fun k : Fin (l / 2) → ℕ ↦
        (∑ i : Fin (l / 2), (if i = i₀ then slopeCoeffA a else 0) * (k i : ℝ)) +
          (linearCoeffB l a * (n : ℝ) + constCoeffC a)) ∘ (fun ω ↦ typeCount ω) := by
    ext ω
    rw [Function.comp_apply, shiftedSomborIndex_polygonalChainGraph l n hl hn ω a]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hlin, ← variance_map Measurable.of_discrete.aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, variance_linear_multinomialMeasure]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsq_sum : (∑ x : Fin (l / 2),
      (if x = i₀ then slopeCoeffA a else 0) ^ 2 * (p.weights x : ℝ)) =
      (slopeCoeffA a) ^ 2 * (p.weights i₀ : ℝ) := by
    have hpt : ∀ x : Fin (l / 2),
        (if x = i₀ then slopeCoeffA a else 0) ^ 2 * (p.weights x : ℝ) =
        if x = i₀ then (slopeCoeffA a) ^ 2 * (p.weights i₀ : ℝ) else 0 := by
      intro x
      by_cases hx : x = i₀
      · subst hx; simp
      · simp [hx]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsq_sum]
  ring

/-! ### 5. Repaired Specializations for `(2k + 1)`- and `2k`-Polygonal Chains
(`Corollaries 3.2–3.3`, `4.2–4.3`) -/

private lemma slopeCoeffA_zero : slopeCoeffA 0 = 5 * Real.sqrt 2 - 2 * Real.sqrt 13 := by
  rw [slopeCoeffA_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  norm_num
  ring

private lemma slopeCoeffA_one : slopeCoeffA 1 = 3 * Real.sqrt 2 - 2 * Real.sqrt 5 := by
  rw [slopeCoeffA_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  norm_num
  ring

private lemma constCoeffC_zero : constCoeffC 0 = 5 * Real.sqrt 2 - 4 * Real.sqrt 13 := by
  rw [constCoeffC_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  norm_num
  ring

private lemma constCoeffC_one : constCoeffC 1 = 2 * Real.sqrt 2 - 4 * Real.sqrt 5 := by
  rw [constCoeffC_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  norm_num
  ring

private lemma linearCoeffB_odd_zero (k : ℕ) (hk : 2 ≤ k) :
    linearCoeffB (2 * k + 1) 0 = (4 * (k : ℝ) - 3) * Real.sqrt 2 + 4 * Real.sqrt 13 := by
  rw [linearCoeffB_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  have hsub : ((2 * k + 1 - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]; norm_num; ring

private lemma linearCoeffB_odd_one (k : ℕ) (hk : 2 ≤ k) :
    linearCoeffB (2 * k + 1) 1 = (2 * (k : ℝ) - 1) * Real.sqrt 2 + 4 * Real.sqrt 5 := by
  rw [linearCoeffB_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  have hsub : ((2 * k + 1 - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]; norm_num; ring

private lemma linearCoeffB_even_zero (k : ℕ) (hk : 2 ≤ k) :
    linearCoeffB (2 * k) 0 = (4 * (k : ℝ) - 5) * Real.sqrt 2 + 4 * Real.sqrt 13 := by
  rw [linearCoeffB_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  have hsub : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]; norm_num; ring

private lemma linearCoeffB_even_one (k : ℕ) (hk : 2 ≤ k) :
    linearCoeffB (2 * k) 1 = (2 * (k : ℝ) - 2) * Real.sqrt 2 + 4 * Real.sqrt 5 := by
  rw [linearCoeffB_def, somborWeight22_def, somborWeight23_def, somborWeight33_def]
  have hsub : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]; norm_num; ring

/-- Exact expectation and variance of the ordinary Sombor index `SO(PC_n)` for a random
`(2k + 1)`-polygonal chain (`k ≥ 2`, `n ≥ 2`, repaired `Corollary 4.2`). -/
theorem integral_and_variance_somborIndex_oddPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin ((2 * k + 1) / 2))) :
    (∫ ω, (polygonalChainGraph (2 * k + 1) n (by omega) ω).somborIndex
        ∂randomChainMeasure n p =
      ((5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (p.weights ⟨0, by omega⟩ : ℝ) +
        (4 * (k : ℝ) - 3) * Real.sqrt 2 + 4 * Real.sqrt 13) * (n : ℝ) +
      ((4 * Real.sqrt 13 - 10 * Real.sqrt 2) * (p.weights ⟨0, by omega⟩ : ℝ) +
        5 * Real.sqrt 2 - 4 * Real.sqrt 13)) ∧
    (Var[fun ω ↦ (polygonalChainGraph (2 * k + 1) n (by omega) ω).somborIndex;
        randomChainMeasure n p] =
      (102 - 20 * Real.sqrt 26) * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ))) := by
  simp_rw [← shiftedSomborIndex_zero]
  rw [integral_generalSomborIndex_randomChain_eq (2 * k + 1) n (by omega) hn p 0,
    variance_generalSomborIndex_randomChain_eq (2 * k + 1) n (by omega) hn p 0,
    slopeCoeffA_zero, linearCoeffB_odd_zero k hk, constCoeffC_zero]
  have hsq : (5 * Real.sqrt 2 - 2 * Real.sqrt 13) ^ 2 = 102 - 20 * Real.sqrt 26 := by
    have h26 : Real.sqrt 2 * Real.sqrt 13 = Real.sqrt 26 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc (5 * Real.sqrt 2 - 2 * Real.sqrt 13) ^ 2
        = 25 * (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 13) ^ 2 -
            20 * (Real.sqrt 2 * Real.sqrt 13) := by ring
      _ = 25 * 2 + 4 * 13 - 20 * Real.sqrt 26 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h26]
      _ = 102 - 20 * Real.sqrt 26 := by ring
  rw [hsq]
  constructor <;> ring

/-- Exact expectation and variance of the reduced Sombor index `SO_red(PC_n)` for a random
`(2k + 1)`-polygonal chain (`k ≥ 2`, `n ≥ 2`, repaired `Corollary 4.2`). -/
theorem integral_and_variance_reducedSomborIndex_oddPolygonalChain (k n : ℕ) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (p : StdSimplex NNReal (Fin ((2 * k + 1) / 2))) :
    (∫ ω, (polygonalChainGraph (2 * k + 1) n (by omega) ω).reducedSomborIndex
        ∂randomChainMeasure n p =
      ((3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (p.weights ⟨0, by omega⟩ : ℝ) +
        (2 * (k : ℝ) - 1) * Real.sqrt 2 + 4 * Real.sqrt 5) * (n : ℝ) +
      ((4 * Real.sqrt 5 - 6 * Real.sqrt 2) * (p.weights ⟨0, by omega⟩ : ℝ) +
        2 * Real.sqrt 2 - 4 * Real.sqrt 5)) ∧
    (Var[fun ω ↦ (polygonalChainGraph (2 * k + 1) n (by omega) ω).reducedSomborIndex;
        randomChainMeasure n p] =
      (38 - 12 * Real.sqrt 10) * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ))) := by
  simp_rw [reducedSomborIndex_def]
  rw [integral_generalSomborIndex_randomChain_eq (2 * k + 1) n (by omega) hn p 1,
    variance_generalSomborIndex_randomChain_eq (2 * k + 1) n (by omega) hn p 1,
    slopeCoeffA_one, linearCoeffB_odd_one k hk, constCoeffC_one]
  have hsq : (3 * Real.sqrt 2 - 2 * Real.sqrt 5) ^ 2 = 38 - 12 * Real.sqrt 10 := by
    have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc (3 * Real.sqrt 2 - 2 * Real.sqrt 5) ^ 2
        = 9 * (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 5) ^ 2 -
            12 * (Real.sqrt 2 * Real.sqrt 5) := by ring
      _ = 9 * 2 + 4 * 5 - 12 * Real.sqrt 10 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h10]
      _ = 38 - 12 * Real.sqrt 10 := by ring
  rw [hsq]
  constructor <;> ring

/-- Exact expectation and variance of the ordinary Sombor index `SO(PC_n)` for a random
`2k`-polygonal chain (`k ≥ 2`, `n ≥ 2`, repaired `Corollary 4.3`). -/
theorem integral_and_variance_somborIndex_evenPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin ((2 * k) / 2))) :
    (∫ ω, (polygonalChainGraph (2 * k) n (by omega) ω).somborIndex
        ∂randomChainMeasure n p =
      ((5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (p.weights ⟨0, by omega⟩ : ℝ) +
        (4 * (k : ℝ) - 5) * Real.sqrt 2 + 4 * Real.sqrt 13) * (n : ℝ) +
      ((4 * Real.sqrt 13 - 10 * Real.sqrt 2) * (p.weights ⟨0, by omega⟩ : ℝ) +
        5 * Real.sqrt 2 - 4 * Real.sqrt 13)) ∧
    (Var[fun ω ↦ (polygonalChainGraph (2 * k) n (by omega) ω).somborIndex;
        randomChainMeasure n p] =
      (102 - 20 * Real.sqrt 26) * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ))) := by
  simp_rw [← shiftedSomborIndex_zero]
  rw [integral_generalSomborIndex_randomChain_eq (2 * k) n (by omega) hn p 0,
    variance_generalSomborIndex_randomChain_eq (2 * k) n (by omega) hn p 0,
    slopeCoeffA_zero, linearCoeffB_even_zero k hk, constCoeffC_zero]
  have hsq : (5 * Real.sqrt 2 - 2 * Real.sqrt 13) ^ 2 = 102 - 20 * Real.sqrt 26 := by
    have h26 : Real.sqrt 2 * Real.sqrt 13 = Real.sqrt 26 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc (5 * Real.sqrt 2 - 2 * Real.sqrt 13) ^ 2
        = 25 * (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 13) ^ 2 -
            20 * (Real.sqrt 2 * Real.sqrt 13) := by ring
      _ = 25 * 2 + 4 * 13 - 20 * Real.sqrt 26 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h26]
      _ = 102 - 20 * Real.sqrt 26 := by ring
  rw [hsq]
  constructor <;> ring

/-- Exact expectation and variance of the reduced Sombor index `SO_red(PC_n)` for a random
`2k`-polygonal chain (`k ≥ 2`, `n ≥ 2`, repaired `Corollary 4.3`). -/
theorem integral_and_variance_reducedSomborIndex_evenPolygonalChain (k n : ℕ) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (p : StdSimplex NNReal (Fin ((2 * k) / 2))) :
    (∫ ω, (polygonalChainGraph (2 * k) n (by omega) ω).reducedSomborIndex
        ∂randomChainMeasure n p =
      ((3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (p.weights ⟨0, by omega⟩ : ℝ) +
        (2 * (k : ℝ) - 2) * Real.sqrt 2 + 4 * Real.sqrt 5) * (n : ℝ) +
      ((4 * Real.sqrt 5 - 6 * Real.sqrt 2) * (p.weights ⟨0, by omega⟩ : ℝ) +
        2 * Real.sqrt 2 - 4 * Real.sqrt 5)) ∧
    (Var[fun ω ↦ (polygonalChainGraph (2 * k) n (by omega) ω).reducedSomborIndex;
        randomChainMeasure n p] =
      (38 - 12 * Real.sqrt 10) * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ))) := by
  simp_rw [reducedSomborIndex_def]
  rw [integral_generalSomborIndex_randomChain_eq (2 * k) n (by omega) hn p 1,
    variance_generalSomborIndex_randomChain_eq (2 * k) n (by omega) hn p 1,
    slopeCoeffA_one, linearCoeffB_even_one k hk, constCoeffC_one]
  have hsq : (3 * Real.sqrt 2 - 2 * Real.sqrt 5) ^ 2 = 38 - 12 * Real.sqrt 10 := by
    have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc (3 * Real.sqrt 2 - 2 * Real.sqrt 5) ^ 2
        = 9 * (Real.sqrt 2) ^ 2 + 4 * (Real.sqrt 5) ^ 2 -
            12 * (Real.sqrt 2 * Real.sqrt 5) := by ring
      _ = 9 * 2 + 4 * 5 - 12 * Real.sqrt 10 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h10]
      _ = 38 - 12 * Real.sqrt 10 := by ring
  rw [hsq]
  constructor <;> ring

/-- Exact average degree of any `l`-polygonal chain (`l ≥ 4`, `n ≥ 1`):
`2 |E(PC_n)| / |V(PC_n)| = (2 * (n * l + (n - 1))) / (n * l)`. -/
theorem averageDegree_polygonalChainGraph (l n : ℕ) (hl : 4 ≤ l) (hn : 1 ≤ n)
    (ω : Fin (n - 2) → Fin (l / 2)) :
    2 * ((polygonalChainGraph l n hl ω).edgeFinset.card : ℝ) /
      (Fintype.card (Fin n × Fin l) : ℝ) =
      2 * ((n * l + (n - 1) : ℕ) : ℝ) / ((n * l : ℕ) : ℝ) := by
  rw [card_edges_polygonalChainGraph l n hl hn ω, card_vertices_polygonalChainGraph l n]

/-- Exact expectation and variance of the average Sombor index `SO_avr(PC_n)` for any
`l`-polygonal chain (`l ≥ 4`, `n ≥ 2`), obtained by evaluating `generalSomborIndex` at the
constant average degree `a_avr(l, n) = 2 (n l + n - 1) / (n l)` (`Corollaries 4.2–4.3`). -/
theorem integral_and_variance_averageSomborIndex_randomChain (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (p : StdSimplex NNReal (Fin (l / 2))) :
    let aAvg : ℝ := 2 * ((n * l + (n - 1) : ℕ) : ℝ) / ((n * l : ℕ) : ℝ)
    (∫ ω, (polygonalChainGraph l n hl ω).averageSomborIndex ∂randomChainMeasure n p =
      ((p.weights ⟨0, by omega⟩ : ℝ) * slopeCoeffA aAvg + linearCoeffB l aAvg) * (n : ℝ) +
        (constCoeffC aAvg - 2 * (p.weights ⟨0, by omega⟩ : ℝ) * slopeCoeffA aAvg)) ∧
    (Var[fun ω ↦ (polygonalChainGraph l n hl ω).averageSomborIndex; randomChainMeasure n p] =
      (slopeCoeffA aAvg) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights ⟨0, by omega⟩ : ℝ) * (1 - (p.weights ⟨0, by omega⟩ : ℝ))) := by
  intro aAvg
  have hav : ∀ ω, (polygonalChainGraph l n hl ω).averageSomborIndex =
      (polygonalChainGraph l n hl ω).shiftedSomborIndex aAvg := by
    intro ω
    rw [averageSomborIndex_eq, averageDegree_polygonalChainGraph l n hl (by omega) ω]
  simp_rw [hav]
  exact ⟨integral_generalSomborIndex_randomChain_eq l n hl hn p aAvg,
    variance_generalSomborIndex_randomChain_eq l n hl hn p aAvg⟩

/-- Exact deterministic ordinary Sombor index `SO(PC_n)` for a `(2k + 1)`-polygonal chain
(`k ≥ 2`, `n ≥ 2`, repaired `Corollary 3.2`). -/
theorem somborIndex_oddPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin ((2 * k + 1) / 2)) :
    (polygonalChainGraph (2 * k + 1) n (by omega) ω).somborIndex =
      (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (typeCount ω ⟨0, by omega⟩ : ℝ) +
        ((4 * (k : ℝ) - 3) * Real.sqrt 2 + 4 * Real.sqrt 13) * (n : ℝ) +
        (5 * Real.sqrt 2 - 4 * Real.sqrt 13) := by
  rw [← shiftedSomborIndex_zero,
    shiftedSomborIndex_polygonalChainGraph (2 * k + 1) n (by omega) hn ω 0,
    slopeCoeffA_zero, linearCoeffB_odd_zero k hk, constCoeffC_zero]

/-- Exact deterministic reduced Sombor index `SO_red(PC_n)` for a `(2k + 1)`-polygonal chain
(`k ≥ 2`, `n ≥ 2`, repaired `Corollary 3.2`). -/
theorem reducedSomborIndex_oddPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin ((2 * k + 1) / 2)) :
    (polygonalChainGraph (2 * k + 1) n (by omega) ω).reducedSomborIndex =
      (3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (typeCount ω ⟨0, by omega⟩ : ℝ) +
        ((2 * (k : ℝ) - 1) * Real.sqrt 2 + 4 * Real.sqrt 5) * (n : ℝ) +
        (2 * Real.sqrt 2 - 4 * Real.sqrt 5) := by
  rw [reducedSomborIndex_def,
    shiftedSomborIndex_polygonalChainGraph (2 * k + 1) n (by omega) hn ω 1,
    slopeCoeffA_one, linearCoeffB_odd_one k hk, constCoeffC_one]

/-- Exact deterministic ordinary Sombor index `SO(PC_n)` for a `2k`-polygonal chain
(`k ≥ 2`, `n ≥ 2`, repaired `Corollary 3.3`). -/
theorem somborIndex_evenPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin ((2 * k) / 2)) :
    (polygonalChainGraph (2 * k) n (by omega) ω).somborIndex =
      (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (typeCount ω ⟨0, by omega⟩ : ℝ) +
        ((4 * (k : ℝ) - 5) * Real.sqrt 2 + 4 * Real.sqrt 13) * (n : ℝ) +
        (5 * Real.sqrt 2 - 4 * Real.sqrt 13) := by
  rw [← shiftedSomborIndex_zero,
    shiftedSomborIndex_polygonalChainGraph (2 * k) n (by omega) hn ω 0,
    slopeCoeffA_zero, linearCoeffB_even_zero k hk, constCoeffC_zero]

/-- Exact deterministic reduced Sombor index `SO_red(PC_n)` for a `2k`-polygonal chain
(`k ≥ 2`, `n ≥ 2`, repaired `Corollary 3.3`). -/
theorem reducedSomborIndex_evenPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin ((2 * k) / 2)) :
    (polygonalChainGraph (2 * k) n (by omega) ω).reducedSomborIndex =
      (3 * Real.sqrt 2 - 2 * Real.sqrt 5) * (typeCount ω ⟨0, by omega⟩ : ℝ) +
        ((2 * (k : ℝ) - 2) * Real.sqrt 2 + 4 * Real.sqrt 5) * (n : ℝ) +
        (2 * Real.sqrt 2 - 4 * Real.sqrt 5) := by
  rw [reducedSomborIndex_def,
    shiftedSomborIndex_polygonalChainGraph (2 * k) n (by omega) hn ω 1,
    slopeCoeffA_one, linearCoeffB_even_one k hk, constCoeffC_one]

private lemma odd_avg_radicand_nonneg (k n : ℕ) :
    0 ≤ 4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
      8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8 := by
  have hid :
      4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
        8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8 =
      (2 * (n : ℝ) - 2) ^ 2 + (2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) ^ 2 := by ring
  rw [hid]
  positivity

private lemma odd_avg_weights (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    let aAvg : ℝ := 2 * ((n * (2 * k + 1) + (n - 1) : ℕ) : ℝ) / ((n * (2 * k + 1) : ℕ) : ℝ)
    let d : ℝ := (n : ℝ) * (2 * (k : ℝ) + 1)
    let mu1 : ℝ := Real.sqrt (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
      8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8)
    somborWeight22 aAvg = Real.sqrt 2 * ((2 * (n : ℝ) - 2) / d) ∧
    somborWeight33 aAvg = Real.sqrt 2 * ((2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d) ∧
    somborWeight23 aAvg = mu1 / d := by
  intro aAvg d mu1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := by positivity
  have haAvg : aAvg = (4 * (n : ℝ) * (k : ℝ) + 4 * (n : ℝ) - 2) / d := by
    dsimp [aAvg, d]
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have h2 : 2 - aAvg = (2 - 2 * (n : ℝ)) / d := by
    rw [haAvg]
    field_simp [hd.ne']
    ring
  have h3 : 3 - aAvg = (2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d := by
    rw [haAvg]
    field_simp [hd.ne']
    ring
  have h2_le : 2 - aAvg ≤ 0 := by
    rw [h2]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have h3_ge : 0 ≤ 3 - aAvg := by
    rw [h3]
    refine div_nonneg ?_ hd.le
    nlinarith
  have hw22 : somborWeight22 aAvg = Real.sqrt 2 * ((2 * (n : ℝ) - 2) / d) := by
    rw [somborWeight22_def, abs_of_nonpos h2_le, h2]
    ring
  have hw33 : somborWeight33 aAvg = Real.sqrt 2 * ((2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d) := by
    rw [somborWeight33_def, abs_of_nonneg h3_ge, h3]
  have hw23 : somborWeight23 aAvg = mu1 / d := by
    rw [somborWeight23_def]
    have hrad : 2 * aAvg ^ 2 - 10 * aAvg + 13 =
        (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
          8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8) / d ^ 2 := by
      have hid : 2 * aAvg ^ 2 - 10 * aAvg + 13 = (2 - aAvg) ^ 2 + (3 - aAvg) ^ 2 := by ring
      rw [hid, h2, h3]
      field_simp [hd.ne']
      ring
    rw [hrad, Real.sqrt_div (odd_avg_radicand_nonneg k n), Real.sqrt_sq hd.le]
  exact ⟨hw22, hw33, hw23⟩

private lemma even_avg_radicand_nonneg (k n : ℕ) :
    0 ≤ (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
      2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2 := by
  have hid :
      (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
        2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2 =
      ((n : ℝ) - 1) ^ 2 + ((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) ^ 2 := by ring
  rw [hid]
  positivity

private lemma even_avg_weights (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    let aAvg : ℝ := 2 * ((n * (2 * k) + (n - 1) : ℕ) : ℝ) / ((n * (2 * k) : ℕ) : ℝ)
    let d : ℝ := (n : ℝ) * (k : ℝ)
    let mu2 : ℝ := Real.sqrt ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
      2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2)
    somborWeight22 aAvg = Real.sqrt 2 * (((n : ℝ) - 1) / d) ∧
    somborWeight33 aAvg = Real.sqrt 2 * (((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d) ∧
    somborWeight23 aAvg = mu2 / d := by
  intro aAvg d mu2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := by positivity
  have haAvg : aAvg = (2 * (n : ℝ) * (k : ℝ) + (n : ℝ) - 1) / d := by
    dsimp [aAvg, d]
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    field_simp [hd.ne']
    ring
  have h2 : 2 - aAvg = (1 - (n : ℝ)) / d := by
    rw [haAvg]
    field_simp [hd.ne']
    ring
  have h3 : 3 - aAvg = ((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d := by
    rw [haAvg]
    field_simp [hd.ne']
    ring
  have h2_le : 2 - aAvg ≤ 0 := by
    rw [h2]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have h3_ge : 0 ≤ 3 - aAvg := by
    rw [h3]
    refine div_nonneg ?_ hd.le
    nlinarith
  have hw22 : somborWeight22 aAvg = Real.sqrt 2 * (((n : ℝ) - 1) / d) := by
    rw [somborWeight22_def, abs_of_nonpos h2_le, h2]
    ring
  have hw33 : somborWeight33 aAvg = Real.sqrt 2 * (((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d) := by
    rw [somborWeight33_def, abs_of_nonneg h3_ge, h3]
  have hw23 : somborWeight23 aAvg = mu2 / d := by
    rw [somborWeight23_def]
    have hrad : 2 * aAvg ^ 2 - 10 * aAvg + 13 =
        ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
          2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2) / d ^ 2 := by
      have hid : 2 * aAvg ^ 2 - 10 * aAvg + 13 = (2 - aAvg) ^ 2 + (3 - aAvg) ^ 2 := by ring
      rw [hid, h2, h3]
      field_simp [hd.ne']
      ring
    rw [hrad, Real.sqrt_div (even_avg_radicand_nonneg k n), Real.sqrt_sq hd.le]
  exact ⟨hw22, hw33, hw23⟩

/-- Exact deterministic average Sombor index `SO_avr(PC_n)` for a `(2k + 1)`-polygonal chain
(`k ≥ 2`, `n ≥ 2`, repaired `Corollary 3.2`). -/
theorem averageSomborIndex_oddPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin ((2 * k + 1) / 2)) :
    let d : ℝ := (n : ℝ) * (2 * (k : ℝ) + 1)
    let mu1 : ℝ := Real.sqrt (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
      8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8)
    let A1 : ℝ := (Real.sqrt 2 * d - 2 * mu1) / d
    let B1 : ℝ := (Real.sqrt 2 * (6 * (n : ℝ) * (k : ℝ) - 7 * (n : ℝ) - 4 * (k : ℝ) + 8) +
      4 * mu1) / d
    let C1 : ℝ := (Real.sqrt 2 * (-2 * (n : ℝ) * (k : ℝ) + 9 * (n : ℝ) - 10) - 4 * mu1) / d
    (polygonalChainGraph (2 * k + 1) n (by omega) ω).averageSomborIndex =
      A1 * (typeCount ω ⟨0, by omega⟩ : ℝ) + B1 * (n : ℝ) + C1 := by
  intro d mu1 A1 B1 C1
  let aAvg : ℝ := 2 * ((n * (2 * k + 1) + (n - 1) : ℕ) : ℝ) / ((n * (2 * k + 1) : ℕ) : ℝ)
  have hav : (polygonalChainGraph (2 * k + 1) n (by omega) ω).averageSomborIndex =
      (polygonalChainGraph (2 * k + 1) n (by omega) ω).shiftedSomborIndex aAvg := by
    rw [averageSomborIndex_eq, averageDegree_polygonalChainGraph (2 * k + 1) n (by omega)
      (by omega) ω]
  rw [hav, shiftedSomborIndex_polygonalChainGraph (2 * k + 1) n (by omega) hn ω aAvg,
    slopeCoeffA_def, linearCoeffB_def, constCoeffC_def]
  obtain ⟨hw22, hw33, hw23⟩ := odd_avg_weights k n hk hn
  have hw22' : somborWeight22 aAvg = Real.sqrt 2 * ((2 * (n : ℝ) - 2) / d) := hw22
  have hw33' : somborWeight33 aAvg =
      Real.sqrt 2 * ((2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d) := hw33
  have hw23' : somborWeight23 aAvg = mu1 / d := hw23
  rw [hw22', hw33', hw23']
  have hsub : ((2 * k + 1 - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]
  have hd : d ≠ 0 := by dsimp [d]; positivity
  dsimp [A1, B1, C1, d]
  field_simp [hd]
  ring

/-- Exact deterministic average Sombor index `SO_avr(PC_n)` for a `2k`-polygonal chain
(`k ≥ 2`, `n ≥ 2`, repaired `Corollary 3.3`). -/
theorem averageSomborIndex_evenPolygonalChain (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin ((2 * k) / 2)) :
    let d : ℝ := (n : ℝ) * (k : ℝ)
    let mu2 : ℝ := Real.sqrt ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
      2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2)
    let A2 : ℝ := (Real.sqrt 2 * d - 2 * mu2) / d
    let B2 : ℝ := (Real.sqrt 2 * (3 * (n : ℝ) * (k : ℝ) - 5 * (n : ℝ) - 2 * (k : ℝ) + 5) +
      4 * mu2) / d
    let C2 : ℝ := (Real.sqrt 2 * (-(n : ℝ) * (k : ℝ) + 5 * (n : ℝ) - 5) - 4 * mu2) / d
    (polygonalChainGraph (2 * k) n (by omega) ω).averageSomborIndex =
      A2 * (typeCount ω ⟨0, by omega⟩ : ℝ) + B2 * (n : ℝ) + C2 := by
  intro d mu2 A2 B2 C2
  let aAvg : ℝ := 2 * ((n * (2 * k) + (n - 1) : ℕ) : ℝ) / ((n * (2 * k) : ℕ) : ℝ)
  have hav : (polygonalChainGraph (2 * k) n (by omega) ω).averageSomborIndex =
      (polygonalChainGraph (2 * k) n (by omega) ω).shiftedSomborIndex aAvg := by
    rw [averageSomborIndex_eq, averageDegree_polygonalChainGraph (2 * k) n (by omega)
      (by omega) ω]
  rw [hav, shiftedSomborIndex_polygonalChainGraph (2 * k) n (by omega) hn ω aAvg,
    slopeCoeffA_def, linearCoeffB_def, constCoeffC_def]
  obtain ⟨hw22, hw33, hw23⟩ := even_avg_weights k n hk hn
  have hw22' : somborWeight22 aAvg = Real.sqrt 2 * (((n : ℝ) - 1) / d) := hw22
  have hw33' : somborWeight33 aAvg =
      Real.sqrt 2 * (((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d) := hw33
  have hw23' : somborWeight23 aAvg = mu2 / d := hw23
  rw [hw22', hw33', hw23']
  have hsub : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]
  have hd : d ≠ 0 := by dsimp [d]; positivity
  dsimp [A2, B2, C2, d]
  field_simp [hd]
  ring

/-- Exact closed-form rational-radical expectation and variance of `SO_avr(PC_n)` for a random
`(2k + 1)`-polygonal chain (`k ≥ 2`, `n ≥ 2`, repaired `Corollary 4.2`). -/
theorem integral_and_variance_averageSomborIndex_oddPolygonalChain (k n : ℕ) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (p : StdSimplex NNReal (Fin ((2 * k + 1) / 2))) :
    let p1 : ℝ := (p.weights ⟨0, by omega⟩ : ℝ)
    let d : ℝ := (n : ℝ) * (2 * (k : ℝ) + 1)
    let mu1 : ℝ := Real.sqrt (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
      8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8)
    let M1 : ℝ := (Real.sqrt 2 * (p1 * d + 6 * (n : ℝ) * (k : ℝ) - 7 * (n : ℝ) -
      4 * (k : ℝ) + 8) + (4 - 2 * p1) * mu1) / d
    let N1 : ℝ := (Real.sqrt 2 * (-2 * p1 * d - 2 * (n : ℝ) * (k : ℝ) + 9 * (n : ℝ) - 10) +
      (4 * p1 - 4) * mu1) / d
    let sigmaTilde : ℝ := (24 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 8 * (n : ℝ) ^ 2 * (k : ℝ) +
      32 * (n : ℝ) * (k : ℝ) + 22 * (n : ℝ) ^ 2 - 48 * (n : ℝ) + 32 -
      4 * Real.sqrt 2 * d * mu1) / d ^ 2
    (∫ ω, (polygonalChainGraph (2 * k + 1) n (by omega) ω).averageSomborIndex
        ∂randomChainMeasure n p = M1 * (n : ℝ) + N1) ∧
    (Var[fun ω ↦ (polygonalChainGraph (2 * k + 1) n (by omega) ω).averageSomborIndex;
        randomChainMeasure n p] =
      sigmaTilde * ((n - 2 : ℕ) : ℝ) * p1 * (1 - p1)) := by
  intro p1 d mu1 M1 N1 sigmaTilde
  have hbase := integral_and_variance_averageSomborIndex_randomChain (2 * k + 1) n (by omega) hn p
  let aAvg : ℝ := 2 * ((n * (2 * k + 1) + (n - 1) : ℕ) : ℝ) / ((n * (2 * k + 1) : ℕ) : ℝ)
  obtain ⟨hw22, hw33, hw23⟩ := odd_avg_weights k n hk hn
  have hw22' : somborWeight22 aAvg = Real.sqrt 2 * ((2 * (n : ℝ) - 2) / d) := hw22
  have hw33' : somborWeight33 aAvg =
      Real.sqrt 2 * ((2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d) := hw33
  have hw23' : somborWeight23 aAvg = mu1 / d := hw23
  have hsub : ((2 * k + 1 - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hmu1_sq : mu1 ^ 2 = 4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
      8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8 :=
    Real.sq_sqrt (odd_avg_radicand_nonneg k n)
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [hbase.1, slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, hw22', hw33', hw23', hsub]
    dsimp [p1, M1, N1, d]
    field_simp [hd]
    ring
  · rw [hbase.2, slopeCoeffA_def, hw22', hw33', hw23']
    have hA_sq : (Real.sqrt 2 * ((2 * (n : ℝ) - 2) / d) +
        Real.sqrt 2 * ((2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d) -
        2 * (mu1 / d)) ^ 2 = sigmaTilde := by
      have hlin : Real.sqrt 2 * ((2 * (n : ℝ) - 2) / d) +
          Real.sqrt 2 * ((2 * (n : ℝ) * (k : ℝ) - (n : ℝ) + 2) / d) -
          2 * (mu1 / d) = (Real.sqrt 2 * d - 2 * mu1) / d := by
        dsimp [d]
        field_simp [hd]
        ring
      rw [hlin, div_pow]
      dsimp [sigmaTilde]
      have hnum : (Real.sqrt 2 * d - 2 * mu1) ^ 2 =
          24 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 8 * (n : ℝ) ^ 2 * (k : ℝ) +
            32 * (n : ℝ) * (k : ℝ) + 22 * (n : ℝ) ^ 2 - 48 * (n : ℝ) + 32 -
            4 * Real.sqrt 2 * d * mu1 := by
        calc (Real.sqrt 2 * d - 2 * mu1) ^ 2
            = Real.sqrt 2 ^ 2 * d ^ 2 + 4 * mu1 ^ 2 - 4 * Real.sqrt 2 * d * mu1 := by ring
          _ = 2 * d ^ 2 + 4 * (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 * (k : ℝ) +
                8 * (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 8) -
                4 * Real.sqrt 2 * d * mu1 := by rw [h2_sq, hmu1_sq]
          _ = 24 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 8 * (n : ℝ) ^ 2 * (k : ℝ) +
                32 * (n : ℝ) * (k : ℝ) + 22 * (n : ℝ) ^ 2 - 48 * (n : ℝ) + 32 -
                4 * Real.sqrt 2 * d * mu1 := by dsimp [d]; ring
      rw [hnum]
    rw [hA_sq]

/-- Exact closed-form rational-radical expectation and variance of `SO_avr(PC_n)` for a random
`2k`-polygonal chain (`k ≥ 2`, `n ≥ 2`, repaired `Corollary 4.3`). -/
theorem integral_and_variance_averageSomborIndex_evenPolygonalChain (k n : ℕ) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (p : StdSimplex NNReal (Fin ((2 * k) / 2))) :
    let p1 : ℝ := (p.weights ⟨0, by omega⟩ : ℝ)
    let d : ℝ := (n : ℝ) * (k : ℝ)
    let mu2 : ℝ := Real.sqrt ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
      2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2)
    let M2 : ℝ := (Real.sqrt 2 * (p1 * d + 3 * (n : ℝ) * (k : ℝ) - 5 * (n : ℝ) -
      2 * (k : ℝ) + 5) + (4 - 2 * p1) * mu2) / d
    let N2 : ℝ := (Real.sqrt 2 * (-2 * p1 * d - (n : ℝ) * (k : ℝ) + 5 * (n : ℝ) - 5) +
      (4 * p1 - 4) * mu2) / d
    let sigmaTilde : ℝ := (6 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 8 * (n : ℝ) ^ 2 * (k : ℝ) +
      8 * (n : ℝ) * (k : ℝ) + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 8 -
      4 * Real.sqrt 2 * d * mu2) / d ^ 2
    (∫ ω, (polygonalChainGraph (2 * k) n (by omega) ω).averageSomborIndex
        ∂randomChainMeasure n p = M2 * (n : ℝ) + N2) ∧
    (Var[fun ω ↦ (polygonalChainGraph (2 * k) n (by omega) ω).averageSomborIndex;
        randomChainMeasure n p] =
      sigmaTilde * ((n - 2 : ℕ) : ℝ) * p1 * (1 - p1)) := by
  intro p1 d mu2 M2 N2 sigmaTilde
  have hbase := integral_and_variance_averageSomborIndex_randomChain (2 * k) n (by omega) hn p
  let aAvg : ℝ := 2 * ((n * (2 * k) + (n - 1) : ℕ) : ℝ) / ((n * (2 * k) : ℕ) : ℝ)
  obtain ⟨hw22, hw33, hw23⟩ := even_avg_weights k n hk hn
  have hw22' : somborWeight22 aAvg = Real.sqrt 2 * (((n : ℝ) - 1) / d) := hw22
  have hw33' : somborWeight33 aAvg =
      Real.sqrt 2 * (((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d) := hw33
  have hw23' : somborWeight23 aAvg = mu2 / d := hw23
  have hsub : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hmu2_sq : mu2 ^ 2 = (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
      2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2 :=
    Real.sq_sqrt (even_avg_radicand_nonneg k n)
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [hbase.1, slopeCoeffA_def, linearCoeffB_def, constCoeffC_def, hw22', hw33', hw23', hsub]
    dsimp [p1, M2, N2, d]
    field_simp [hd]
    ring
  · rw [hbase.2, slopeCoeffA_def, hw22', hw33', hw23']
    have hA_sq : (Real.sqrt 2 * (((n : ℝ) - 1) / d) +
        Real.sqrt 2 * (((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d) -
        2 * (mu2 / d)) ^ 2 = sigmaTilde := by
      have hlin : Real.sqrt 2 * (((n : ℝ) - 1) / d) +
          Real.sqrt 2 * (((n : ℝ) * (k : ℝ) - (n : ℝ) + 1) / d) -
          2 * (mu2 / d) = (Real.sqrt 2 * d - 2 * mu2) / d := by
        dsimp [d]
        field_simp [hd]
        ring
      rw [hlin, div_pow]
      dsimp [sigmaTilde]
      have hnum : (Real.sqrt 2 * d - 2 * mu2) ^ 2 =
          6 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 8 * (n : ℝ) ^ 2 * (k : ℝ) +
            8 * (n : ℝ) * (k : ℝ) + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 8 -
            4 * Real.sqrt 2 * d * mu2 := by
        calc (Real.sqrt 2 * d - 2 * mu2) ^ 2
            = Real.sqrt 2 ^ 2 * d ^ 2 + 4 * mu2 ^ 2 - 4 * Real.sqrt 2 * d * mu2 := by ring
          _ = 2 * d ^ 2 + 4 * ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * (k : ℝ) +
                2 * (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2) -
                4 * Real.sqrt 2 * d * mu2 := by rw [h2_sq, hmu2_sq]
          _ = 6 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 8 * (n : ℝ) ^ 2 * (k : ℝ) +
                8 * (n : ℝ) * (k : ℝ) + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 8 -
                4 * Real.sqrt 2 * d * mu2 := by dsimp [d]; ring
      rw [hnum]
    rw [hA_sq]

end Papers.arxiv_2210_12726
