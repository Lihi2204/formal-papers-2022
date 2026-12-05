module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasrin Bayat, Qifeng Li, Joon-Hyuk Park,
   "Stochastic Economic Dispatch Considering Demand Response and Endogenous Uncertainty",
   arXiv:2212.09160 (v1), https://arxiv.org/abs/2212.09160. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Economic Dispatch Model with Demand Response and Endogenous Uncertainty

This module formalizes under standard Lean axioms the stochastic economic dispatch problem
considering demand response and endogenous uncertainty (SED-DR-EnU) from Section II of
Bayat, Li, and Park (`arXiv:2212.09160v1`).

Generators incur convex quadratic fuel costs and adjust around nominal base dispatches via affine
participation factors in response to renewable energy source (RES) forecast errors. Demand response
providers (DRPs) submit day-ahead offer prices while realized load reductions follow a
decision-dependent endogenous response map driven by accepted commitments and exogenous consumer
shocks. System operation is subject to energy adequacy (pointwise and chance-constrained), DC power
transfer distribution factor (PTDF) line-flow limits, generator output bounds, and consumer
demand-response commitment caps derived from a linear aggregated inverse demand curve.

## Main declarations

* `Papers.arxiv_2212_09160.unitGenCost`, `Papers.arxiv_2212_09160.totalGenCost`: per-unit and
  system-wide quadratic generation cost functions, with `convexOn_unitGenCost`,
  `strictConvexOn_unitGenCost`, and `convexOn_totalGenCost`.
* `Papers.arxiv_2212_09160.participationFactor`,
  `Papers.arxiv_2212_09160.participationFactorSimplex`: inverse-cost generator participation
  factors, standard-simplex membership (`sum_participationFactor`,
  `mem_stdSimplex_participationFactor`), and unique quadratic-recourse optimality over the affine
  hyperplane $\sum_i \beta_i = 1$ (`sum_mul_participationFactor_sq_eq`,
  `sum_mul_participationFactor_sq_le_of_sum_eq_one`, `eq_participationFactor_iff_of_sum_eq_one`).
* `Papers.arxiv_2212_09160.IsInResUncertaintyBox`, `Papers.arxiv_2212_09160.resAdjustedGen`:
  box uncertainty set for RES forecast errors and affine generator recourse, with aggregate
  power-balance invariance (`sum_resAdjustedGen_add_res`,
  `sum_resAdjustedGen_participationFactor_add_res`).
* `Papers.arxiv_2212_09160.varianceAdjustedCoeff`,
  `Papers.arxiv_2212_09160.endogenousDRResponse`, `Papers.arxiv_2212_09160.drOfferCost`,
  `Papers.arxiv_2212_09160.expectedSupplyCost`: variance-adjusted quadratic coefficients,
  decision-dependent DR realization, DR offer expenditure, and exact Bochner-integral supply-side
  expectation identities (`integral_sum_res_sq_eq_sum_cov`, `sum_cov_nonneg`,
  `integral_totalGenCost_resAdjustedGen`, `integral_supplyCost_eq_expectedSupplyCost`).
* `Papers.arxiv_2212_09160.IsEnergyAdequate`,
  `Papers.arxiv_2212_09160.IsChanceEnergyAdequate`: pointwise and violation-probability energy
  adequacy constraints.
* `Papers.arxiv_2212_09160.nodalNetInjection`, `Papers.arxiv_2212_09160.linePowerFlow`,
  `Papers.arxiv_2212_09160.IsLineFlowFeasible`: non-slack bus net power injections, PTDF line
  flows, and affine shift-factor decomposition (`linePowerFlow_resAdjustedGen`).
* `Papers.arxiv_2212_09160.IsGenBounded`,
  `Papers.arxiv_2212_09160.forall_isInResUncertaintyBox_isGenBounded_iff`: generator capacity
  limits and exact robust reformulation over the RES forecast-error box.
* `Papers.arxiv_2212_09160.maxDRCommitment`, `Papers.arxiv_2212_09160.linearDemandPrice`,
  `Papers.arxiv_2212_09160.IsDRCommitmentBounded`,
  `Papers.arxiv_2212_09160.IsSEDDREnUStateFeasible`: linear inverse-demand DR cap derivation
  (`linearDemandReduction_capped_eq_maxDRCommitment`) and joint state-level dispatch feasibility.

## Source correspondence

* Section II, Equation (1): `unitGenCost`, `totalGenCost`, `strictConvexOn_unitGenCost`.
* Section II, Equation (2): `participationFactor`, `participationFactor_pos`,
  `participationFactor_le_one`, `sum_participationFactor`, `mem_stdSimplex_participationFactor`,
  `sum_mul_participationFactor_sq_le_of_sum_eq_one`, `eq_participationFactor_iff_of_sum_eq_one`.
* Section II, prose before Equation (2) and Equation (3): `IsInResUncertaintyBox`,
  `resAdjustedGen`, `sum_resAdjustedGen_add_res`.
* Section II, Equations (4)–(6): `varianceAdjustedCoeff`, `endogenousDRResponse`, `drOfferCost`,
  `expectedSupplyCost`, `integral_totalGenCost_resAdjustedGen`,
  `integral_supplyCost_eq_expectedSupplyCost`.
* Section II, Equation (7) and chance-constraint prose after Equation (8): `IsEnergyAdequate`,
  `IsChanceEnergyAdequate`.
* Section II, Equation (8): `nodalNetInjection`, `linePowerFlow`, `IsLineFlowFeasible`,
  `linePowerFlow_resAdjustedGen`.
* Section II, Equation (9): `IsGenBounded`, `forall_isInResUncertaintyBox_isGenBounded_iff`.
* Section II, Equations (10)–(11): `IsDRCommitmentBounded`, `maxDRCommitment`,
  `linearDemandPrice`, `linearDemandReduction_capped_eq_maxDRCommitment`.

## Formalization Notes

* Section II, Equation (2) (`arXiv:2212.09160v1`): the normalization condition is printed as
  $\sum_{j=1}^{N_G} \alpha_i = 1$ with a free generator index $i$ in the summand rather than the
  summation variable $j$. For two generators with positive quadratic cost coefficients
  $a = (1, 2)$, $\sum_{j=1}^2 \alpha_1 = 4/3 \neq 1$
  (`exists_sum_const_participationFactor_ne_one`), whereas summing over the index $j$ gives
  $\sum_{j=1}^{N_G} \alpha_j = 1$ (`sum_participationFactor`).
* Section II, Equation (4) (`arXiv:2212.09160v1`): the expected supply-side objective is written
  as $\mathbb{E}[C_i(P_i^G) + \sum_{i=1}^{N_G} a_i' \alpha_i^2 +
  \sum_{j=1}^{N_{DRP}} P_{j,\mathrm{EnU}}^{\mathrm{rd}} \pi_j^{\mathrm{DR}}]$. Under zero-mean RES
  forecast errors with covariance matrix $\lambda$, the expected quadratic generation cost under
  affine recourse already equals $\sum_{i=1}^{N_G} (a_i (P_{i(\mathrm{base})}^G)^2 +
  b_i P_{i(\mathrm{base})}^G) + \sum_{i=1}^{N_G} a_i' \alpha_i^2$
  (`integral_totalGenCost_resAdjustedGen`). Retaining random $P_i^G$ inside $C_i(P_i^G)$ while
  simultaneously adding $\sum_{i=1}^{N_G} a_i' \alpha_i^2$ double-counts the positive RES variance
  cost (`exists_doubleCounted_eq4_ne_integral_supplyCost`). Evaluating `expectedSupplyCost` at the
  nominal base dispatch yields the exact expected supply-side expenditure
  (`integral_supplyCost_eq_expectedSupplyCost`).
-/

public section

open MeasureTheory Matrix

namespace Papers.arxiv_2212_09160

/-! ### Quadratic Generation Costs and Inverse-Cost Participation Factors -/

/-- Quadratic generation cost $a p^2 + b p$ of a single dispatchable thermal unit at output $p$. -/
def unitGenCost (a b p : ℝ) : ℝ :=
  a * p ^ 2 + b * p

/-- Definitional unfolding of `unitGenCost`. -/
lemma unitGenCost_def (a b p : ℝ) : unitGenCost a b p = a * p ^ 2 + b * p := by
  rfl

/-- A generator producing zero power incurs zero variable quadratic fuel cost. -/
@[simp, grind =]
lemma unitGenCost_zero (a b : ℝ) : unitGenCost a b 0 = 0 := by
  simp [unitGenCost]

/-- Exact Taylor expansion of `unitGenCost` around a nominal dispatch $p$ under shift $-\delta$. -/
lemma unitGenCost_sub (a b p δ : ℝ) :
    unitGenCost a b (p - δ) = unitGenCost a b p - (2 * a * p + b) * δ + a * δ ^ 2 := by
  simp only [unitGenCost]
  ring

private lemma unitGenCost_combo_sub (a b x y : ℝ) {u v : ℝ} (huv : u + v = 1) :
    u * unitGenCost a b x + v * unitGenCost a b y - unitGenCost a b (u * x + v * y) =
      a * u * v * (x - y) ^ 2 := by
  simp only [unitGenCost]
  calc u * (a * x ^ 2 + b * x) + v * (a * y ^ 2 + b * y) -
        (a * (u * x + v * y) ^ 2 + b * (u * x + v * y))
    _ = u * (u + v) * a * x ^ 2 + v * (u + v) * a * y ^ 2 - a * (u * x + v * y) ^ 2 +
        b * (u * x + v * y - (u * x + v * y)) := by rw [huv]; ring
    _ = a * u * v * (x - y) ^ 2 := by ring

/-- For $a \ge 0$, `unitGenCost a b` is convex on $\mathbb{R}$. -/
theorem convexOn_unitGenCost {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ConvexOn ℝ Set.univ (unitGenCost a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := unitGenCost_combo_sub a b x y huv
  have hnonneg : 0 ≤ a * u * v * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hu) hv) (sq_nonneg (x - y))
  linarith

/-- For $a > 0$, `unitGenCost a b` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_unitGenCost {a : ℝ} (ha : 0 < a) (b : ℝ) :
    StrictConvexOn ℝ Set.univ (unitGenCost a b) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := unitGenCost_combo_sub a b x y huv
  have hpos : 0 < a * u * v * (x - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos ha hu) hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-- Aggregate quadratic generation cost $\sum_{i=1}^{n_G} (a_i p_{G,i}^2 + b_i p_{G,i})$ across all
$n_G$ thermal units. -/
def totalGenCost {nG : ℕ} (a b pG : Fin nG → ℝ) : ℝ :=
  ∑ i : Fin nG, unitGenCost (a i) (b i) (pG i)

/-- Definitional unfolding of `totalGenCost`. -/
lemma totalGenCost_def {nG : ℕ} (a b pG : Fin nG → ℝ) :
    totalGenCost a b pG = ∑ i : Fin nG, unitGenCost (a i) (b i) (pG i) := by
  rfl

/-- Zero dispatch across all units has zero aggregate generation cost. -/
@[simp, grind =]
lemma totalGenCost_zero {nG : ℕ} (a b : Fin nG → ℝ) : totalGenCost a b 0 = 0 := by
  simp [totalGenCost]

/-- Aggregate generation cost is convex on $\mathbb{R}^{n_G}$ whenever all quadratic cost
coefficients are nonnegative. -/
theorem convexOn_totalGenCost {nG : ℕ} {a : Fin nG → ℝ} (ha : ∀ i : Fin nG, 0 ≤ a i)
    (b : Fin nG → ℝ) : ConvexOn ℝ Set.univ (totalGenCost a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [totalGenCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (convexOn_unitGenCost (ha i) (b i)).2 trivial trivial hu hv huv

/-- Inverse-cost participation factor $\alpha_i = (1 / a_i) / \sum_{j=1}^{n_G} (1 / a_j)$ assigning
generator $i$'s share of aggregate renewable forecast imbalance. -/
noncomputable def participationFactor {nG : ℕ} (a : Fin nG → ℝ) (i : Fin nG) : ℝ :=
  (1 / a i) / ∑ j : Fin nG, (1 / a j)

/-- Definitional unfolding of `participationFactor`. -/
lemma participationFactor_def {nG : ℕ} (a : Fin nG → ℝ) :
    participationFactor a = fun i ↦ (1 / a i) / ∑ j : Fin nG, (1 / a j) := by
  rfl

/-- Coordinate evaluation of `participationFactor`. -/
@[simp, grind =]
lemma participationFactor_apply {nG : ℕ} (a : Fin nG → ℝ) (i : Fin nG) :
    participationFactor a i = (1 / a i) / ∑ j : Fin nG, (1 / a j) := by
  rfl

private lemma sum_one_div_pos {nG : ℕ} [NeZero nG] {a : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) : 0 < ∑ j : Fin nG, (1 / a j) :=
  Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (ha j)) Finset.univ_nonempty

/-- Every generator with strictly positive quadratic cost coefficients has a strictly positive
participation factor. -/
lemma participationFactor_pos {nG : ℕ} {a : Fin nG → ℝ} (ha : ∀ j : Fin nG, 0 < a j)
    (i : Fin nG) : 0 < participationFactor a i := by
  have hnG : NeZero nG := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩
  exact div_pos (one_div_pos.mpr (ha i)) (sum_one_div_pos ha)

/-- Participation factors are nonnegative when quadratic cost coefficients are positive. -/
lemma participationFactor_nonneg {nG : ℕ} {a : Fin nG → ℝ} (ha : ∀ j : Fin nG, 0 < a j)
    (i : Fin nG) : 0 ≤ participationFactor a i :=
  (participationFactor_pos ha i).le

/-- Every generator's participation factor is bounded above by $1$ when quadratic cost coefficients
are positive. -/
lemma participationFactor_le_one {nG : ℕ} {a : Fin nG → ℝ} (ha : ∀ j : Fin nG, 0 < a j)
    (i : Fin nG) : participationFactor a i ≤ 1 := by
  have hnG : NeZero nG := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩
  rw [participationFactor_apply, div_le_one (sum_one_div_pos ha)]
  exact Finset.single_le_sum (fun j _ ↦ (one_div_pos.mpr (ha j)).le) (Finset.mem_univ i)

/-- For a nonempty fleet with positive quadratic cost coefficients, the participation factors sum
to $1$. -/
theorem sum_participationFactor {nG : ℕ} [NeZero nG] {a : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) : ∑ j : Fin nG, participationFactor a j = 1 := by
  simp only [participationFactor_apply, ← Finset.sum_div]
  exact div_self (sum_one_div_pos ha).ne'

/-- Bundled point of `Convexity.StdSimplex ℝ (Fin nG)` whose weight vector is
`participationFactor a`. -/
noncomputable def participationFactorSimplex {nG : ℕ} [NeZero nG] (a : Fin nG → ℝ)
    (ha : ∀ j : Fin nG, 0 < a j) : Convexity.StdSimplex ℝ (Fin nG) where
  weights := Finsupp.equivFunOnFinite.symm (participationFactor a)
  nonneg i := by simpa using participationFactor_nonneg ha i
  total := by simpa [Finsupp.sum_fintype] using sum_participationFactor ha

/-- Coordinate weights of `participationFactorSimplex` coincide with `participationFactor`. -/
@[simp, grind =]
lemma weights_participationFactorSimplex {nG : ℕ} [NeZero nG] (a : Fin nG → ℝ)
    (ha : ∀ j : Fin nG, 0 < a j) (i : Fin nG) :
    (participationFactorSimplex a ha).weights i = participationFactor a i := by
  simp [participationFactorSimplex]

/-- The participation factor vector belongs to the standard simplex in $\mathbb{R}^{n_G}$. -/
theorem mem_stdSimplex_participationFactor {nG : ℕ} [NeZero nG] {a : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) :
    participationFactor a ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin nG) ↦ (t.weights : Fin nG → ℝ)) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨participationFactor_nonneg ha, sum_participationFactor ha⟩

/-- Weighted quadratic sum of inverse-cost participation factors equals the harmonic-sum reciprocal
$(\sum_j 1 / a_j)^{-1}$. -/
theorem sum_mul_participationFactor_sq_eq {nG : ℕ} [NeZero nG] {a : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) :
    ∑ i : Fin nG, a i * participationFactor a i ^ 2 = (∑ j : Fin nG, 1 / a j)⁻¹ := by
  have hS : (∑ j : Fin nG, 1 / a j) ≠ 0 := (sum_one_div_pos ha).ne'
  have hterm : ∀ i : Fin nG,
      a i * participationFactor a i ^ 2 = (1 / a i) / (∑ j : Fin nG, 1 / a j) ^ 2 := by
    intro i
    have hai : a i ≠ 0 := (ha i).ne'
    rw [participationFactor_apply]
    field_simp
  simp_rw [hterm, ← Finset.sum_div]
  field_simp

/-- Exact completion-of-squares identity for any normalized recourse vector $\sum_i \beta_i = 1$
relative to `participationFactor a`. -/
theorem sum_mul_sq_sub_participationFactor_sq_eq {nG : ℕ} {a β : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) (hβ : ∑ i : Fin nG, β i = 1) :
    ∑ i : Fin nG, a i * β i ^ 2 - ∑ i : Fin nG, a i * participationFactor a i ^ 2 =
      ∑ i : Fin nG, a i * (β i - participationFactor a i) ^ 2 := by
  have hnG : NeZero nG := ⟨by rintro rfl; simp at hβ⟩
  have hS : (∑ j : Fin nG, 1 / a j) ≠ 0 := (sum_one_div_pos ha).ne'
  have haα : ∀ i : Fin nG, a i * participationFactor a i = (∑ j : Fin nG, 1 / a j)⁻¹ := by
    intro i
    have hai : a i ≠ 0 := (ha i).ne'
    rw [participationFactor_apply]
    field_simp
  have hexpand : ∀ i : Fin nG,
      a i * (β i - participationFactor a i) ^ 2 =
        a i * β i ^ 2 - 2 * (∑ j : Fin nG, 1 / a j)⁻¹ * β i +
          a i * participationFactor a i ^ 2 := by
    intro i
    calc a i * (β i - participationFactor a i) ^ 2
      _ = a i * β i ^ 2 - 2 * (a i * participationFactor a i) * β i +
          a i * participationFactor a i ^ 2 := by ring
      _ = a i * β i ^ 2 - 2 * (∑ j : Fin nG, 1 / a j)⁻¹ * β i +
          a i * participationFactor a i ^ 2 := by rw [haα i]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hβ,
    sum_mul_participationFactor_sq_eq ha]
  ring

/-- Variational optimality of inverse-cost participation factors: among all vectors $\beta$ with
$\sum_i \beta_i = 1$, `participationFactor a` minimizes $\sum_i a_i \beta_i^2$. -/
theorem sum_mul_participationFactor_sq_le_of_sum_eq_one {nG : ℕ} {a β : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) (hβ : ∑ i : Fin nG, β i = 1) :
    ∑ i : Fin nG, a i * participationFactor a i ^ 2 ≤ ∑ i : Fin nG, a i * β i ^ 2 := by
  have hgap := sum_mul_sq_sub_participationFactor_sq_eq ha hβ
  have hnonneg : 0 ≤ ∑ i : Fin nG, a i * (β i - participationFactor a i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (sq_nonneg _)
  linarith

/-- Uniqueness of the quadratic-recourse minimizer on the affine hyperplane $\sum_i \beta_i = 1$:
equality $\sum_i a_i \beta_i^2 = \sum_i a_i \alpha_i^2$ holds if and only if
$\beta = \mathrm{participationFactor}\,a$. -/
theorem eq_participationFactor_iff_of_sum_eq_one {nG : ℕ} {a β : Fin nG → ℝ}
    (ha : ∀ j : Fin nG, 0 < a j) (hβ : ∑ i : Fin nG, β i = 1) :
    ∑ i : Fin nG, a i * β i ^ 2 = ∑ i : Fin nG, a i * participationFactor a i ^ 2 ↔
      β = participationFactor a := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hgap := sum_mul_sq_sub_participationFactor_sq_eq ha hβ
  have hzero : ∑ i : Fin nG, a i * (β i - participationFactor a i) ^ 2 = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (ha i).le (sq_nonneg (β i - participationFactor a i)))).mp hzero
  ext i
  have hi := hall i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hai | hsq
  · linarith [ha i]
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Counterexample to the literal constant-index summand $\sum_{j=1}^{N_G} \alpha_i = 1$: for
$a = (1, 2)$, both cost coefficients are strictly positive, yet $\sum_{j=1}^2 \alpha_0 = 4/3 \ne 1$
while $\sum_{j=1}^2 \alpha_j = 1$. -/
theorem exists_sum_const_participationFactor_ne_one :
    ∃ a : Fin 2 → ℝ, (∀ j : Fin 2, 0 < a j) ∧
      (∑ _j : Fin 2, participationFactor a 0) ≠ 1 := by
  refine ⟨![1, 2], ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · simp only [participationFactor_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-! ### RES Forecast-Error Box, Affine Recourse, and Expected Supply-Side Cost -/

/-- Box uncertainty set requiring each renewable forecast error $\zeta_j$ to lie in
$[-P_{R,j} (r / 100), P_{R,j} (r / 100)]$. -/
def IsInResUncertaintyBox {nR : ℕ} (pR : Fin nR → ℝ) (r : ℝ) (ζ : Fin nR → ℝ) : Prop :=
  ∀ j : Fin nR, ζ j ∈ Set.Icc (-(pR j * (r / 100))) (pR j * (r / 100))

/-- Definitional unfolding of `IsInResUncertaintyBox`. -/
lemma isInResUncertaintyBox_def {nR : ℕ} (pR : Fin nR → ℝ) (r : ℝ) (ζ : Fin nR → ℝ) :
    IsInResUncertaintyBox pR r ζ =
      ∀ j : Fin nR, ζ j ∈ Set.Icc (-(pR j * (r / 100))) (pR j * (r / 100)) := by
  rfl

/-- Coordinatewise interval characterization of `IsInResUncertaintyBox`. -/
@[simp, grind =]
lemma isInResUncertaintyBox_iff {nR : ℕ} {pR : Fin nR → ℝ} {r : ℝ} {ζ : Fin nR → ℝ} :
    IsInResUncertaintyBox pR r ζ ↔
      ∀ j : Fin nR, -(pR j * (r / 100)) ≤ ζ j ∧ ζ j ≤ pR j * (r / 100) := by
  simp [IsInResUncertaintyBox]

/-- Zero forecast error belongs to the RES uncertainty box whenever nominal RES outputs and the
percentage bound $r$ are nonnegative. -/
lemma isInResUncertaintyBox_zero {nR : ℕ} {pR : Fin nR → ℝ} {r : ℝ}
    (hpR : ∀ j : Fin nR, 0 ≤ pR j) (hr : 0 ≤ r) :
    IsInResUncertaintyBox pR r 0 := by
  rw [isInResUncertaintyBox_iff]
  intro j
  have hbound : 0 ≤ pR j * (r / 100) := mul_nonneg (hpR j) (by linarith)
  exact ⟨by simp [hbound], by simpa using hbound⟩

/-- Symmetry of the RES forecast-error uncertainty box under negation. -/
lemma isInResUncertaintyBox_neg {nR : ℕ} {pR : Fin nR → ℝ} {r : ℝ} {ζ : Fin nR → ℝ}
    (hζ : IsInResUncertaintyBox pR r ζ) : IsInResUncertaintyBox pR r (-ζ) := by
  rw [isInResUncertaintyBox_iff] at hζ ⊢
  intro j
  obtain ⟨hl, hu⟩ := hζ j
  simp only [Pi.neg_apply]
  exact ⟨by linarith, by linarith⟩

/-- The RES forecast-error uncertainty box is a convex subset of $\mathbb{R}^{n_R}$. -/
theorem convex_setOf_isInResUncertaintyBox {nR : ℕ} (pR : Fin nR → ℝ) (r : ℝ) :
    Convex ℝ {ζ : Fin nR → ℝ | IsInResUncertaintyBox pR r ζ} := by
  intro x hx y hy u v hu hv huv
  rw [Set.mem_ofPred_eq, isInResUncertaintyBox_iff] at hx hy ⊢
  intro j
  obtain ⟨hxl, hxu⟩ := hx j
  obtain ⟨hyl, hyu⟩ := hy j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · calc -(pR j * (r / 100))
      _ = (u + v) * -(pR j * (r / 100)) := by rw [huv, one_mul]
      _ = u * -(pR j * (r / 100)) + v * -(pR j * (r / 100)) := by ring
      _ ≤ u * x j + v * y j :=
        add_le_add (mul_le_mul_of_nonneg_left hxl hu) (mul_le_mul_of_nonneg_left hyl hv)
  · calc u * x j + v * y j
      _ ≤ u * (pR j * (r / 100)) + v * (pR j * (r / 100)) :=
        add_le_add (mul_le_mul_of_nonneg_left hxu hu) (mul_le_mul_of_nonneg_left hyu hv)
      _ = (u + v) * (pR j * (r / 100)) := by ring
      _ = pR j * (r / 100) := by rw [huv, one_mul]

/-- Affine generator recourse $P_{G,i} = P_{G,i(\mathrm{base})} - \alpha_i \sum_{j=1}^{n_R} \zeta_j$
compensating aggregate RES forecast deviations. -/
def resAdjustedGen {nG nR : ℕ} (pBase α : Fin nG → ℝ) (ζ : Fin nR → ℝ) (i : Fin nG) : ℝ :=
  pBase i - α i * ∑ j : Fin nR, ζ j

/-- Definitional unfolding of `resAdjustedGen`. -/
lemma resAdjustedGen_def {nG nR : ℕ} (pBase α : Fin nG → ℝ) (ζ : Fin nR → ℝ) :
    resAdjustedGen pBase α ζ = fun i ↦ pBase i - α i * ∑ j : Fin nR, ζ j := by
  rfl

/-- Coordinate evaluation of `resAdjustedGen`. -/
@[simp, grind =]
lemma resAdjustedGen_apply {nG nR : ℕ} (pBase α : Fin nG → ℝ) (ζ : Fin nR → ℝ) (i : Fin nG) :
    resAdjustedGen pBase α ζ i = pBase i - α i * ∑ j : Fin nR, ζ j := by
  rfl

/-- At zero RES forecast error, affine generator recourse equals nominal base generation. -/
@[simp, grind =]
lemma resAdjustedGen_zero {nG nR : ℕ} (pBase α : Fin nG → ℝ) :
    resAdjustedGen pBase α (0 : Fin nR → ℝ) = pBase := by
  ext i
  simp [resAdjustedGen]

/-- Vector-form decomposition of `resAdjustedGen` as nominal dispatch minus scalar-multiplied
participation vector. -/
lemma resAdjustedGen_eq_sub_smul {nG nR : ℕ} (pBase α : Fin nG → ℝ) (ζ : Fin nR → ℝ) :
    resAdjustedGen pBase α ζ = pBase - (∑ j : Fin nR, ζ j) • α := by
  ext i
  simp [resAdjustedGen, mul_comm]

/-- Sum of generator outputs under affine recourse. -/
lemma sum_resAdjustedGen {nG nR : ℕ} (pBase α : Fin nG → ℝ) (ζ : Fin nR → ℝ) :
    ∑ i : Fin nG, resAdjustedGen pBase α ζ i =
      ∑ i : Fin nG, pBase i - (∑ i : Fin nG, α i) * ∑ j : Fin nR, ζ j := by
  simp only [resAdjustedGen_apply, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- Aggregate power-balance cancellation: when $\sum_i \alpha_i = 1$, total thermal plus realized
renewable generation equals nominal base thermal plus nominal renewable generation for every
realization $\zeta$. -/
theorem sum_resAdjustedGen_add_res {nG nR : ℕ} {pBase α : Fin nG → ℝ}
    (hα : ∑ i : Fin nG, α i = 1) (pR ζ : Fin nR → ℝ) :
    ∑ i : Fin nG, resAdjustedGen pBase α ζ i + ∑ j : Fin nR, (pR j + ζ j) =
      ∑ i : Fin nG, pBase i + ∑ j : Fin nR, pR j := by
  rw [sum_resAdjustedGen, hα, one_mul, Finset.sum_add_distrib]
  ring

/-- Specialization of `sum_resAdjustedGen_add_res` to inverse-cost participation factors. -/
theorem sum_resAdjustedGen_participationFactor_add_res {nG nR : ℕ} [NeZero nG]
    {a : Fin nG → ℝ} (ha : ∀ j : Fin nG, 0 < a j) (pBase : Fin nG → ℝ)
    (pR ζ : Fin nR → ℝ) :
    ∑ i : Fin nG, resAdjustedGen pBase (participationFactor a) ζ i +
        ∑ j : Fin nR, (pR j + ζ j) =
      ∑ i : Fin nG, pBase i + ∑ j : Fin nR, pR j :=
  sum_resAdjustedGen_add_res (sum_participationFactor ha) pR ζ

/-- Variance-adjusted quadratic cost coefficient
$a_i' = \left(\sum_{j=1}^{n_R} \sum_{k=1}^{n_R} \lambda_{j,k}\right) a_i$ scaling generator $i$'s
quadratic cost by total RES forecast-error covariance. -/
def varianceAdjustedCoeff {nG nR : ℕ} (lam : Matrix (Fin nR) (Fin nR) ℝ) (a : Fin nG → ℝ)
    (i : Fin nG) : ℝ :=
  (∑ j : Fin nR, ∑ k : Fin nR, lam j k) * a i

/-- Definitional unfolding of `varianceAdjustedCoeff`. -/
lemma varianceAdjustedCoeff_def {nG nR : ℕ} (lam : Matrix (Fin nR) (Fin nR) ℝ) (a : Fin nG → ℝ) :
    varianceAdjustedCoeff lam a = fun i ↦ (∑ j : Fin nR, ∑ k : Fin nR, lam j k) * a i := by
  rfl

/-- Coordinate evaluation of `varianceAdjustedCoeff`. -/
@[simp, grind =]
lemma varianceAdjustedCoeff_apply {nG nR : ℕ} (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (a : Fin nG → ℝ) (i : Fin nG) :
    varianceAdjustedCoeff lam a i = (∑ j : Fin nR, ∑ k : Fin nR, lam j k) * a i := by
  rfl

/-- Under zero RES covariance matrix, variance-adjusted cost coefficients vanish. -/
@[simp, grind =]
lemma varianceAdjustedCoeff_zero {nG nR : ℕ} (a : Fin nG → ℝ) :
    varianceAdjustedCoeff (0 : Matrix (Fin nR) (Fin nR) ℝ) a = 0 := by
  ext i
  simp [varianceAdjustedCoeff]

/-- Decision-dependent realized demand-response profile
$P_{j,\mathrm{EnU}}^{\mathrm{rd}} = h_j(P_j^{\mathrm{rd}}, \varepsilon_j)$ mapping accepted DR
commitments and exogenous consumer shocks to actual load reductions. -/
def endogenousDRResponse {nDRP : ℕ} (h : Fin nDRP → ℝ → ℝ → ℝ) (pRD ε : Fin nDRP → ℝ)
    (j : Fin nDRP) : ℝ :=
  h j (pRD j) (ε j)

/-- Definitional unfolding of `endogenousDRResponse`. -/
lemma endogenousDRResponse_def {nDRP : ℕ} (h : Fin nDRP → ℝ → ℝ → ℝ) (pRD ε : Fin nDRP → ℝ) :
    endogenousDRResponse h pRD ε = fun j ↦ h j (pRD j) (ε j) := by
  rfl

/-- Coordinate evaluation of `endogenousDRResponse`. -/
@[simp, grind =]
lemma endogenousDRResponse_apply {nDRP : ℕ} (h : Fin nDRP → ℝ → ℝ → ℝ) (pRD ε : Fin nDRP → ℝ)
    (j : Fin nDRP) : endogenousDRResponse h pRD ε j = h j (pRD j) (ε j) := by
  rfl

/-- Aggregate demand-response payment
$\sum_{j=1}^{n_{\mathrm{DRP}}} P_{j,\mathrm{EnU}}^{\mathrm{rd}} \pi_j^{\mathrm{DR}}$ paid to
demand response providers at offer prices `piDR`. -/
def drOfferCost {nDRP : ℕ} (pEnU piDR : Fin nDRP → ℝ) : ℝ :=
  ∑ j : Fin nDRP, pEnU j * piDR j

/-- Definitional unfolding of `drOfferCost`. -/
lemma drOfferCost_def {nDRP : ℕ} (pEnU piDR : Fin nDRP → ℝ) :
    drOfferCost pEnU piDR = ∑ j : Fin nDRP, pEnU j * piDR j := by
  rfl

/-- Explicit summation formula for `drOfferCost`. -/
@[grind =]
lemma drOfferCost_apply {nDRP : ℕ} (pEnU piDR : Fin nDRP → ℝ) :
    drOfferCost pEnU piDR = ∑ j : Fin nDRP, pEnU j * piDR j := by
  rfl

/-- Zero realized DR reduction incurs zero DR offer payment. -/
@[simp, grind =]
lemma drOfferCost_zero_left {nDRP : ℕ} (piDR : Fin nDRP → ℝ) : drOfferCost 0 piDR = 0 := by
  simp [drOfferCost]

/-- Zero DR offer prices yield zero DR offer payment. -/
@[simp, grind =]
lemma drOfferCost_zero_right {nDRP : ℕ} (pEnU : Fin nDRP → ℝ) : drOfferCost pEnU 0 = 0 := by
  simp [drOfferCost]

/-- Additivity of `drOfferCost` in the realized demand-response vector. -/
lemma drOfferCost_add_left {nDRP : ℕ} (p₁ p₂ piDR : Fin nDRP → ℝ) :
    drOfferCost (p₁ + p₂) piDR = drOfferCost p₁ piDR + drOfferCost p₂ piDR := by
  simp only [drOfferCost, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `drOfferCost` in the realized demand-response vector. -/
lemma drOfferCost_sub_left {nDRP : ℕ} (p₁ p₂ piDR : Fin nDRP → ℝ) :
    drOfferCost (p₁ - p₂) piDR = drOfferCost p₁ piDR - drOfferCost p₂ piDR := by
  simp only [drOfferCost, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `drOfferCost` in the realized demand-response vector. -/
lemma drOfferCost_smul_left {nDRP : ℕ} (c : ℝ) (pEnU piDR : Fin nDRP → ℝ) :
    drOfferCost (c • pEnU) piDR = c * drOfferCost pEnU piDR := by
  simp only [drOfferCost, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Coordinatewise integrability implies integrability of `drOfferCost`. -/
lemma integrable_drOfferCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {nDRP : ℕ}
    {pEnU : Ω → Fin nDRP → ℝ} (hpEnU : ∀ j : Fin nDRP, Integrable (fun ω ↦ pEnU ω j) μ)
    (piDR : Fin nDRP → ℝ) :
    Integrable (fun ω ↦ drOfferCost (pEnU ω) piDR) μ := by
  simp only [drOfferCost]
  exact integrable_finsetSum _ fun j _ ↦ (hpEnU j).mul_const (piDR j)

/-- Bochner integral of `drOfferCost` exchanges with the finite sum over DRPs. -/
lemma integral_drOfferCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {nDRP : ℕ}
    {pEnU : Ω → Fin nDRP → ℝ} (hpEnU : ∀ j : Fin nDRP, Integrable (fun ω ↦ pEnU ω j) μ)
    (piDR : Fin nDRP → ℝ) :
    ∫ ω, drOfferCost (pEnU ω) piDR ∂μ =
      ∑ j : Fin nDRP, (∫ ω, pEnU ω j ∂μ) * piDR j := by
  simp only [drOfferCost]
  rw [integral_finsetSum _ fun j _ ↦ (hpEnU j).mul_const (piDR j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const (piDR j) (fun ω ↦ pEnU ω j)

/-- Expected supply-side dispatch cost combining deterministic base generation cost, quadratic RES
forecast-covariance recourse cost, and Bochner-expected DRP offer expenditure. -/
noncomputable def expectedSupplyCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (pEnU : Ω → Fin nDRP → ℝ) (piDR : Fin nDRP → ℝ) : ℝ :=
  totalGenCost a b pBase +
    ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
    ∫ ω, drOfferCost (pEnU ω) piDR ∂μ

/-- Definitional unfolding of `expectedSupplyCost`. -/
lemma expectedSupplyCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (pEnU : Ω → Fin nDRP → ℝ) (piDR : Fin nDRP → ℝ) :
    expectedSupplyCost μ a b pBase α lam pEnU piDR =
      totalGenCost a b pBase +
        ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
        ∫ ω, drOfferCost (pEnU ω) piDR ∂μ := by
  rfl

/-- Difference of `expectedSupplyCost` at fixed generator dispatch cancels base and variance
generation costs, leaving the difference of expected DR offer payments. -/
lemma expectedSupplyCost_sub_expectedSupplyCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (pEnU₁ pEnU₂ : Ω → Fin nDRP → ℝ) (piDR : Fin nDRP → ℝ) :
    expectedSupplyCost μ a b pBase α lam pEnU₁ piDR -
        expectedSupplyCost μ a b pBase α lam pEnU₂ piDR =
      (∫ ω, drOfferCost (pEnU₁ ω) piDR ∂μ) - ∫ ω, drOfferCost (pEnU₂ ω) piDR ∂μ := by
  simp only [expectedSupplyCost]
  ring

/-- For square-integrable zero-mean RES forecast errors $\zeta$ with covariance matrix $\lambda$,
the second moment of the aggregate forecast error equals $\sum_{j,k} \lambda_{j,k}$. -/
theorem integral_sum_res_sq_eq_sum_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nR : ℕ} {ζ : Ω → Fin nR → ℝ}
    {lam : Matrix (Fin nR) (Fin nR) ℝ}
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hζ_mean : ∀ j : Fin nR, ∫ ω, ζ ω j ∂μ = 0)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ) :
    ∫ ω, (∑ j : Fin nR, ζ ω j) ^ 2 ∂μ = ∑ j : Fin nR, ∑ k : Fin nR, lam j k := by
  have hsum_mean : ∫ ω, (∑ j : Fin nR, ζ ω j) ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (hζ_lp j).integrable one_le_two]
    simp [hζ_mean]
  have hcov := ProbabilityTheory.covariance_fun_sum_fun_sum hζ_lp hζ_lp
  simp_rw [← hlam] at hcov
  rw [← hcov, ProbabilityTheory.covariance]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hsum_mean]
  ring

/-- The double sum of entries of a covariance matrix of square-integrable random variables is
nonnegative. -/
theorem sum_cov_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nR : ℕ} {ζ : Ω → Fin nR → ℝ}
    {lam : Matrix (Fin nR) (Fin nR) ℝ}
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ) :
    0 ≤ ∑ j : Fin nR, ∑ k : Fin nR, lam j k := by
  have hcov := ProbabilityTheory.covariance_fun_sum_fun_sum hζ_lp hζ_lp
  simp_rw [← hlam] at hcov
  rw [← hcov, ProbabilityTheory.covariance]
  exact integral_nonneg fun ω ↦ mul_self_nonneg _

/-- Variance-adjusted quadratic cost coefficients are nonnegative whenever $a_i \ge 0$ and
$\lambda$ is the covariance matrix of square-integrable forecast errors. -/
theorem varianceAdjustedCoeff_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nG nR : ℕ} {ζ : Ω → Fin nR → ℝ}
    {lam : Matrix (Fin nR) (Fin nR) ℝ} {a : Fin nG → ℝ} {i : Fin nG}
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ)
    (hai : 0 ≤ a i) :
    0 ≤ varianceAdjustedCoeff lam a i :=
  mul_nonneg (sum_cov_nonneg hζ_lp hlam) hai

private lemma integrable_unitGenCost_resAdjustedGen {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nG nR : ℕ} (a b pBase α : Fin nG → ℝ)
    {ζ : Ω → Fin nR → ℝ} (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ) (i : Fin nG) :
    Integrable (fun ω ↦ unitGenCost (a i) (b i) (resAdjustedGen pBase α (ζ ω) i)) μ := by
  have hS_lp : MemLp (fun ω ↦ ∑ j : Fin nR, ζ ω j) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hζ_lp j
  have hS_int : Integrable (fun ω ↦ ∑ j : Fin nR, ζ ω j) μ := hS_lp.integrable one_le_two
  have hS_sq : Integrable (fun ω ↦ (∑ j : Fin nR, ζ ω j) ^ 2) μ := hS_lp.integrable_sq
  have heq : (fun ω ↦ unitGenCost (a i) (b i) (resAdjustedGen pBase α (ζ ω) i)) =
      fun ω ↦ (unitGenCost (a i) (b i) (pBase i) -
        ((2 * a i * pBase i + b i) * α i) * ∑ j : Fin nR, ζ ω j) +
        (a i * α i ^ 2) * (∑ j : Fin nR, ζ ω j) ^ 2 := by
    ext ω
    simp only [resAdjustedGen_apply, unitGenCost_sub]
    ring
  rw [heq]
  exact ((integrable_const _).sub (hS_int.const_mul _)).add (hS_sq.const_mul _)

/-- Exact expectation of aggregate quadratic generation cost under zero-mean RES forecast errors:
$\mathbb{E}[\sum_i C_i(P_{G,i})] = \sum_i C_i(P_{G,i(\mathrm{base})}) + \sum_i a_i' \alpha_i^2$. -/
theorem integral_totalGenCost_resAdjustedGen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nG nR : ℕ} (a b pBase α : Fin nG → ℝ)
    {ζ : Ω → Fin nR → ℝ} {lam : Matrix (Fin nR) (Fin nR) ℝ}
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hζ_mean : ∀ j : Fin nR, ∫ ω, ζ ω j ∂μ = 0)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ) :
    ∫ ω, totalGenCost a b (resAdjustedGen pBase α (ζ ω)) ∂μ =
      totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 := by
  have hS_lp : MemLp (fun ω ↦ ∑ j : Fin nR, ζ ω j) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hζ_lp j
  have hS_int : Integrable (fun ω ↦ ∑ j : Fin nR, ζ ω j) μ := hS_lp.integrable one_le_two
  have hS_sq : Integrable (fun ω ↦ (∑ j : Fin nR, ζ ω j) ^ 2) μ := hS_lp.integrable_sq
  have hS_mean : ∫ ω, (∑ j : Fin nR, ζ ω j) ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (hζ_lp j).integrable one_le_two]
    simp [hζ_mean]
  simp only [totalGenCost]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_unitGenCost_resAdjustedGen a b pBase α hζ_lp i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f₁ : Ω → ℝ := fun ω ↦ unitGenCost (a i) (b i) (pBase i) -
    ((2 * a i * pBase i + b i) * α i) * ∑ j : Fin nR, ζ ω j
  let f₂ : Ω → ℝ := fun ω ↦ (a i * α i ^ 2) * (∑ j : Fin nR, ζ ω j) ^ 2
  have hf₁ : Integrable f₁ μ := (integrable_const _).sub (hS_int.const_mul _)
  have hf₂ : Integrable f₂ μ := hS_sq.const_mul _
  have heq : (fun ω ↦ unitGenCost (a i) (b i) (resAdjustedGen pBase α (ζ ω) i)) =
      fun ω ↦ f₁ ω + f₂ ω := by
    ext ω
    simp only [f₁, f₂, resAdjustedGen_apply, unitGenCost_sub]
    ring
  rw [heq, integral_add hf₁ hf₂]
  simp only [f₁, f₂]
  rw [integral_sub (integrable_const _) (hS_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hS_mean, mul_zero, sub_zero, integral_const_mul,
    integral_sum_res_sq_eq_sum_cov hζ_lp hζ_mean hlam, varianceAdjustedCoeff_apply]
  ring

/-- Exact Bochner-integral identity for total supply-side cost: the expectation of random quadratic
generation cost plus DRP offer cost equals `expectedSupplyCost`. -/
theorem integral_supplyCost_eq_expectedSupplyCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    {ζ : Ω → Fin nR → ℝ} {lam : Matrix (Fin nR) (Fin nR) ℝ}
    {pEnU : Ω → Fin nDRP → ℝ} (piDR : Fin nDRP → ℝ)
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hζ_mean : ∀ j : Fin nR, ∫ ω, ζ ω j ∂μ = 0)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ)
    (hpEnU : ∀ j : Fin nDRP, Integrable (fun ω ↦ pEnU ω j) μ) :
    ∫ ω, (totalGenCost a b (resAdjustedGen pBase α (ζ ω)) + drOfferCost (pEnU ω) piDR) ∂μ =
      expectedSupplyCost μ a b pBase α lam pEnU piDR := by
  have hgen_int : Integrable (fun ω ↦ totalGenCost a b (resAdjustedGen pBase α (ζ ω))) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_unitGenCost_resAdjustedGen a b pBase α hζ_lp i
  rw [integral_add hgen_int (integrable_drOfferCost hpEnU piDR),
    integral_totalGenCost_resAdjustedGen a b pBase α hζ_lp hζ_mean hlam, expectedSupplyCost]

/-! ### Energy Adequacy, DC-PTDF Line Flows, Generation Bounds, and DR Commitment Caps -/

/-- Strict system-wide energy adequacy constraint requiring total thermal generation, nominal RES
output, and realized DR reduction to exceed total bus load. -/
def IsEnergyAdequate {nG nR nDRP nB : ℕ} (pG : Fin nG → ℝ) (pR : Fin nR → ℝ)
    (pEnU : Fin nDRP → ℝ) (pL : Fin nB → ℝ) : Prop :=
  ∑ b : Fin nB, pL b < ∑ i : Fin nG, pG i + ∑ r : Fin nR, pR r + ∑ j : Fin nDRP, pEnU j

/-- Definitional unfolding of `IsEnergyAdequate`. -/
lemma isEnergyAdequate_def {nG nR nDRP nB : ℕ} (pG : Fin nG → ℝ) (pR : Fin nR → ℝ)
    (pEnU : Fin nDRP → ℝ) (pL : Fin nB → ℝ) :
    IsEnergyAdequate pG pR pEnU pL =
      (∑ b : Fin nB, pL b <
        ∑ i : Fin nG, pG i + ∑ r : Fin nR, pR r + ∑ j : Fin nDRP, pEnU j) := by
  rfl

/-- Unfolding equivalence for `IsEnergyAdequate`. -/
@[simp, grind =]
lemma isEnergyAdequate_iff {nG nR nDRP nB : ℕ} {pG : Fin nG → ℝ} {pR : Fin nR → ℝ}
    {pEnU : Fin nDRP → ℝ} {pL : Fin nB → ℝ} :
    IsEnergyAdequate pG pR pEnU pL ↔
      ∑ b : Fin nB, pL b <
        ∑ i : Fin nG, pG i + ∑ r : Fin nR, pR r + ∑ j : Fin nDRP, pEnU j := by
  rfl

/-- Reformulation of `IsEnergyAdequate` under affine generator recourse with normalized
participation factors $\sum_i \alpha_i = 1$. -/
lemma isEnergyAdequate_resAdjustedGen_iff {nG nR nDRP nB : ℕ} {pBase α : Fin nG → ℝ}
    (hα : ∑ i : Fin nG, α i = 1) {pR ζ : Fin nR → ℝ} {pEnU : Fin nDRP → ℝ}
    {pL : Fin nB → ℝ} :
    IsEnergyAdequate (resAdjustedGen pBase α ζ) pR pEnU pL ↔
      ∑ b : Fin nB, pL b + ∑ r : Fin nR, ζ r <
        ∑ i : Fin nG, pBase i + ∑ r : Fin nR, pR r + ∑ j : Fin nDRP, pEnU j := by
  rw [isEnergyAdequate_iff, sum_resAdjustedGen, hα, one_mul]
  constructor <;> intro h <;> linarith

/-- Chance-constrained energy adequacy on a probability space bounding the probability of adequacy
violation by tolerance $\epsilon$. -/
def IsChanceEnergyAdequate {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {nG nR nDRP nB : ℕ} (pG : Ω → Fin nG → ℝ) (pR : Fin nR → ℝ)
    (pEnU : Ω → Fin nDRP → ℝ) (pL : Fin nB → ℝ) (ε : ℝ) : Prop :=
  (μ : Measure Ω).real {ω | ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL} ≤ ε

/-- Definitional unfolding of `IsChanceEnergyAdequate`. -/
lemma isChanceEnergyAdequate_def {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {nG nR nDRP nB : ℕ} (pG : Ω → Fin nG → ℝ) (pR : Fin nR → ℝ)
    (pEnU : Ω → Fin nDRP → ℝ) (pL : Fin nB → ℝ) (ε : ℝ) :
    IsChanceEnergyAdequate μ pG pR pEnU pL ε =
      ((μ : Measure Ω).real {ω | ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL} ≤ ε) := by
  rfl

/-- Unfolding equivalence for `IsChanceEnergyAdequate`. -/
@[simp, grind =]
lemma isChanceEnergyAdequate_iff {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {nG nR nDRP nB : ℕ} {pG : Ω → Fin nG → ℝ} {pR : Fin nR → ℝ}
    {pEnU : Ω → Fin nDRP → ℝ} {pL : Fin nB → ℝ} {ε : ℝ} :
    IsChanceEnergyAdequate μ pG pR pEnU pL ε ↔
      (μ : Measure Ω).real {ω | ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL} ≤ ε := by
  rfl

/-- Pointwise energy adequacy across all states implies chance-constrained energy adequacy for
every nonnegative violation tolerance $\epsilon \ge 0$. -/
lemma isChanceEnergyAdequate_of_forall {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {nG nR nDRP nB : ℕ} {pG : Ω → Fin nG → ℝ} {pR : Fin nR → ℝ}
    {pEnU : Ω → Fin nDRP → ℝ} {pL : Fin nB → ℝ} {ε : ℝ}
    (h : ∀ ω : Ω, IsEnergyAdequate (pG ω) pR (pEnU ω) pL) (hε : 0 ≤ ε) :
    IsChanceEnergyAdequate μ pG pR pEnU pL ε := by
  rw [isChanceEnergyAdequate_iff]
  have hempty : {ω : Ω | ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ hω (h ω)
  rw [hempty, measureReal_def, measure_empty, ENNReal.toReal_zero]
  exact hε

/-- Almost-everywhere energy adequacy implies chance-constrained energy adequacy for every
$\epsilon \ge 0$. -/
lemma isChanceEnergyAdequate_of_ae {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {nG nR nDRP nB : ℕ} {pG : Ω → Fin nG → ℝ} {pR : Fin nR → ℝ}
    {pEnU : Ω → Fin nDRP → ℝ} {pL : Fin nB → ℝ} {ε : ℝ}
    (h : ∀ᵐ ω ∂(μ : Measure Ω), IsEnergyAdequate (pG ω) pR (pEnU ω) pL) (hε : 0 ≤ ε) :
    IsChanceEnergyAdequate μ pG pR pEnU pL ε := by
  rw [isChanceEnergyAdequate_iff]
  have hzero : (μ : Measure Ω) {ω : Ω | ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL} = 0 :=
    ae_iff.mp h
  rw [measureReal_def, hzero, ENNReal.toReal_zero]
  exact hε

/-- Universal failure of energy adequacy violates `IsChanceEnergyAdequate` for every tolerance
$\epsilon < 1$ on any probability space. -/
lemma not_isChanceEnergyAdequate_of_forall_not {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {nG nR nDRP nB : ℕ}
    {pG : Ω → Fin nG → ℝ} {pR : Fin nR → ℝ} {pEnU : Ω → Fin nDRP → ℝ} {pL : Fin nB → ℝ}
    {ε : ℝ} (h : ∀ ω : Ω, ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL) (hε : ε < 1) :
    ¬ IsChanceEnergyAdequate μ pG pR pEnU pL ε := by
  rw [isChanceEnergyAdequate_iff]
  have huniv : {ω : Ω | ¬ IsEnergyAdequate (pG ω) pR (pEnU ω) pL} = Set.univ :=
    Set.eq_univ_iff_forall.mpr h
  have : IsProbabilityMeasure (μ : Measure Ω) := μ.prop
  rw [huniv, probReal_univ]
  linarith

/-- Net active power injection vector across the $n_{\mathrm{NonSlack}} = N_B - 1$ non-slack buses
assembled from generator, DRP, realized RES, and bus-load incidence matrices. -/
def nodalNetInjection {nNonSlack nG nDRP nR nB : ℕ}
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) :
    Fin nNonSlack → ℝ :=
  I₁ *ᵥ pG + I₂ *ᵥ pEnU + I₃ *ᵥ (pR + ζ) - I₄ *ᵥ pL

/-- Definitional unfolding of `nodalNetInjection`. -/
lemma nodalNetInjection_def {nNonSlack nG nDRP nR nB : ℕ}
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) :
    nodalNetInjection I₁ I₂ I₃ I₄ pG pEnU pR ζ pL =
      I₁ *ᵥ pG + I₂ *ᵥ pEnU + I₃ *ᵥ (pR + ζ) - I₄ *ᵥ pL := by
  rfl

/-- Coordinate evaluation of `nodalNetInjection` at non-slack bus $b$. -/
lemma nodalNetInjection_apply {nNonSlack nG nDRP nR nB : ℕ}
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (b : Fin nNonSlack) :
    nodalNetInjection I₁ I₂ I₃ I₄ pG pEnU pR ζ pL b =
      (I₁ *ᵥ pG) b + (I₂ *ᵥ pEnU) b + (I₃ *ᵥ (pR + ζ)) b - (I₄ *ᵥ pL) b := by
  rfl

/-- Affine decomposition of `nodalNetInjection` under generator participation-factor recourse into
base injection ($\zeta = 0$) plus net RES imbalance shift. -/
lemma nodalNetInjection_resAdjustedGen {nNonSlack nG nDRP nR nB : ℕ}
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pBase α : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) :
    nodalNetInjection I₁ I₂ I₃ I₄ (resAdjustedGen pBase α ζ) pEnU pR ζ pL =
      nodalNetInjection I₁ I₂ I₃ I₄ pBase pEnU pR 0 pL +
        (I₃ *ᵥ ζ - (∑ r : Fin nR, ζ r) • (I₁ *ᵥ α)) := by
  simp only [nodalNetInjection, resAdjustedGen_eq_sub_smul, mulVec_sub, mulVec_smul, mulVec_add,
    add_zero]
  abel

/-- Transmission line active power flows computed via the $n_L \times (N_B - 1)$ power transfer
distribution factor (PTDF) matrix $L$. -/
def linePowerFlow {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) : Fin nL → ℝ :=
  L *ᵥ nodalNetInjection I₁ I₂ I₃ I₄ pG pEnU pR ζ pL

/-- Definitional unfolding of `linePowerFlow`. -/
lemma linePowerFlow_def {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) :
    linePowerFlow L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL =
      L *ᵥ nodalNetInjection I₁ I₂ I₃ I₄ pG pEnU pR ζ pL := by
  rfl

/-- Coordinate evaluation of `linePowerFlow` on transmission line $l$. -/
lemma linePowerFlow_apply {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) (l : Fin nL) :
    linePowerFlow L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL l =
      (L *ᵥ nodalNetInjection I₁ I₂ I₃ I₄ pG pEnU pR ζ pL) l := by
  rfl

/-- PTDF affine shift-factor decomposition: under `resAdjustedGen`, line power flow equals the
nominal base flow ($\zeta = 0$) plus the PTDF-mapped RES forecast-error and participation-factor
imbalance. -/
theorem linePowerFlow_resAdjustedGen {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pBase α : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) :
    linePowerFlow L I₁ I₂ I₃ I₄ (resAdjustedGen pBase α ζ) pEnU pR ζ pL =
      linePowerFlow L I₁ I₂ I₃ I₄ pBase pEnU pR 0 pL +
        L *ᵥ (I₃ *ᵥ ζ - (∑ r : Fin nR, ζ r) • (I₁ *ᵥ α)) := by
  rw [linePowerFlow_def, linePowerFlow_def, nodalNetInjection_resAdjustedGen, mulVec_add]

/-- Transmission line thermal limit constraint requiring every line flow not to exceed
$F_l^{\max}$. -/
def IsLineFlowFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) : Prop :=
  ∀ l : Fin nL, linePowerFlow L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL l ≤ fMax l

/-- Definitional unfolding of `IsLineFlowFeasible`. -/
lemma isLineFlowFeasible_def {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pG : Fin nG → ℝ) (pEnU : Fin nDRP → ℝ) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) :
    IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL fMax =
      ∀ l : Fin nL, linePowerFlow L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL l ≤ fMax l := by
  rfl

/-- Unfolding equivalence for `IsLineFlowFeasible`. -/
@[simp, grind =]
lemma isLineFlowFeasible_iff {nL nNonSlack nG nDRP nR nB : ℕ}
    {L : Matrix (Fin nL) (Fin nNonSlack) ℝ}
    {I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ} {I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ}
    {I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ} {I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ}
    {pG : Fin nG → ℝ} {pEnU : Fin nDRP → ℝ} {pR ζ : Fin nR → ℝ} {pL : Fin nB → ℝ}
    {fMax : Fin nL → ℝ} :
    IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL fMax ↔
      ∀ l : Fin nL, linePowerFlow L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL l ≤ fMax l := by
  rfl

/-- Box constraints $P_{G,i,\min} \le P_{G,i} \le P_{G,i,\max}$ on thermal generator outputs. -/
def IsGenBounded {nG : ℕ} (pGMin pGMax pG : Fin nG → ℝ) : Prop :=
  ∀ i : Fin nG, pGMin i ≤ pG i ∧ pG i ≤ pGMax i

/-- Definitional unfolding of `IsGenBounded`. -/
lemma isGenBounded_def {nG : ℕ} (pGMin pGMax pG : Fin nG → ℝ) :
    IsGenBounded pGMin pGMax pG = ∀ i : Fin nG, pGMin i ≤ pG i ∧ pG i ≤ pGMax i := by
  rfl

/-- Unfolding equivalence for `IsGenBounded`. -/
@[simp, grind =]
lemma isGenBounded_iff {nG : ℕ} {pGMin pGMax pG : Fin nG → ℝ} :
    IsGenBounded pGMin pGMax pG ↔ ∀ i : Fin nG, pGMin i ≤ pG i ∧ pG i ≤ pGMax i := by
  rfl

/-- Exact robust reformulation of generator output bounds over the RES forecast-error box: for
nonnegative participation factors, nominal RES capacities, and uncertainty percentage $r$, affine
recourse stays within $[P_{G,\min}, P_{G,\max}]$ for all $\zeta$ in the uncertainty box if and only
if nominal base dispatch satisfies tightened reserve-margin bounds. -/
theorem forall_isInResUncertaintyBox_isGenBounded_iff {nG nR : ℕ}
    {pGMin pGMax pBase α : Fin nG → ℝ} {pR : Fin nR → ℝ} {r : ℝ}
    (hα : ∀ i : Fin nG, 0 ≤ α i) (hpR : ∀ j : Fin nR, 0 ≤ pR j) (hr : 0 ≤ r) :
    (∀ ζ : Fin nR → ℝ, IsInResUncertaintyBox pR r ζ →
        IsGenBounded pGMin pGMax (resAdjustedGen pBase α ζ)) ↔
      ∀ i : Fin nG,
        pGMin i + α i * ∑ j : Fin nR, pR j * (r / 100) ≤ pBase i ∧
          pBase i ≤ pGMax i - α i * ∑ j : Fin nR, pR j * (r / 100) := by
  constructor
  · intro hrob i
    let ζPos : Fin nR → ℝ := fun j ↦ pR j * (r / 100)
    have hPos : IsInResUncertaintyBox pR r ζPos := by
      rw [isInResUncertaintyBox_iff]
      intro j
      have hb : 0 ≤ pR j * (r / 100) := mul_nonneg (hpR j) (by linarith)
      exact ⟨by dsimp only [ζPos]; linarith, le_rfl⟩
    have hNeg : IsInResUncertaintyBox pR r (-ζPos) := isInResUncertaintyBox_neg hPos
    have hlow := (hrob ζPos hPos i).1
    have hhigh := (hrob (-ζPos) hNeg i).2
    simp only [resAdjustedGen_apply, ζPos, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]
      at hlow hhigh
    exact ⟨by linarith, by linarith⟩
  · intro htight ζ hζ i
    rw [isInResUncertaintyBox_iff] at hζ
    have hsum_low : -∑ j : Fin nR, pR j * (r / 100) ≤ ∑ j : Fin nR, ζ j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ (hζ j).1
    have hsum_high : ∑ j : Fin nR, ζ j ≤ ∑ j : Fin nR, pR j * (r / 100) :=
      Finset.sum_le_sum fun j _ ↦ (hζ j).2
    have hmul_low : -(α i * ∑ j : Fin nR, pR j * (r / 100)) ≤ α i * ∑ j : Fin nR, ζ j := by
      have hm := mul_le_mul_of_nonneg_left hsum_low (hα i)
      linarith
    have hmul_high : α i * ∑ j : Fin nR, ζ j ≤ α i * ∑ j : Fin nR, pR j * (r / 100) :=
      mul_le_mul_of_nonneg_left hsum_high (hα i)
    obtain ⟨hmin_i, hmax_i⟩ := htight i
    simp only [resAdjustedGen_apply]
    exact ⟨by linarith, by linarith⟩

/-- Maximum demand-response commitment
$P_{j,\max}^{\mathrm{rd}} = \min\left(P_{\mathrm{base},j},
\frac{\pi_{s,j}}{\pi_j^{\max} - \pi^{\mathrm{RR}}} P_{\mathrm{base},j}\right)$ induced by a linear
aggregated consumer demand curve. -/
noncomputable def maxDRCommitment (pBase piS piMax piRR : ℝ) : ℝ :=
  min pBase ((piS / (piMax - piRR)) * pBase)

/-- Definitional unfolding of `maxDRCommitment`. -/
lemma maxDRCommitment_def (pBase piS piMax piRR : ℝ) :
    maxDRCommitment pBase piS piMax piRR = min pBase ((piS / (piMax - piRR)) * pBase) := by
  rfl

/-- Explicit formula for `maxDRCommitment`. -/
@[simp, grind =]
lemma maxDRCommitment_apply (pBase piS piMax piRR : ℝ) :
    maxDRCommitment pBase piS piMax piRR = min pBase ((piS / (piMax - piRR)) * pBase) := by
  rfl

/-- Maximum DR commitment is nonnegative whenever baseline load $P_{\mathrm{base}} \ge 0$,
incentive price $\pi_s \ge 0$, and retail price is strictly below demand-curve intercept
$\pi^{\mathrm{RR}} < \pi^{\max}$. -/
lemma maxDRCommitment_nonneg {pBase piS piMax piRR : ℝ}
    (hpBase : 0 ≤ pBase) (hpiS : 0 ≤ piS) (hpi : piRR < piMax) :
    0 ≤ maxDRCommitment pBase piS piMax piRR :=
  le_min hpBase (mul_nonneg (div_nonneg hpiS (sub_pos.mpr hpi).le) hpBase)

/-- Maximum DR commitment never exceeds consumer baseline load $P_{\mathrm{base}}$. -/
lemma maxDRCommitment_le_pBase (pBase piS piMax piRR : ℝ) :
    maxDRCommitment pBase piS piMax piRR ≤ pBase :=
  min_le_left _ _

/-- Full-curtailment regime characterization: for $P_{\mathrm{base}} > 0$ and
$\pi^{\mathrm{RR}} < \pi^{\max}$, `maxDRCommitment` saturates at $P_{\mathrm{base}}$ if and only if
the incentive price covers the consumer surplus margin
$\pi^{\max} - \pi^{\mathrm{RR}} \le \pi_s$. -/
theorem maxDRCommitment_eq_pBase_iff {pBase piS piMax piRR : ℝ}
    (hpBase : 0 < pBase) (hpi : piRR < piMax) :
    maxDRCommitment pBase piS piMax piRR = pBase ↔ piMax - piRR ≤ piS := by
  rw [maxDRCommitment_apply, min_eq_left_iff]
  have hsub : 0 < piMax - piRR := sub_pos.mpr hpi
  constructor
  · intro h
    have h1 : 1 ≤ piS / (piMax - piRR) :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using h) hpBase
    exact (one_le_div hsub).mp h1
  · intro h
    have h1 : 1 ≤ piS / (piMax - piRR) := (one_le_div hsub).mpr h
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hpBase.le

/-- Interior elastic-response regime characterization: for $P_{\mathrm{base}} > 0$ and
$\pi^{\mathrm{RR}} < \pi^{\max}$, `maxDRCommitment` equals the proportional incentive reduction
$(\pi_s / (\pi^{\max} - \pi^{\mathrm{RR}})) P_{\mathrm{base}}$ if and only if
$\pi_s \le \pi^{\max} - \pi^{\mathrm{RR}}$. -/
theorem maxDRCommitment_eq_incentiveShare_iff {pBase piS piMax piRR : ℝ}
    (hpBase : 0 < pBase) (hpi : piRR < piMax) :
    maxDRCommitment pBase piS piMax piRR = (piS / (piMax - piRR)) * pBase ↔
      piS ≤ piMax - piRR := by
  rw [maxDRCommitment_apply, min_eq_right_iff]
  have hsub : 0 < piMax - piRR := sub_pos.mpr hpi
  constructor
  · intro h
    have h1 : piS / (piMax - piRR) ≤ 1 :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using h) hpBase
    exact (div_le_one hsub).mp h1
  · intro h
    have h1 : piS / (piMax - piRR) ≤ 1 := (div_le_one hsub).mpr h
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hpBase.le

/-- Linear aggregated inverse demand curve
$P(q) = \pi^{\max} - \frac{\pi^{\max} - \pi^{\mathrm{RR}}}{P_{\mathrm{base}}} q$ interpolating
choke price $\pi^{\max}$ at $q = 0$ and retail price $\pi^{\mathrm{RR}}$ at baseline consumption
$q = P_{\mathrm{base}}$. -/
noncomputable def linearDemandPrice (pBase piMax piRR q : ℝ) : ℝ :=
  piMax - ((piMax - piRR) / pBase) * q

/-- Definitional unfolding of `linearDemandPrice`. -/
lemma linearDemandPrice_def (pBase piMax piRR q : ℝ) :
    linearDemandPrice pBase piMax piRR q = piMax - ((piMax - piRR) / pBase) * q := by
  rfl

/-- At zero consumption $q = 0$ with $P_{\mathrm{base}} \ne 0$, the linear inverse demand price
equals the Y-axis intercept $\pi^{\max}$. -/
@[simp, grind =]
lemma linearDemandPrice_zero {pBase : ℝ} (hpBase : pBase ≠ 0) (piMax piRR : ℝ) :
    linearDemandPrice pBase piMax piRR 0 = piMax := by
  rw [linearDemandPrice_def]
  field_simp
  ring

/-- At baseline consumption $q = P_{\mathrm{base}} \ne 0$, the linear inverse demand price equals
the retail rate $\pi^{\mathrm{RR}}$. -/
lemma linearDemandPrice_pBase {pBase : ℝ} (hpBase : pBase ≠ 0) (piMax piRR : ℝ) :
    linearDemandPrice pBase piMax piRR pBase = piRR := by
  simp only [linearDemandPrice]
  field_simp
  ring

/-- Unique demand quantity solving $P(q) = \pi^{\mathrm{RR}} + \pi_s$ along the linear inverse
demand curve when $P_{\mathrm{base}} \ne 0$ and $\pi^{\mathrm{RR}} \ne \pi^{\max}$. -/
lemma linearDemandPrice_eq_add_iff {pBase piMax piRR q piS : ℝ}
    (hpBase : pBase ≠ 0) (hpi : piRR ≠ piMax) :
    linearDemandPrice pBase piMax piRR q = piRR + piS ↔
      q = pBase - (piS / (piMax - piRR)) * pBase := by
  have hsub : piMax - piRR ≠ 0 := sub_ne_zero.mpr hpi.symm
  simp only [linearDemandPrice]
  constructor
  · intro h
    have hmul : (piMax - piRR) * q = (piMax - piRR - piS) * pBase := by
      have h1 : ((piMax - piRR) / pBase) * q = piMax - piRR - piS := by linarith
      calc (piMax - piRR) * q
        _ = (((piMax - piRR) / pBase) * q) * pBase := by field_simp
        _ = (piMax - piRR - piS) * pBase := by rw [h1]
    calc q
      _ = ((piMax - piRR) * q) / (piMax - piRR) := by field_simp
      _ = ((piMax - piRR - piS) * pBase) / (piMax - piRR) := by rw [hmul]
      _ = pBase - (piS / (piMax - piRR)) * pBase := by field_simp
  · rintro rfl
    field_simp
    ring

/-- Microeconomic derivation of `maxDRCommitment`: when incentive $\pi_s$ raises consumers'
effective opportunity price along `linearDemandPrice` to $\pi^{\mathrm{RR}} + \pi_s$, the
nonnegativity-capped load reduction $P_{\mathrm{base}} - \max(0, q)$ equals `maxDRCommitment`. -/
theorem linearDemandReduction_capped_eq_maxDRCommitment {pBase piMax piRR q piS : ℝ}
    (hpBase : 0 < pBase) (hpi : piRR < piMax)
    (hq : linearDemandPrice pBase piMax piRR q = piRR + piS) :
    pBase - max 0 q = maxDRCommitment pBase piS piMax piRR := by
  have hq_eq := (linearDemandPrice_eq_add_iff hpBase.ne' hpi.ne).mp hq
  rw [hq_eq, maxDRCommitment_apply]
  rcases le_total pBase ((piS / (piMax - piRR)) * pBase) with hle | hle
  · rw [max_eq_left (by linarith), min_eq_left hle, sub_zero]
  · rw [max_eq_right (by linarith), min_eq_right hle]
    ring

/-- Box constraints $0 \le P_j^{\mathrm{rd}} \le P_{j,\max}^{\mathrm{rd}}$ on accepted day-ahead
demand-response commitments. -/
def IsDRCommitmentBounded {nDRP : ℕ} (pRDMax pRD : Fin nDRP → ℝ) : Prop :=
  ∀ j : Fin nDRP, 0 ≤ pRD j ∧ pRD j ≤ pRDMax j

/-- Definitional unfolding of `IsDRCommitmentBounded`. -/
lemma isDRCommitmentBounded_def {nDRP : ℕ} (pRDMax pRD : Fin nDRP → ℝ) :
    IsDRCommitmentBounded pRDMax pRD = ∀ j : Fin nDRP, 0 ≤ pRD j ∧ pRD j ≤ pRDMax j := by
  rfl

/-- Unfolding equivalence for `IsDRCommitmentBounded`. -/
@[simp, grind =]
lemma isDRCommitmentBounded_iff {nDRP : ℕ} {pRDMax pRD : Fin nDRP → ℝ} :
    IsDRCommitmentBounded pRDMax pRD ↔ ∀ j : Fin nDRP, 0 ≤ pRD j ∧ pRD j ≤ pRDMax j := by
  rfl

/-- Zero DR commitment is feasible whenever all maximum DR caps are nonnegative. -/
lemma isDRCommitmentBounded_zero {nDRP : ℕ} {pRDMax : Fin nDRP → ℝ}
    (hmax : ∀ j : Fin nDRP, 0 ≤ pRDMax j) : IsDRCommitmentBounded pRDMax 0 :=
  fun j ↦ ⟨le_rfl, hmax j⟩

/-- The set of bounded DR commitments $[0, P_{\max}^{\mathrm{rd}}]$ is convex. -/
theorem convex_setOf_isDRCommitmentBounded {nDRP : ℕ} (pRDMax : Fin nDRP → ℝ) :
    Convex ℝ {pRD : Fin nDRP → ℝ | IsDRCommitmentBounded pRDMax pRD} := by
  intro x hx y hy u v hu hv huv j
  obtain ⟨hx0, hxm⟩ := hx j
  obtain ⟨hy0, hym⟩ := hy j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0), ?_⟩
  calc u * x j + v * y j
    _ ≤ u * pRDMax j + v * pRDMax j :=
      add_le_add (mul_le_mul_of_nonneg_left hxm hu) (mul_le_mul_of_nonneg_left hym hv)
    _ = (u + v) * pRDMax j := by ring
    _ = pRDMax j := by rw [huv, one_mul]

/-- Joint state-level operational feasibility for SED-DR-EnU bundling energy adequacy, PTDF line
flow thermal limits, thermal generator bounds, and day-ahead DR commitment limits. -/
def IsSEDDREnUStateFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pGMin pGMax : Fin nG → ℝ) (fMax : Fin nL → ℝ)
    (pRDMax : Fin nDRP → ℝ) (pR : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (pG : Fin nG → ℝ) (pRD pEnU : Fin nDRP → ℝ) (ζ : Fin nR → ℝ) : Prop :=
  IsEnergyAdequate pG pR pEnU pL ∧
    IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL fMax ∧
    IsGenBounded pGMin pGMax pG ∧
    IsDRCommitmentBounded pRDMax pRD

/-- Definitional unfolding of `IsSEDDREnUStateFeasible`. -/
lemma isSEDDREnUStateFeasible_def {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pGMin pGMax : Fin nG → ℝ) (fMax : Fin nL → ℝ)
    (pRDMax : Fin nDRP → ℝ) (pR : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (pG : Fin nG → ℝ) (pRD pEnU : Fin nDRP → ℝ) (ζ : Fin nR → ℝ) :
    IsSEDDREnUStateFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL pG pRD pEnU ζ =
      (IsEnergyAdequate pG pR pEnU pL ∧
        IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL fMax ∧
        IsGenBounded pGMin pGMax pG ∧
        IsDRCommitmentBounded pRDMax pRD) := by
  rfl

/-- Unfolding equivalence for `IsSEDDREnUStateFeasible`. -/
@[simp, grind =]
lemma isSEDDREnUStateFeasible_iff {nL nNonSlack nG nDRP nR nB : ℕ}
    {L : Matrix (Fin nL) (Fin nNonSlack) ℝ}
    {I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ} {I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ}
    {I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ} {I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ}
    {pGMin pGMax : Fin nG → ℝ} {fMax : Fin nL → ℝ}
    {pRDMax : Fin nDRP → ℝ} {pR : Fin nR → ℝ} {pL : Fin nB → ℝ}
    {pG : Fin nG → ℝ} {pRD pEnU : Fin nDRP → ℝ} {ζ : Fin nR → ℝ} :
    IsSEDDREnUStateFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL pG pRD pEnU ζ ↔
      IsEnergyAdequate pG pR pEnU pL ∧
        IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG pEnU pR ζ pL fMax ∧
        IsGenBounded pGMin pGMax pG ∧
        IsDRCommitmentBounded pRDMax pRD := by
  rfl

/-! ### Standing-Assumption-Compliant Counterexample to Double-Counted Variance Penalty -/

/-- On the uniform two-state empirical probability space $\Omega = \mathrm{Bool}$ with
$\mu = \frac{1}{2}(\delta_{\mathrm{true}} + \delta_{\mathrm{false}})$, there exist concrete
2-bus, 1-line, 2-generator, 1-RES, 1-DRP parameters satisfying every standing and operational
assumption of SED-DR-EnU such that adding $\sum_i a_i' \alpha_i^2$ inside the expectation on top
of random recourse generation cost $C(P_G(\omega))$ strictly exceeds — and hence differs from —
the true expected supply-side cost by $\sum_i a_i' \alpha_i^2 > 0$. -/
theorem exists_doubleCounted_eq4_ne_integral_supplyCost :
    let μ : Measure Bool :=
      (TauCeti.Probability.empiricalFiniteMeasure ![true, false] : Measure Bool)
    ∃ (a b pBase pGMin pGMax : Fin 2 → ℝ)
      (pR : Fin 1 → ℝ) (r : ℝ) (ζ : Bool → Fin 1 → ℝ)
      (lam : Matrix (Fin 1) (Fin 1) ℝ)
      (h : Fin 1 → ℝ → ℝ → ℝ) (pRD piDR pConsumerBase piS piMax : Fin 1 → ℝ)
      (piRR : ℝ) (ε : Bool → Fin 1 → ℝ)
      (L : Matrix (Fin 1) (Fin 1) ℝ)
      (I₁ : Matrix (Fin 1) (Fin 2) ℝ) (I₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (I₃ : Matrix (Fin 1) (Fin 1) ℝ) (I₄ : Matrix (Fin 1) (Fin 2) ℝ)
      (fMax : Fin 1 → ℝ) (pL : Fin 2 → ℝ),
      let α := participationFactor a
      let pRDMax : Fin 1 → ℝ :=
        fun j ↦ maxDRCommitment (pConsumerBase j) (piS j) (piMax j) piRR
      let pEnU : Bool → Fin 1 → ℝ := fun ω ↦ endogenousDRResponse h pRD (ε ω)
      (∀ i : Fin 2, 0 < a i) ∧
      (∀ i : Fin 2, 0 < b i) ∧
      0 ≤ r ∧
      (∀ j : Fin 1, 0 < pR j) ∧
      (∀ ω : Bool, IsInResUncertaintyBox pR r (ζ ω)) ∧
      (∀ j : Fin 1, MemLp (fun ω ↦ ζ ω j) 2 μ) ∧
      (∀ j : Fin 1, ∫ ω, ζ ω j ∂μ = 0) ∧
      (∀ j k : Fin 1,
        lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ) ∧
      (∀ j : Fin 1, piRR < piMax j) ∧
      (∀ ω : Bool,
        IsSEDDREnUStateFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
          (resAdjustedGen pBase α (ζ ω)) pRD (pEnU ω) (ζ ω)) ∧
      0 < ∑ i : Fin 2, varianceAdjustedCoeff lam a i * α i ^ 2 ∧
      ∫ ω, (totalGenCost a b (resAdjustedGen pBase α (ζ ω)) +
          ∑ i : Fin 2, varianceAdjustedCoeff lam a i * α i ^ 2 +
          drOfferCost (pEnU ω) piDR) ∂μ ≠
        ∫ ω, (totalGenCost a b (resAdjustedGen pBase α (ζ ω)) +
          drOfferCost (pEnU ω) piDR) ∂μ := by
  intro μ
  let a : Fin 2 → ℝ := ![1, 3]
  let b : Fin 2 → ℝ := ![10, 20]
  let pBase : Fin 2 → ℝ := ![30, 20]
  let pGMin : Fin 2 → ℝ := ![0, 0]
  let pGMax : Fin 2 → ℝ := ![60, 60]
  let pR : Fin 1 → ℝ := ![20]
  let r : ℝ := 20
  let ζ : Bool → Fin 1 → ℝ := fun ω _ ↦ if ω then 4 else -4
  let lam : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![16]]
  let h : Fin 1 → ℝ → ℝ → ℝ := fun _ p e ↦ (4 / 5) * p + e
  let pRD : Fin 1 → ℝ := ![10]
  let piDR : Fin 1 → ℝ := ![100]
  let pConsumerBase : Fin 1 → ℝ := ![60]
  let piS : Fin 1 → ℝ := ![100]
  let piMax : Fin 1 → ℝ := ![400]
  let piRR : ℝ := 100
  let ε : Bool → Fin 1 → ℝ := fun ω _ ↦ if ω then 1 else -1
  let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let I₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let I₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let I₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let I₄ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let fMax : Fin 1 → ℝ := ![50]
  let pL : Fin 2 → ℝ := ![25, 30]
  have hα0 : participationFactor a 0 = 3 / 4 := by
    simp only [participationFactor_apply, Fin.sum_univ_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hα1 : participationFactor a 1 = 1 / 4 := by
    simp only [participationFactor_apply, Fin.sum_univ_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hmean0 : ∫ ω, ζ ω 0 ∂μ = 0 := by
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp [Fin.sum_univ_two, ζ]
  have hvar_pos :
      0 < ∑ i : Fin 2, varianceAdjustedCoeff lam a i * (participationFactor a i) ^ 2 := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, varianceAdjustedCoeff_apply, hα0, hα1, lam, a,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨a, b, pBase, pGMin, pGMax, pR, r, ζ, lam, h, pRD, piDR, pConsumerBase, piS, piMax,
    piRR, ε, L, I₁, I₂, I₃, I₄, fMax, pL,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvar_pos, ?_⟩
  · intro i; fin_cases i <;> norm_num [a]
  · intro i; fin_cases i <;> norm_num [b]
  · norm_num [r]
  · intro j; fin_cases j; norm_num [pR]
  · intro ω
    rw [isInResUncertaintyBox_iff]
    intro j
    fin_cases j
    cases ω <;> norm_num [pR, r, ζ]
  · intro _
    exact MemLp.of_discrete
  · intro j
    fin_cases j
    exact hmean0
  · intro j k
    fin_cases j
    fin_cases k
    rw [ProbabilityTheory.covariance, hmean0,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Fintype.card_fin, smul_eq_mul, lam, ζ]
    norm_num
  · intro j; fin_cases j; norm_num [piRR, piMax]
  · intro ω
    rw [isSEDDREnUStateFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isEnergyAdequate_iff]
      cases ω <;>
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, resAdjustedGen_apply,
          endogenousDRResponse_apply, hα0, hα1, pL, pBase, pR, pRD, h, ζ, ε,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num
    · rw [isLineFlowFeasible_iff]
      intro l
      fin_cases l
      cases ω <;>
        simp only [linePowerFlow, nodalNetInjection, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_one, resAdjustedGen_apply, endogenousDRResponse_apply, hα0, hα1,
          L, I₁, I₂, I₃, I₄, pBase, pRD, pR, pL, fMax, h, ζ, ε, Pi.add_apply, Pi.sub_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num
    · rw [isGenBounded_iff]
      intro i
      fin_cases i <;> cases ω <;>
        simp only [resAdjustedGen_apply, participationFactor_apply, Fin.sum_univ_two,
          Fin.sum_univ_one, a, pGMin, pGMax, pBase, ζ, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;>
        norm_num
    · rw [isDRCommitmentBounded_iff]
      intro j
      fin_cases j
      simp only [maxDRCommitment_apply, pRD, pConsumerBase, piS, piMax, piRR]
      norm_num
  · let c : ℝ := ∑ i : Fin 2, varianceAdjustedCoeff lam a i * (participationFactor a i) ^ 2
    let g : Bool → ℝ := fun ω ↦
      totalGenCost a b (resAdjustedGen pBase (participationFactor a) (ζ ω)) +
        drOfferCost (endogenousDRResponse h pRD (ε ω)) piDR
    have heq : (fun ω : Bool ↦
        totalGenCost a b (resAdjustedGen pBase (participationFactor a) (ζ ω)) + c +
          drOfferCost (endogenousDRResponse h pRD (ε ω)) piDR) = fun ω ↦ g ω + c := by
      ext ω
      simp only [g]
      ring
    change (∫ ω, (totalGenCost a b (resAdjustedGen pBase (participationFactor a) (ζ ω)) + c +
        drOfferCost (endogenousDRResponse h pRD (ε ω)) piDR) ∂μ) ≠ ∫ ω, g ω ∂μ
    rw [heq, integral_add Integrable.of_finite (integrable_const c), integral_const, probReal_univ,
      one_smul]
    linarith [hvar_pos]

end Papers.arxiv_2212_09160

end
