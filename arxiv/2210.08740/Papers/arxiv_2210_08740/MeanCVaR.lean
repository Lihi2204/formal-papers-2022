module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Peter W. Glynn, "Risk-Sensitive
   Markov Decision Processes with Long-Run CVaR Criterion", arXiv:2210.08740 (v1),
   https://arxiv.org/abs/2210.08740v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08740.MixedSensitivity

/-!
# Long-Run Mean-CVaR Optimization for Markov Decision Processes

Formalizes Section 4.1 (`CVaR_MDP_v16.tex:935-1008`, Remark 4) of Li Xia and Peter W. Glynn,
*"Risk-Sensitive Markov Decision Processes with Long-Run CVaR Criterion"* (`arXiv:2210.08740v1`),
under standard Lean axioms:

- **Combined objective & symmetries**:
  `meanCVaRCost`, `longRunMeanCVaR`, `pseudoMeanCVaR`, `pseudoMeanCVaR_eq_policyAverageCost`,
  `longRunMeanCVaR_le_pseudoMeanCVaR`, `longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR`,
  `isLeast_range_pseudoMeanCVaR`, and `neg_longRunMeanCVaR_eq`.
- **Potential, difference formula & Bellman equations (Eq. (30), Remark 4)**:
  `meanCVaRPotential`, `isPolicyPoisson_meanCVaRPotential`,
  `tendsto_sum_meanCVaRCost_sub_eq_meanCVaRPotential`, `meanCVaR_sub_meanCVaR`,
  `meanCVaR_le_of_improve`, `meanCVaR_lt_of_strict_improve`, `meanCVaRQValue`,
  `IsBellmanLocalOptimalMeanCVaR`, `IsBellmanLocalOptimalMeanCVaREq`,
  `isBellmanLocalOptimalMeanCVaR_iff_eq`, `meanCVaR_bellmanLocalOptimality_of_optimal`,
  `isBellmanLocalOptimalMeanCVaR_of_optimal`.
- **Sensitivity, local optimality, bilevel reductions & policy iteration (Eq. (29), Remark 4)**:
  `hasDerivWithinAt_mixedPolicy_longRunMeanCVaR`,
  `hasDerivWithinAt_mixedPolicy_longRunMeanCVaR_general`, `IsLocalOptimalMeanCVaR`,
  `isLocalOptimalMeanCVaR_iff_bellmanLocalOptimality_of_cdf_gt`,
  `isLocalOptimalMeanCVaR_iff_forall_active_bellman`, `randomizedMeanCVaRSet`,
  `exists_deterministic_optimal_meanCVaR`, `bilevel_meanCVaR_real_reduction`,
  `bilevel_meanCVaR_real_reduction_explicit`, `bilevel_meanCVaR_real_swap`,
  `meanCVaRPolicyIterStep`, `meanCVaRPolicyIter`, `exists_meanCVaRPolicyIter_fixedPoint`,
  `exists_meanCVaRPolicyIter_fixedPoint_and_localOptimal`,
  `meanCVaRPolicyIter_converges_localOptimal`.

## Formalization notes

In Remark 4 (`CVaR_MDP_v16.tex:991-1008`), the paper extends Lemma 4, Theorem 4, and Theorem 5 to
mean-$\mathrm{CVaR}$ unconditionally. Just as in the pure $\mathrm{CVaR}$ setting, when
$F^d(\mathrm{VaR}^d) = \alpha$ a Bellman-stationary policy and fixed point of mean-$\mathrm{CVaR}$
policy iteration can have a strictly negative right-hand directional derivative and fail local
optimality even for $\beta > 0$ (see `Papers.arxiv_2210_08740.counterexample_meanCVaR_beta_pos` in
`Witnesses.lean`). Under the sharp quantile non-degeneracy hypothesis
$F^d(\mathrm{VaR}^d) > \alpha$, the Remark 4 sensitivity, local-optimality, and convergence claims
hold verbatim; unconditionally, `hasDerivWithinAt_mixedPolicy_longRunMeanCVaR_general`,
`isBellmanLocalOptimalMeanCVaR_of_isLocalOptimalMeanCVaR`,
`isLocalOptimalMeanCVaR_iff_forall_active_bellman`, and `exists_meanCVaRPolicyIter_fixedPoint`
establish the exact Danskin derivative, active-minimizer characterization, and finite convergence to
a Bellman fixed point.
-/

public section

namespace Papers.arxiv_2210_08740

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Combined Mean-CVaR Objective, Return Symmetry, and Potential Series -/

section MeanCVaRDefinitions

/-- Combined pseudo-CVaR and mean cost $f_\beta(y, i, a) := y + \frac{1}{1 - \alpha}
\max(c(i, a) - y, 0) + \beta\, c(i, a)$. -/
noncomputable def meanCVaRCost {S A : Type*} (c : S → A → ℝ) (α β y : ℝ) (s : S) (a : A) : ℝ :=
  pseudoCost c α y s a + β * c s a

/-- Definitional equality for `Papers.arxiv_2210_08740.meanCVaRCost`. -/
lemma meanCVaRCost_def {S A : Type*} (c : S → A → ℝ) (α β y : ℝ) :
    meanCVaRCost c α β y = fun s a ↦ pseudoCost c α y s a + β * c s a :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.meanCVaRCost`. -/
@[simp, grind =]
lemma meanCVaRCost_apply {S A : Type*} (c : S → A → ℝ) (α β y : ℝ) (s : S) (a : A) :
    meanCVaRCost c α β y s a = pseudoCost c α y s a + β * c s a :=
  by rfl

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Long-run mean-$\mathrm{CVaR}$ objective $\mathrm{CVaR}^\pi + \beta\, \eta^\pi(c)$. -/
noncomputable def longRunMeanCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  longRunCVaR c α hPπ + β * policyAverageCost c hPπ

/-- Definitional equality for `Papers.arxiv_2210_08740.longRunMeanCVaR`. -/
lemma longRunMeanCVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    longRunMeanCVaR c α β hPπ = longRunCVaR c α hPπ + β * policyAverageCost c hPπ :=
  by rfl

/-- Long-run pseudo-mean-$\mathrm{CVaR}$ objective $\eta^\pi(f_\beta(y)) =
\widetilde{\mathrm{CVaR}}^\pi(y) + \beta\, \eta^\pi(c)$. -/
noncomputable def pseudoMeanCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : ℝ :=
  pseudoCVaR c α hPπ y + β * policyAverageCost c hPπ

/-- Definitional equality for `Papers.arxiv_2210_08740.pseudoMeanCVaR`. -/
lemma pseudoMeanCVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    pseudoMeanCVaR c α β hPπ = fun y ↦ pseudoCVaR c α hPπ y + β * policyAverageCost c hPπ :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.pseudoMeanCVaR`. -/
@[simp, grind =]
lemma pseudoMeanCVaR_apply {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    pseudoMeanCVaR c α β hPπ y = pseudoCVaR c α hPπ y + β * policyAverageCost c hPπ :=
  by rfl

/-- `pseudoMeanCVaR c α β hPπ y` equals `policyAverageCost (meanCVaRCost c α β y) hPπ`. -/
theorem pseudoMeanCVaR_eq_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    pseudoMeanCVaR c α β hPπ y = policyAverageCost (meanCVaRCost c α β y) hPπ := by
  rw [pseudoMeanCVaR_apply, pseudoCVaR_eq_policyAverageCost, policyAverageCost_def,
    policyAverageCost_def, policyAverageCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [mdpPolicyCost_apply, meanCVaRCost_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- `longRunMeanCVaR` is bounded above by `pseudoMeanCVaR` for every $y \in \mathbb{R}$. -/
theorem longRunMeanCVaR_le_pseudoMeanCVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    longRunMeanCVaR c α β hPπ ≤ pseudoMeanCVaR c α β hPπ y :=
  add_le_add_left (longRunCVaR_le_pseudoCVaR c hα hπ hPπ y) _

/-- Evaluation identity `longRunMeanCVaR c α β hPπ = pseudoMeanCVaR c α β hPπ (longRunVaR c α hPπ)`.
-/
theorem longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    longRunMeanCVaR c α β hPπ = pseudoMeanCVaR c α β hPπ (longRunVaR c α hPπ) := by
  rw [longRunMeanCVaR_def, pseudoMeanCVaR_apply, longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ]

/-- Variational characterization: `longRunMeanCVaR c α β hPπ` minimizes `pseudoMeanCVaR c α β hPπ`.
-/
theorem isLeast_range_pseudoMeanCVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsLeast (Set.range (pseudoMeanCVaR c α β hPπ)) (longRunMeanCVaR c α β hPπ) :=
  ⟨⟨longRunVaR c α hPπ, (longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β hπ hPπ).symm⟩,
    by rintro _ ⟨y, rfl⟩; exact longRunMeanCVaR_le_pseudoMeanCVaR c hα β hπ hPπ y⟩

/-- **Return-risk sign symmetry** (`CVaR_MDP_v16.tex:985-989`): minimizing
$\mathrm{CVaR}^\pi +
  \beta \eta^\pi(c)$ equals maximizing $\beta \eta^\pi(-c) - \mathrm{CVaR}^\pi$. -/
theorem neg_longRunMeanCVaR_eq {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    -(longRunMeanCVaR c α β hPπ) = β * policyAverageCost (-c) hPπ - longRunCVaR c α hPπ := by
  rw [longRunMeanCVaR_def, policyAverageCost_def, policyAverageCost_def]
  have hneg : ∑ s : S, policyStationary hPπ s * mdpPolicyCost (-c) π s =
      - ∑ s : S, policyStationary hPπ s * mdpPolicyCost c π s := by
    simp only [mdpPolicyCost_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [hneg]; ring

/-- Combined potential function $g^d_\beta(y)$ (Eq. (30), `CVaR_MDP_v16.tex:1003-1008`,
Remark 4). -/
noncomputable def meanCVaRPotential {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : S → ℝ :=
  policyBias (meanCVaRCost c α β y) hPπ

/-- Definitional equality for `Papers.arxiv_2210_08740.meanCVaRPotential`. -/
lemma meanCVaRPotential_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    meanCVaRPotential c α β hPπ y = policyBias (meanCVaRCost c α β y) hPπ :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.meanCVaRPotential`. -/
@[simp, grind =]
lemma meanCVaRPotential_apply {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) (s : S) :
    meanCVaRPotential c α β hPπ y s = policyBias (meanCVaRCost c α β y) hPπ s :=
  by rfl

/-- `meanCVaRPotential c α β hPπ y` solves the policy Poisson equation for `meanCVaRCost c α β y`.
-/
theorem isPolicyPoisson_meanCVaRPotential {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    IsPolicyPoisson P (meanCVaRCost c α β y) π (pseudoMeanCVaR c α β hPπ y)
      (meanCVaRPotential c α β hPπ y) := by
  rw [pseudoMeanCVaR_eq_policyAverageCost, meanCVaRPotential_def]
  exact isPolicyPoisson_policyAverageCost_policyBias (meanCVaRCost c α β y) hPπ

/-- **Infinite-horizon series characterization of `meanCVaRPotential`**:
for any unichain aperiodic stationary policy `π`, the expected cumulative centered combined cost
series converges to `meanCVaRPotential c α β hPπ y i` as $T \to \infty$. -/
theorem tendsto_sum_meanCVaRCost_sub_eq_meanCVaRPotential
    {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) (y : ℝ) (i : S) :
    Tendsto
      (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1),
        (((mdpPolicyTransitionMatrix P π) ^ t *ᵥ
          (mdpPolicyCost (meanCVaRCost c α β y) π -
            pseudoMeanCVaR c α β hPπ y • (1 : S → ℝ))) i))
      atTop (𝓝 (meanCVaRPotential c α β hPπ y i)) := by
  let M := mdpPolicyTransitionMatrix P π
  let r := mdpPolicyCost (meanCVaRCost c α β y) π
  have hstat_r : hPπ.stationaryMatrix *ᵥ r = pseudoMeanCVaR c α β hPπ y • (1 : S → ℝ) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, pseudoMeanCVaR_eq_policyAverageCost,
        policyAverageCost_def,
      policyStationary_apply, r]
  have hterm (t : ℕ) : (M ^ t *ᵥ (r - pseudoMeanCVaR c α β hPπ y • (1 : S → ℝ))) i =
      ((M ^ t - hPπ.stationaryMatrix) *ᵥ r) i := by
    rw [← hstat_r, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      hPπ.pow_mul_stationaryMatrix t]
  have hsum_eq (T : ℕ) : (∑ t ∈ Finset.range (T + 1),
        (M ^ t *ᵥ (r - pseudoMeanCVaR c α β hPπ y • (1 : S → ℝ))) i) =
      ∑ j : S, (∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix)) i j * r j := by
    simp_rw [hterm]
    rw [← Finset.sum_apply i (Finset.range (T + 1))
      (fun t ↦ (M ^ t - hPπ.stationaryMatrix) *ᵥ r), ← Matrix.sum_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]
  have hlim_mat : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix))
      atTop (𝓝 hPπ.deviationMatrix) :=
    (hPπ.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
      (fun x _ ↦ (Matrix.isAperiodic_iff M).mp hAp x)).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun T : ℕ ↦
        ∑ j : S, (∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix)) i j * r j)
      atTop (𝓝 (∑ j : S, hPπ.deviationMatrix i j * r j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_mat i) j).mul_const (r j))
  have hrhs : (∑ j : S, hPπ.deviationMatrix i j * r j) = meanCVaRPotential c α β hPπ y i := by
    rw [meanCVaRPotential, policyBias_apply, Matrix.mulVec, dotProduct]
  rw [hrhs] at hlim; exact hlim.congr fun T ↦ (hsum_eq T).symm

end MeanCVaRDefinitions

/-! ### 2. Mean-CVaR Difference Formula, Policy Improvement, and Bellman Equations -/

section MeanCVaRDifferenceAndBellman

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

omit [DecidableEq S] [Fintype A] in
private lemma sum_sub_mul (f g h : S → ℝ) :
    (∑ j : S, (f j - g j) * h j) = (∑ j : S, f j * h j) - ∑ j : S, g j * h j := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]

/-- **Long-run mean-CVaR difference formula** (Lemma 2 analog, Remark 4). -/
theorem meanCVaR_sub_meanCVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain) :
    longRunMeanCVaR c α β hPd' - longRunMeanCVaR c α β hPd =
      (∑ i : S, policyStationary hPd' i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) *
            meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
          meanCVaRCost c α β (longRunVaR c α hPd) i (d' i) -
          meanCVaRCost c α β (longRunVaR c α hPd) i (d i))) +
      cvarDistortionGap c α hPd hPd' := by
  let y₀ := longRunVaR c α hPd
  have h1 := longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd
  have hdiff := policyAverageCost_sub_policyAverageCost (meanCVaRCost c α β y₀) hPd hPd'
  rw [← pseudoMeanCVaR_eq_policyAverageCost, ← pseudoMeanCVaR_eq_policyAverageCost] at hdiff
  rw [cvarDistortionGap_def, longRunMeanCVaR_def, h1,
    show pseudoMeanCVaR c α β hPd y₀ = pseudoCVaR c α hPd y₀ + β * policyAverageCost c hPd from rfl,
    show longRunCVaR c α hPd' + β * policyAverageCost c hPd' -
        (pseudoCVaR c α hPd y₀ + β * policyAverageCost c hPd) =
      (pseudoMeanCVaR c α β hPd' y₀ - pseudoMeanCVaR c α β hPd y₀) +
        (longRunCVaR c α hPd' - pseudoCVaR c α hPd' y₀) by
      simp only [pseudoMeanCVaR_apply]; ring,
    hdiff, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have hp := isPolicyPoisson_policyAverageCost_policyBias (meanCVaRCost c α β y₀) hPd i
  rw [← pseudoMeanCVaR_eq_policyAverageCost] at hp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    mdpPolicyCost_deterministicPolicyMatrix, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    Matrix.mulVec, dotProduct, meanCVaRPotential] at hp ⊢
  rw [sum_sub_mul]; linarith

/-- **Mean-CVaR policy improvement monotonicity** (Theorem 1 part 1 analog, Remark 4). -/
theorem meanCVaR_le_of_improve {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i (d' i) ≤
      (∑ j : S, P i (d i) j * meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i (d i)) :
    longRunMeanCVaR c α β hPd' ≤ longRunMeanCVaR c α β hPd := by
  have hdiff := meanCVaR_sub_meanCVaR c hα β hPd hPd'
  have hgap := cvarDistortionGap_nonpos c hα
    (isStochasticMatrix_deterministicPolicyMatrix d') hPd hPd'
  have hsum : ∑ i : S, policyStationary hPd' i *
      ((∑ j : S, (P i (d' i) j - P i (d i) j) *
          meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i (d' i) -
        meanCVaRCost c α β (longRunVaR c α hPd) i (d i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos ((isProbDist_policyStationary hPd').nonneg i) ?_
    rw [sum_sub_mul]; linarith [himp i]
  linarith

/-- **Strict mean-CVaR policy improvement** (Theorem 1 part 2 analog, Remark 4): under
irreducibility of `P^{d'}`, weak improvement at all states and strict improvement at `i₀ : S`
strictly decreases `longRunMeanCVaR`. -/
theorem meanCVaR_lt_of_strict_improve {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (hIrr' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsIrreducible)
    (himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i (d' i) ≤
      (∑ j : S, P i (d i) j * meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i (d i))
    {i₀ : S}
    (hstrict :
      (∑ j : S, P i₀ (d' i₀) j * meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i₀ (d' i₀) <
      (∑ j : S, P i₀ (d i₀) j * meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i₀ (d i₀)) :
    longRunMeanCVaR c α β hPd' < longRunMeanCVaR c α β hPd := by
  have : Nonempty S := hPd'.nonempty
  have hi₀ : i₀ ∈ hPd'.uniqueClosedClass := by
    rw [hIrr'.uniqueClosedClass_eq_univ]; exact Set.mem_univ i₀
  have hdiff := meanCVaR_sub_meanCVaR c hα β hPd hPd'
  have hgap := cvarDistortionGap_nonpos c hα
    (isStochasticMatrix_deterministicPolicyMatrix d') hPd hPd'
  have hsum : ∑ i : S, policyStationary hPd' i *
      ((∑ j : S, (P i (d' i) j - P i (d i) j) *
          meanCVaRPotential c α β hPd (longRunVaR c α hPd) j) +
        meanCVaRCost c α β (longRunVaR c α hPd) i (d' i) -
        meanCVaRCost c α β (longRunVaR c α hPd) i (d i)) < ∑ _i : S, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · refine mul_nonpos_of_nonneg_of_nonpos ((isProbDist_policyStationary hPd').nonneg i) ?_
      rw [sum_sub_mul]; linarith [himp i]
    · refine mul_neg_of_pos_of_neg
        ((policyStationary_pos_iff_mem_uniqueClosedClass hPd' i₀).mpr hi₀) ?_
      rw [sum_sub_mul]; linarith [hstrict]
  simp only [Finset.sum_const_zero] at hsum; linarith

/-- State-action Q-value $Q_\beta(i, a) = f_\beta(y, i, a) + \sum_{j \in S} P(i, a, j)\, g(j)$
(Remark 4). -/
noncomputable def meanCVaRQValue (P : S → A → S → ℝ) (c : S → A → ℝ) (α β y : ℝ)
    (g : S → ℝ) (i : S) (a : A) : ℝ :=
  meanCVaRCost c α β y i a + ∑ j : S, P i a j * g j

omit [DecidableEq S] [Fintype A] in
/-- Definitional equality for `Papers.arxiv_2210_08740.meanCVaRQValue`. -/
lemma meanCVaRQValue_def (P : S → A → S → ℝ) (c : S → A → ℝ) (α β y : ℝ) (g : S → ℝ) :
    meanCVaRQValue P c α β y g = fun i a ↦ meanCVaRCost c α β y i a + ∑ j : S, P i a j * g j :=
  by rfl

omit [DecidableEq S] [Fintype A] in
/-- Pointwise evaluation of `Papers.arxiv_2210_08740.meanCVaRQValue`. -/
@[simp, grind =]
lemma meanCVaRQValue_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (α β y : ℝ) (g : S → ℝ)
    (i : S) (a : A) :
    meanCVaRQValue P c α β y g i a = meanCVaRCost c α β y i a + ∑ j : S, P i a j * g j :=
  by rfl

/-- **Mean-CVaR Bellman local optimality condition (action-minimizer form)** (Remark 4,
Eq. (21) analog, `CVaR_MDP_v16.tex:636-640,991-1008`). -/
def IsBellmanLocalOptimalMeanCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) : Prop :=
  ∀ (i : S) (a : A),
    meanCVaRQValue P c α β (longRunVaR c α hPd)
        (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i (d i) ≤
      meanCVaRQValue P c α β (longRunVaR c α hPd)
        (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i a

/-- Definitional equality for `Papers.arxiv_2210_08740.IsBellmanLocalOptimalMeanCVaR`. -/
lemma isBellmanLocalOptimalMeanCVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsBellmanLocalOptimalMeanCVaR c α β hPd =
      (∀ (i : S) (a : A),
        meanCVaRQValue P c α β (longRunVaR c α hPd)
            (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i (d i) ≤
          meanCVaRQValue P c α β (longRunVaR c α hPd)
            (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i a) :=
  by rfl

/-- **Mean-CVaR Bellman local optimality equation (fixed-point form)** (Remark 4,
Eq. (22) analog, `CVaR_MDP_v16.tex:641-645,991-1008`). -/
def IsBellmanLocalOptimalMeanCVaREq [Nonempty A] {P : S → A → S → ℝ} (c : S → A → ℝ)
    (α β : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) : Prop :=
  ∀ i : S,
    meanCVaRPotential c α β hPd (longRunVaR c α hPd) i + longRunMeanCVaR c α β hPd =
      Finset.univ.inf' Finset.univ_nonempty fun a : A ↦
        meanCVaRQValue P c α β (longRunVaR c α hPd)
          (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i a

/-- Definitional equality for `Papers.arxiv_2210_08740.IsBellmanLocalOptimalMeanCVaREq`. -/
lemma isBellmanLocalOptimalMeanCVaREq_def [Nonempty A] {P : S → A → S → ℝ} (c : S → A → ℝ)
    (α β : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsBellmanLocalOptimalMeanCVaREq c α β hPd =
      (∀ i : S,
        meanCVaRPotential c α β hPd (longRunVaR c α hPd) i + longRunMeanCVaR c α β hPd =
          Finset.univ.inf' Finset.univ_nonempty fun a : A ↦
            meanCVaRQValue P c α β (longRunVaR c α hPd)
              (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i a) :=
  by rfl

/-- **Equivalence of the action-minimizer and fixed-point mean-CVaR Bellman equations**
(Theorem 4 analog, Remark 4). -/
theorem isBellmanLocalOptimalMeanCVaR_iff_eq [Nonempty A] {P : S → A → S → ℝ}
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsBellmanLocalOptimalMeanCVaR c α β hPd ↔ IsBellmanLocalOptimalMeanCVaREq c α β hPd := by
  have hpoiss (i : S) :
      meanCVaRPotential c α β hPd (longRunVaR c α hPd) i + longRunMeanCVaR c α β hPd =
        meanCVaRQValue P c α β (longRunVaR c α hPd)
          (meanCVaRPotential c α β hPd (longRunVaR c α hPd)) i (d i) := by
    have hp := isPolicyPoisson_meanCVaRPotential c α β hPd (longRunVaR c α hPd) i
    simp only [mdpPolicyCost_deterministicPolicyMatrix,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hp
    rw [longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
      (isStochasticMatrix_deterministicPolicyMatrix d) hPd, meanCVaRQValue_apply]
    linarith
  constructor
  · intro hmin i; rw [hpoiss i]
    exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ hmin i a)
      (Finset.inf'_le _ (Finset.mem_univ (d i)))
  · intro heq i a; have hi := heq i; rw [hpoiss i] at hi; rw [hi]
    exact Finset.inf'_le _ (Finset.mem_univ a)

/-- **Mean-CVaR Bellman local optimality necessary condition** (Theorem 4 analog, Remark 4): in
an ergodic MDP (`IsErgodicMDP P`), any deterministic policy `dStar` minimizing `longRunMeanCVaR`
satisfies the mean-$\mathrm{CVaR}$ Bellman inequality at every state and action. -/
theorem meanCVaR_bellmanLocalOptimality_of_optimal {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {dStar : S → A}
    (hopt : ∀ d : S → A,
      longRunMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic dStar) ≤
        longRunMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic d))
    (i : S) (a : A) :
    let hPdStar := hE.isUnichainMDP.isUnichain_deterministic dStar
    (∑ j : S, P i (dStar i) j * meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
        meanCVaRCost c α β (longRunVaR c α hPdStar) i (dStar i) ≤
      (∑ j : S, P i a j * meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
        meanCVaRCost c α β (longRunVaR c α hPdStar) i a := by
  intro hPdStar; by_contra hlt; push Not at hlt
  let d' := Function.update dStar i a
  let hPd' := hE.isUnichainMDP.isUnichain_deterministic d'
  have himp : ∀ s : S,
      (∑ j : S, P s (d' s) j * meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
        meanCVaRCost c α β (longRunVaR c α hPdStar) s (d' s) ≤
      (∑ j : S, P s (dStar s) j * meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
        meanCVaRCost c α β (longRunVaR c α hPdStar) s (dStar s) := fun s ↦ by
    by_cases hs : s = i
    · subst hs; simp only [d', Function.update_self]; exact hlt.le
    · simp only [d', Function.update_of_ne hs, le_rfl]
  have hstrict :
      (∑ j : S, P i (d' i) j * meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
        meanCVaRCost c α β (longRunVaR c α hPdStar) i (d' i) <
      (∑ j : S, P i (dStar i) j * meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
        meanCVaRCost c α β (longRunVaR c α hPdStar) i (dStar i) := by
    simpa only [d', Function.update_self] using hlt
  exact not_lt_of_ge (hopt d') (meanCVaR_lt_of_strict_improve c hα β hPdStar hPd'
    (hE.isIrreducible_deterministic d') himp hstrict)

/-- **Necessity of both mean-CVaR Bellman local optimality equations** (Theorem 4 analog,
Remark 4). -/
theorem isBellmanLocalOptimalMeanCVaR_of_optimal [Nonempty A] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    {dStar : S → A}
    (hopt : ∀ d : S → A,
      longRunMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic dStar) ≤
        longRunMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic d)) :
    IsBellmanLocalOptimalMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic dStar) ∧
      IsBellmanLocalOptimalMeanCVaREq c α β (hE.isUnichainMDP.isUnichain_deterministic dStar) := by
  let hPd := hE.isUnichainMDP.isUnichain_deterministic dStar
  have h1 : IsBellmanLocalOptimalMeanCVaR c α β hPd := fun i a ↦ by
    have h := meanCVaR_bellmanLocalOptimality_of_optimal hE c hα β hopt i a
    simp only [meanCVaRQValue_apply]; linarith
  exact ⟨h1, (isBellmanLocalOptimalMeanCVaR_iff_eq c hα β hPd).mp h1⟩

end MeanCVaRDifferenceAndBellman

/-! ### 3. Mixed-Policy Sensitivity and Local Optimality for Mean-CVaR -/

section MeanCVaRLocalOptimality

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

omit [Fintype S] [DecidableEq S] in
private lemma mixedPolicy_sum_action (d d' : S → A) (δ : ℝ) (i : S) (f : A → ℝ) :
    (∑ a : A, f a * mixedPolicy d d' δ i a) = (1 - δ) * f (d i) + δ * f (d' i) := by
  classical
  simp only [mixedPolicy_apply, deterministicPolicyMatrix_apply]
  have h1 (a : A) : f a * ((1 - δ) * (if d i = a then 1 else 0) +
      δ * (if d' i = a then 1 else 0)) =
      (if d i = a then (1 - δ) * f a else 0) + (if d' i = a then δ * f a else 0) := by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

private lemma hasDerivWithinAt_mixedPolicy_policyAverageCost {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) (d d' : S → A) :
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyAverageCost r (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0)
      (∑ i : S, policyStationary (hU.isUnichain_deterministic d) i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) *
            policyBias r (hU.isUnichain_deterministic d) j) + r i (d' i) - r i (d i)))
      (Set.Icc (0 : ℝ) 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let hPd := hU.isUnichain_deterministic d
  let g := policyBias r hPd
  have hlim_stat : Tendsto
      (fun δ : ℝ ↦ ∑ i : S,
        (if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyStationary (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) i
        else 0) *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) + r i (d' i) - r i (d i)))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (∑ i : S, policyStationary hPd i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) + r i (d' i) - r i (d i)))) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hci := (continuousWithinAt_policyStationary_mixedPolicy hU d d' i).tendsto.mono_left
      (nhdsWithin_mono 0 (Set.sdiff_subset (s := Set.Icc (0 : ℝ) 1) (t := {0})))
    have h0eq : (if hδ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 then
        policyStationary (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) i
      else 0) = policyStationary hPd i := by
      simp only [h0, ↓reduceDIte]; congr 1; ext s a; simp
    exact (h0eq ▸ hci).mul tendsto_const_nhds
  refine hlim_stat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ ⟨hδ, hδ_ne⟩
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
  simp only [slope_def_field, sub_zero, hδ, h0, ↓reduceDIte]
  have hval0 : policyAverageCost r
      (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' h0)) =
      policyAverageCost r hPd := by congr 1; ext s a; simp
  rw [hval0]
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  have hdiff := policyAverageCost_sub_policyAverageCost r hPd hPδ
  have hpoiss := isPolicyPoisson_policyAverageCost_policyBias r hPd
  have hrow (i : S) :
      (mdpPolicyCost r (mixedPolicy d d' δ) +
        mdpPolicyTransitionMatrix P (mixedPolicy d d' δ) *ᵥ policyBias r hPd -
        (policyAverageCost r hPd • (1 : S → ℝ) + policyBias r hPd)) i =
      δ * ((∑ j : S, (P i (d' i) j - P i (d i) j) * policyBias r hPd j) +
        r i (d' i) - r i (d i)) := by
    have hpi := hpoiss i
    simp only [mdpPolicyCost_deterministicPolicyMatrix,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hpi
    have hc_mix : mdpPolicyCost r (mixedPolicy d d' δ) i =
        (1 - δ) * r i (d i) + δ * r i (d' i) := by
      rw [mdpPolicyCost_apply]; exact mixedPolicy_sum_action d d' δ i (r i)
    have hP_mix : (mdpPolicyTransitionMatrix P (mixedPolicy d d' δ) *ᵥ g) i =
        (1 - δ) * (∑ j : S, P i (d i) j * g j) + δ * ∑ j : S, P i (d' i) j * g j := by
      simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_apply]
      have h_inner (j : S) : (∑ a : A, P i a j * mixedPolicy d d' δ i a) * g j =
          (1 - δ) * (P i (d i) j * g j) + δ * (P i (d' i) j * g j) := by
        rw [mixedPolicy_sum_action d d' δ i (fun a ↦ P i a j)]; ring
      simp_rw [h_inner, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [hc_mix, hP_mix, sum_sub_mul]; dsimp only [g]; linear_combination hpi.symm
  rw [hdiff, dotProduct]; simp only [hrow]
  have hfactor : ∑ i : S, policyStationary hPδ i *
      (δ * ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) + r i (d' i) - r i (d i))) =
      δ * ∑ i : S, policyStationary hPδ i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) + r i (d' i) - r i (d i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfactor, mul_div_cancel_left₀ _ hδ_pos.ne']

/-- **Long-run mean-CVaR directional derivative formula** (Lemma 4 analog, Remark 4):
under $F^d(\mathrm{VaR}^d) > \alpha$, gives the right-hand derivative of
$\delta \mapsto \mathrm{CVaR}^{d^{\delta, d'}} + \beta \eta^{d^{\delta, d'}}(c)$ at $\delta = 0^+$.
-/
theorem hasDerivWithinAt_mixedPolicy_longRunMeanCVaR {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    (d d' : S → A)
    (hcdf_gt : α < (steadyCostMeasure c (hU.isUnichain_deterministic d)).real
      (Set.Iic (longRunVaR c α (hU.isUnichain_deterministic d)))) :
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunMeanCVaR c α β
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0)
      (∑ i : S, policyStationary (hU.isUnichain_deterministic d) i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) *
            meanCVaRPotential c α β (hU.isUnichain_deterministic d)
              (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
          meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic d)) i (d' i) -
          meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic d)) i (d i)))
      (Set.Icc (0 : ℝ) 1) 0 := by
  let hPd := hU.isUnichain_deterministic d
  let y₀ := longRunVaR c α hPd
  obtain ⟨ε, hε, hev⟩ := exists_eventually_longRunVaR_eq_of_cdf_gt hU c hα d d' hcdf_gt
  refine (hasDerivWithinAt_mixedPolicy_policyAverageCost hU
      (meanCVaRCost c α β y₀) d d').congr_of_eventuallyEq
    (Metric.nhdsWithin_basis_ball.eventually_iff.mpr ⟨ε, hε, fun {δ} ⟨hdist, hδ⟩ ↦ ?_⟩) ?_
  · have hδ_le : δ ≤ ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.1] at hdist; exact hdist.le
    simp only [hδ, ↓reduceDIte]
    let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
    rw [longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
        (isStochasticMatrix_mixedPolicy d d' hδ) hPδ,
      (hev hδ hδ_le).1, pseudoMeanCVaR_eq_policyAverageCost]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [h0, ↓reduceDIte]
    let hP0 := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' h0)
    rw [longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
        (isStochasticMatrix_mixedPolicy d d' h0) hP0,
      (hev h0 hε.le).1, pseudoMeanCVaR_eq_policyAverageCost]

private lemma meanCVaRPotential_eq_add {P : S → A → S → ℝ} (c : S → A → ℝ) (α β : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) (j : S) :
    meanCVaRPotential c α β hPπ y j = pseudoPotential c α hPπ y j + β * policyBias c hPπ j := by
  simp only [meanCVaRPotential_apply, pseudoPotential_apply, policyBias_apply, Matrix.mulVec,
    dotProduct, mdpPolicyCost_apply, meanCVaRCost_apply]
  have hsum : ∀ s : S, (∑ a : A, (pseudoCost c α y s a + β * c s a) * π s a) =
      (∑ a : A, pseudoCost c α y s a * π s a) + β * ∑ a : A, c s a * π s a := fun s ↦ by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hsum, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring_nf

/-- **Unconditional directional derivative / Danskin minimum formula for mean-CVaR** (Lemma 4
analog, Remark 4, valid even when $F^d(\mathrm{VaR}^d) = \alpha$). -/
theorem hasDerivWithinAt_mixedPolicy_longRunMeanCVaR_general {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    (d d' : S → A) :
    let hPd := hU.isUnichain_deterministic d
    let activeSet : Finset ℝ :=
      (costRange c).filter (fun y ↦ pseudoCVaR c α hPd y = longRunCVaR c α hPd)
    have hact_ne : activeSet.Nonempty :=
      ⟨longRunVaR c α hPd, Finset.mem_filter.mpr
        ⟨longRunVaR_mem_costRange c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd,
          (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
            (isStochasticMatrix_deterministicPolicyMatrix d) hPd).symm⟩⟩
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunMeanCVaR c α β
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0)
      (activeSet.inf' hact_ne fun y ↦
        ∑ i : S, policyStationary hPd i *
          ((∑ j : S, (P i (d' i) j - P i (d i) j) * meanCVaRPotential c α β hPd y j) +
            meanCVaRCost c α β y i (d' i) - meanCVaRCost c α β y i (d i)))
      (Set.Icc (0 : ℝ) 1) 0 := by
  intro hPd activeSet hact_ne
  let D_cvar : ℝ → ℝ := fun y ↦ ∑ i : S, policyStationary hPd i *
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd y j) +
      pseudoCost c α y i (d' i) - pseudoCost c α y i (d i))
  let D_avg : ℝ := ∑ i : S, policyStationary hPd i *
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * policyBias c hPd j) + c i (d' i) - c i (d i))
  let D_mean : ℝ → ℝ := fun y ↦ ∑ i : S, policyStationary hPd i *
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * meanCVaRPotential c α β hPd y j) +
      meanCVaRCost c α β y i (d' i) - meanCVaRCost c α β y i (d i))
  have hfn_eq :
      (fun δ : ℝ ↦ if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunMeanCVaR c α β (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0) =
      (fun δ : ℝ ↦
        (if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0) +
        β * (if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyAverageCost c (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0)) := by
    funext δ; split_ifs <;> simp [longRunMeanCVaR_def]
  have hD_eq (y : ℝ) : D_mean y = D_cvar y + β * D_avg := by
    dsimp only [D_mean, D_cvar, D_avg]
    simp_rw [meanCVaRPotential_eq_add, meanCVaRCost_apply, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (∑ j : S, (P i (d' i) j - P i (d i) j) * (β * policyBias c hPd j)) =
        β * ∑ j : S, (P i (d' i) j - P i (d i) j) * policyBias c hPd j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]; ring
  have hinf_eq : activeSet.inf' hact_ne D_cvar + β * D_avg = activeSet.inf' hact_ne D_mean := by
    refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun y hy ↦ by
        rw [hD_eq y]; exact add_le_add (Finset.inf'_le D_cvar hy) le_rfl) ?_
    rw [← sub_le_iff_le_add, Finset.le_inf'_iff]
    intro y hy; rw [sub_le_iff_le_add, ← hD_eq y]; exact Finset.inf'_le D_mean hy
  rw [hfn_eq, ← hinf_eq]
  exact (hasDerivWithinAt_mixedPolicy_longRunCVaR_general hU c hα d d').add
    ((hasDerivWithinAt_mixedPolicy_policyAverageCost hU c d d').const_mul β)

/-- **Local optimality in the mixed policy space for mean-CVaR**
(Definition 1 analog, `CVaR_MDP_v16.tex:732-737`, Remark 4). -/
def IsLocalOptimalMeanCVaR {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (α β : ℝ) (d : S → A) : Prop :=
  ∃ ε > 0, ∀ (d' : S → A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
    longRunMeanCVaR c α β (hU.isUnichain_deterministic d) ≤
      longRunMeanCVaR c α β (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))

/-- Definitional equality for `Papers.arxiv_2210_08740.IsLocalOptimalMeanCVaR`. -/
lemma isLocalOptimalMeanCVaR_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (α β : ℝ) (d : S → A) :
    IsLocalOptimalMeanCVaR hU c α β d =
      (∃ ε > 0, ∀ (d' : S → A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
        longRunMeanCVaR c α β (hU.isUnichain_deterministic d) ≤
          longRunMeanCVaR c α β
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))) :=
  by rfl

/-- Equivalence between uniform and directional local optimality (`IsLocalOptimalMeanCVaR`). -/
theorem isLocalOptimalMeanCVaR_iff_forall_exists {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α β : ℝ) (d : S → A) :
    IsLocalOptimalMeanCVaR hU c α β d ↔
      ∀ d' : S → A, ∃ ε > 0, ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
        longRunMeanCVaR c α β (hU.isUnichain_deterministic d) ≤
          longRunMeanCVaR c α β
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) := by
  constructor
  · rintro ⟨ε, hε, h⟩ d'; exact ⟨ε, hε, fun {δ} hδ hle ↦ h d' hδ hle⟩
  · intro h; choose ε hε_pos hε_le using h
    have hne : (Finset.univ : Finset (S → A)).Nonempty := ⟨d, Finset.mem_univ d⟩
    refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun d' _ ↦ hε_pos d',
      fun d' {δ} hδ hle ↦ hε_le d' hδ (hle.trans (Finset.inf'_le ε (Finset.mem_univ d')))⟩

private lemma pseudoMeanCVaR_le_of_bellmanAtThreshold [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (α β : ℝ) {d : S → A} (y : ℝ)
    (hbell : ∀ (i : S) (a : A),
      meanCVaRQValue P c α β y (meanCVaRPotential c α β (hU.isUnichain_deterministic d) y)
          i (d i) ≤
        meanCVaRQValue P c α β y (meanCVaRPotential c α β (hU.isUnichain_deterministic d) y)
          i a)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    pseudoMeanCVaR c α β (hU.isUnichain_deterministic d) y ≤
      pseudoMeanCVaR c α β (hU.isUnichain_stochastic hπ) y := by
  let hPd := hU.isUnichain_deterministic d
  let hPπ := hU.isUnichain_stochastic hπ
  have hsol : IsAvgBellmanSol P (meanCVaRCost c α β y) (pseudoMeanCVaR c α β hPd y)
      (meanCVaRPotential c α β hPd y) := by
    rw [isAvgBellmanSol_iff]; intro i
    have hp := isPolicyPoisson_meanCVaRPotential c α β hPd y i
    simp only [mdpPolicyCost_deterministicPolicyMatrix,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hp
    refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun a _ ↦ ?_)
      (le_trans (Finset.inf'_le _ (Finset.mem_univ (d i))) (by linarith))
    have hba := hbell i a; simp only [meanCVaRQValue_apply] at hba; linarith
  calc
    pseudoMeanCVaR c α β hPd y
      = optimalAverageCost hU (meanCVaRCost c α β y) :=
        eq_optimalAverageCost_of_isAvgBellmanSol hU hsol
    _ ≤ policyAverageCost (meanCVaRCost c α β y) hPπ :=
        optimalAverageCost_le_policyAverageCost hU (meanCVaRCost c α β y) hπ
    _ = pseudoMeanCVaR c α β hPπ y := (pseudoMeanCVaR_eq_policyAverageCost c α β hPπ y).symm

/-- **Sufficiency of Bellman local optimality for mean-CVaR in the mixed policy space**
(Theorem 5 analog, Remark 4) under $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$. -/
theorem isLocalOptimalMeanCVaR_of_bellmanLocalOptimality [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    {dStar : S → A}
    (hbell : ∀ (i : S) (a : A),
      (∑ j : S, P i (dStar i) j *
          meanCVaRPotential c α β (hU.isUnichain_deterministic dStar)
            (longRunVaR c α (hU.isUnichain_deterministic dStar)) j) +
        meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic dStar)) i (dStar i) ≤
      (∑ j : S, P i a j *
          meanCVaRPotential c α β (hU.isUnichain_deterministic dStar)
            (longRunVaR c α (hU.isUnichain_deterministic dStar)) j) +
        meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic dStar)) i a)
    (hcdf_gt : α < (steadyCostMeasure c (hU.isUnichain_deterministic dStar)).real
      (Set.Iic (longRunVaR c α (hU.isUnichain_deterministic dStar)))) :
    IsLocalOptimalMeanCVaR hU c α β dStar := by
  refine (isLocalOptimalMeanCVaR_iff_forall_exists hU c α β dStar).mpr fun d' ↦ ?_
  let hPd := hU.isUnichain_deterministic dStar
  let y₀ := longRunVaR c α hPd
  obtain ⟨ε, hε, hev⟩ := exists_eventually_longRunVaR_eq_of_cdf_gt hU c hα dStar d' hcdf_gt
  refine ⟨ε, hε, fun {δ} hδ hδ_le ↦ ?_⟩
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy dStar d' hδ)
  have hbell' : ∀ (i : S) (a : A),
      meanCVaRQValue P c α β y₀ (meanCVaRPotential c α β hPd y₀) i (dStar i) ≤
        meanCVaRQValue P c α β y₀ (meanCVaRPotential c α β hPd y₀) i a := fun i a ↦ by
    have h := hbell i a; simp only [meanCVaRQValue_apply] at h ⊢; linarith
  calc
    longRunMeanCVaR c α β hPd
      = pseudoMeanCVaR c α β hPd y₀ :=
        longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
          (isStochasticMatrix_deterministicPolicyMatrix dStar) hPd
    _ ≤ pseudoMeanCVaR c α β hPδ y₀ :=
        pseudoMeanCVaR_le_of_bellmanAtThreshold hU c α β y₀ hbell'
          (isStochasticMatrix_mixedPolicy dStar d' hδ)
    _ = longRunMeanCVaR c α β hPδ := by
        rw [longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
          (isStochasticMatrix_mixedPolicy dStar d' hδ) hPδ, (hev hδ hδ_le).1]

/-- **Sufficiency of `IsBellmanLocalOptimalMeanCVaR` under $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$**
(Theorem 5 analog, Remark 4). -/
theorem isLocalOptimalMeanCVaR_of_isBellmanLocalOptimalMeanCVaR [Nonempty A]
    {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {dStar : S → A}
    (hbell : IsBellmanLocalOptimalMeanCVaR c α β (hU.isUnichain_deterministic dStar))
    (hcdf_gt : α < (steadyCostMeasure c (hU.isUnichain_deterministic dStar)).real
      (Set.Iic (longRunVaR c α (hU.isUnichain_deterministic dStar)))) :
    IsLocalOptimalMeanCVaR hU c α β dStar :=
  isLocalOptimalMeanCVaR_of_bellmanLocalOptimality hU c hα β
    (fun i a ↦ by have h := hbell i a; simp only [meanCVaRQValue_apply] at h; linarith)
    hcdf_gt

private lemma bellmanAtThreshold_of_isLocalOptimalMeanCVaR {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    {d : S → A} (hloc : IsLocalOptimalMeanCVaR hE.isUnichainMDP c α β d)
    {y : ℝ} (hy_mem : y ∈ costRange c)
    (hy_eq : pseudoCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) y =
      longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d))
    (i₀ : S) (a₀ : A) :
    meanCVaRQValue P c α β y
        (meanCVaRPotential c α β (hE.isUnichainMDP.isUnichain_deterministic d) y) i₀ (d i₀) ≤
      meanCVaRQValue P c α β y
        (meanCVaRPotential c α β (hE.isUnichainMDP.isUnichain_deterministic d) y) i₀ a₀ := by
  let hU := hE.isUnichainMDP
  let hPd := hU.isUnichain_deterministic d
  let d' : S → A := Function.update d i₀ a₀
  let activeSet : Finset ℝ :=
    (costRange c).filter (fun z ↦ pseudoCVaR c α hPd z = longRunCVaR c α hPd)
  have hact_ne : activeSet.Nonempty :=
    ⟨longRunVaR c α hPd, Finset.mem_filter.mpr
      ⟨longRunVaR_mem_costRange c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd,
        (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
          (isStochasticMatrix_deterministicPolicyMatrix d) hPd).symm⟩⟩
  let D : ℝ → ℝ := fun z ↦ ∑ i : S, policyStationary hPd i *
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * meanCVaRPotential c α β hPd z j) +
      meanCVaRCost c α β z i (d' i) - meanCVaRCost c α β z i (d i))
  let F_mean : ℝ → ℝ := fun δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      longRunMeanCVaR c α β (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
    else 0
  have htend : Tendsto (slope F_mean 0) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (activeSet.inf' hact_ne D)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_mixedPolicy_longRunMeanCVaR_general hU c hα β d d')
  have hne_bot : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
    rw [Metric.nhdsWithin_basis_ball.neBot_iff]; intro r hr
    refine ⟨min (r / 2) 1, ⟨?_, ⟨(lt_min (half_pos hr) zero_lt_one).le, min_le_right _ _⟩,
      (lt_min (half_pos hr) zero_lt_one).ne'⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr) zero_lt_one)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  obtain ⟨ε, hε, hle_loc⟩ := hloc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0 : F_mean 0 = longRunMeanCVaR c α β hPd := by
    simp only [F_mean, h0, ↓reduceDIte]; congr 1; ext s a; simp
  have hev_nn : ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0, 0 ≤ slope F_mean 0 δ := by
    rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    refine ⟨ε, hε, fun {δ} ⟨hdist, hδ, hδ_ne⟩ ↦ ?_⟩
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
    have hδ_le : δ ≤ ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hdist; exact hdist.le
    rw [slope_def_field, sub_zero, hF0]; simp only [F_mean, hδ, ↓reduceDIte]
    exact div_nonneg (sub_nonneg.mpr (hle_loc d' hδ hδ_le)) hδ_pos.le
  have hDy_nn : 0 ≤ D y :=
    (let _ := hne_bot; ge_of_tendsto htend hev_nn).trans
      (Finset.inf'_le D (Finset.mem_filter.mpr ⟨hy_mem, hy_eq⟩))
  have hDy_eq : D y = policyStationary hPd i₀ *
      (meanCVaRQValue P c α β y (meanCVaRPotential c α β hPd y) i₀ a₀ -
        meanCVaRQValue P c α β y (meanCVaRPotential c α β hPd y) i₀ (d i₀)) := by
    have hterm (i : S) :
        policyStationary hPd i *
            ((∑ j : S, (P i (d' i) j - P i (d i) j) * meanCVaRPotential c α β hPd y j) +
              meanCVaRCost c α β y i (d' i) - meanCVaRCost c α β y i (d i)) =
          if i = i₀ then policyStationary hPd i₀ *
            (meanCVaRQValue P c α β y (meanCVaRPotential c α β hPd y) i₀ a₀ -
              meanCVaRQValue P c α β y (meanCVaRPotential c α β hPd y) i₀ (d i₀))
          else 0 := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, d', Function.update_self, meanCVaRQValue_apply, sum_sub_mul]; ring
      · simp [hi, d']
    simp_rw [D, hterm]; simp
  rw [hDy_eq] at hDy_nn
  linarith [nonneg_of_mul_nonneg_right hDy_nn
    (hE.policyStationary_pos (isStochasticMatrix_deterministicPolicyMatrix d) i₀)]

private lemma exists_eventually_longRunVaR_mem_activeSet_meanCVaR {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (d d' : S → A) :
    ∃ ε > 0, ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
      longRunVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) ∈
        costRange c ∧
      pseudoCVaR c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))) =
        longRunCVaR c α (hU.isUnichain_deterministic d) := by
  classical
  let hPd := hU.isUnichain_deterministic d
  let F_y : ℝ → ℝ → ℝ := fun y δ ↦ if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      pseudoCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) y else 0
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFy0 (y : ℝ) : F_y y 0 = pseudoCVaR c α hPd y := by
    simp only [F_y, h0, ↓reduceDIte]; congr 1; ext s a; simp
  let inactiveSet : Finset ℝ :=
    (costRange c).filter (fun y ↦ pseudoCVaR c α hPd y ≠ longRunCVaR c α hPd)
  have hinact_ev : ∀ y ∈ inactiveSet, ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0,
      F_y (longRunVaR c α hPd) δ < F_y y δ := fun y hy ↦ by
    have hy_gt : F_y (longRunVaR c α hPd) 0 < F_y y 0 := by
      rw [hFy0, hFy0, ← longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
        (isStochasticMatrix_deterministicPolicyMatrix d) hPd]
      exact lt_of_le_of_ne
        (longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd y)
        (Finset.mem_filter.mp hy).2.symm
    exact (continuousWithinAt_pseudoCVaR_mixedPolicy hU c α d d'
      (longRunVaR c α hPd)).eventually_lt
      (continuousWithinAt_pseudoCVaR_mixedPolicy hU c α d d' y) hy_gt
  choose ri hri_pos hri using
    fun y hy ↦ Metric.nhdsWithin_basis_ball.eventually_iff.mp (hinact_ev y hy)
  let r_inact : ℝ := if hin : inactiveSet.Nonempty then
      inactiveSet.inf' hin fun y ↦ if hy : y ∈ inactiveSet then ri y hy else 1 else 1
  have hr_inact_pos : 0 < r_inact := by
    dsimp only [r_inact]; split_ifs with hin
    · exact (Finset.lt_inf'_iff hin).mpr fun y hy ↦ by simp [hy, hri_pos y hy]
    · exact zero_lt_one
  refine ⟨r_inact / 2, half_pos hr_inact_pos, fun {δ} hδ hδ_le ↦ ?_⟩
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  have hvar_mem := longRunVaR_mem_costRange c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
  refine ⟨hvar_mem, ?_⟩
  by_contra hne
  have hinact : longRunVaR c α hPδ ∈ inactiveSet := Finset.mem_filter.mpr ⟨hvar_mem, hne⟩
  have hdist_ri : dist δ 0 < ri (longRunVaR c α hPδ) hinact := by
    have hin : inactiveSet.Nonempty := ⟨_, hinact⟩
    have hinf := Finset.inf'_le (f := fun y ↦ if hy : y ∈ inactiveSet then ri y hy else 1) hinact
    simp only [hinact, ↓reduceDIte] at hinf
    have hr_le : r_inact ≤ ri (longRunVaR c α hPδ) hinact := by
      simpa only [r_inact, hin, ↓reduceDIte] using hinf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    exact lt_of_le_of_lt hδ_le (lt_of_lt_of_le (half_lt_self hr_inact_pos) hr_le)
  have hlt := hri (longRunVaR c α hPδ) hinact ⟨Metric.mem_ball.mpr hdist_ri, hδ⟩
  have hle := longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
    (longRunVaR c α hPd)
  simp only [F_y, hδ, ↓reduceDIte] at hlt
  rw [← longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
    (isStochasticMatrix_mixedPolicy d d' hδ) hPδ] at hlt
  linarith

/-- **Unconditional necessity of Bellman local optimality for mean-CVaR (Remark 3 & Remark 4)**
in an ergodic MDP (`IsErgodicMDP P`). -/
theorem isBellmanLocalOptimalMeanCVaR_of_isLocalOptimalMeanCVaR {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    {d : S → A} (hloc : IsLocalOptimalMeanCVaR hE.isUnichainMDP c α β d) :
    IsBellmanLocalOptimalMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic d) := by
  let hPd := hE.isUnichainMDP.isUnichain_deterministic d
  exact fun i₀ a₀ ↦ bellmanAtThreshold_of_isLocalOptimalMeanCVaR hE c hα β hloc
    (longRunVaR_mem_costRange c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd)
    (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
      (isStochasticMatrix_deterministicPolicyMatrix d) hPd).symm
    i₀ a₀

/-- **Necessary and sufficient Bellman characterization of local optimality for mean-CVaR under
$F^d(\mathrm{VaR}^d) > \alpha$ (Theorem 4, Remark 3, Remark 4,
`CVaR_MDP_v16.tex:741-785,991-1008`)**. -/
theorem isLocalOptimalMeanCVaR_iff_bellmanLocalOptimality_of_cdf_gt [Nonempty A]
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {d : S → A}
    (hcdf_gt : α < (steadyCostMeasure c (hE.isUnichainMDP.isUnichain_deterministic d)).real
      (Set.Iic (longRunVaR c α (hE.isUnichainMDP.isUnichain_deterministic d)))) :
    IsLocalOptimalMeanCVaR hE.isUnichainMDP c α β d ↔
      IsBellmanLocalOptimalMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic d) :=
  ⟨fun hloc ↦ isBellmanLocalOptimalMeanCVaR_of_isLocalOptimalMeanCVaR hE c hα β hloc,
    fun hbell ↦ isLocalOptimalMeanCVaR_of_isBellmanLocalOptimalMeanCVaR
      hE.isUnichainMDP c hα β hbell hcdf_gt⟩

/-- **Unconditional exact characterization of local optimality for mean-CVaR in the mixed policy
space (Remark 3 & Remark 4)** via active Rockafellar–Uryasev minimizers $y \in \mathbb{C}$. -/
theorem isLocalOptimalMeanCVaR_iff_forall_active_bellman [Nonempty A] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ)
    {d : S → A} :
    IsLocalOptimalMeanCVaR hE.isUnichainMDP c α β d ↔
      ∀ y ∈ costRange c,
        pseudoCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) y =
          longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) →
        ∀ (i : S) (a : A),
          meanCVaRQValue P c α β y
              (meanCVaRPotential c α β (hE.isUnichainMDP.isUnichain_deterministic d) y) i (d i) ≤
            meanCVaRQValue P c α β y
              (meanCVaRPotential c α β (hE.isUnichainMDP.isUnichain_deterministic d) y) i a := by
  constructor
  · intro hloc y hy_mem hy_eq i a
    exact bellmanAtThreshold_of_isLocalOptimalMeanCVaR hE c hα β hloc hy_mem hy_eq i a
  · intro hall
    refine (isLocalOptimalMeanCVaR_iff_forall_exists hE.isUnichainMDP c α β d).mpr fun d' ↦ ?_
    let hU := hE.isUnichainMDP
    let hPd := hU.isUnichain_deterministic d
    obtain ⟨ε, hε, hev⟩ := exists_eventually_longRunVaR_mem_activeSet_meanCVaR hU c hα d d'
    refine ⟨ε, hε, fun {δ} hδ hδ_le ↦ ?_⟩
    let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
    obtain ⟨hy_mem, hy_eq⟩ := hev hδ hδ_le
    let y := longRunVaR c α hPδ
    calc
      longRunMeanCVaR c α β hPd
        = longRunCVaR c α hPd + β * policyAverageCost c hPd := by rw [longRunMeanCVaR_def]
      _ = pseudoCVaR c α hPd y + β * policyAverageCost c hPd := by rw [hy_eq]
      _ = pseudoMeanCVaR c α β hPd y := by rw [pseudoMeanCVaR_apply]
      _ ≤ pseudoMeanCVaR c α β hPδ y :=
          pseudoMeanCVaR_le_of_bellmanAtThreshold hU c α β y (hall y hy_mem hy_eq)
            (isStochasticMatrix_mixedPolicy d d' hδ)
      _ = longRunMeanCVaR c α β hPδ :=
          (longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β
            (isStochasticMatrix_mixedPolicy d d' hδ) hPδ).symm

end MeanCVaRLocalOptimality

/-! ### 4. Bilevel Reductions and Deterministic Optimality for Mean-CVaR -/

section MeanCVaRBilevel

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Set of achievable long-run mean-$\mathrm{CVaR}$ values over randomized stationary policies. -/
noncomputable def randomizedMeanCVaRSet {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α β : ℝ) : Set ℝ :=
  {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
    g = longRunMeanCVaR c α β (hU.isUnichain_stochastic hπ)}

omit [Nonempty A] in
/-- Definitional equality for `Papers.arxiv_2210_08740.randomizedMeanCVaRSet`. -/
lemma randomizedMeanCVaRSet_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α β : ℝ) :
    randomizedMeanCVaRSet hU c α β =
      {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        g = longRunMeanCVaR c α β (hU.isUnichain_stochastic hπ)} :=
  by rfl

/-- **Bilevel finite-set reduction and deterministic optimality for long-run mean-CVaR**
(Eq. (29), `CVaR_MDP_v16.tex:978-984`, Theorem 1 analog, Remark 4). -/
theorem exists_deterministic_optimal_meanCVaR {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) :
    ∃ dStar : S → A,
      IsLeast (randomizedMeanCVaRSet hU c α β)
        (longRunMeanCVaR c α β (hU.isUnichain_deterministic dStar)) ∧
      longRunMeanCVaR c α β (hU.isUnichain_deterministic dStar) =
        sInf ((fun y : ℝ ↦ optimalAverageCost hU (meanCVaRCost c α β y)) ''
          (costRange c : Set ℝ)) := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨yStar, hyStar, hyMin⟩ := Finset.exists_min_image (costRange c)
    (fun y : ℝ ↦ optimalAverageCost hU (meanCVaRCost c α β y)) (nonempty_costRange c)
  let dStar := optimalAvgGreedyRule hU (meanCVaRCost c α β yStar)
  have hopt_eq :
      sInf ((fun y : ℝ ↦ optimalAverageCost hU (meanCVaRCost c α β y)) '' (costRange c : Set ℝ)) =
        optimalAverageCost hU (meanCVaRCost c α β yStar) :=
    le_antisymm (csInf_le ((Finset.finite_toSet _).image _).bddBelow
      ⟨yStar, Finset.mem_coe.mpr hyStar, rfl⟩)
      (le_csInf ((Finset.coe_nonempty.mpr (nonempty_costRange c)).image _)
        (by rintro _ ⟨y, hy, rfl⟩; exact hyMin y (Finset.mem_coe.mp hy)))
  have hle_opt : longRunMeanCVaR c α β (hU.isUnichain_deterministic dStar) ≤
      optimalAverageCost hU (meanCVaRCost c α β yStar) :=
    calc
      longRunMeanCVaR c α β (hU.isUnichain_deterministic dStar)
        ≤ pseudoMeanCVaR c α β (hU.isUnichain_deterministic dStar) yStar :=
          longRunMeanCVaR_le_pseudoMeanCVaR c hα β
            (isStochasticMatrix_deterministicPolicyMatrix dStar) _ yStar
      _ = policyAverageCost (meanCVaRCost c α β yStar) (hU.isUnichain_deterministic dStar) :=
          pseudoMeanCVaR_eq_policyAverageCost c α β _ yStar
      _ = optimalAverageCost hU (meanCVaRCost c α β yStar) :=
          policyAverageCost_optimalAvgGreedyRule hU (meanCVaRCost c α β yStar)
  have hlow : ∀ g ∈ randomizedMeanCVaRSet hU c α β,
      optimalAverageCost hU (meanCVaRCost c α β yStar) ≤ g := by
    rintro _ ⟨π, hπ, rfl⟩
    let hPπ := hU.isUnichain_stochastic hπ
    calc
      optimalAverageCost hU (meanCVaRCost c α β yStar)
        ≤ optimalAverageCost hU (meanCVaRCost c α β (longRunVaR c α hPπ)) :=
          hyMin _ (longRunVaR_mem_costRange c hα hπ hPπ)
      _ ≤ policyAverageCost (meanCVaRCost c α β (longRunVaR c α hPπ)) hPπ :=
          optimalAverageCost_le_policyAverageCost hU _ hπ
      _ = longRunMeanCVaR c α β hPπ := by
          rw [← pseudoMeanCVaR_eq_policyAverageCost,
            longRunMeanCVaR_eq_pseudoMeanCVaR_longRunVaR c hα β hπ hPπ]
  have heq_opt : longRunMeanCVaR c α β (hU.isUnichain_deterministic dStar) =
      optimalAverageCost hU (meanCVaRCost c α β yStar) :=
    le_antisymm hle_opt (hlow _ ⟨deterministicPolicyMatrix dStar,
      isStochasticMatrix_deterministicPolicyMatrix dStar, rfl⟩)
  exact ⟨dStar, ⟨⟨deterministicPolicyMatrix dStar,
    isStochasticMatrix_deterministicPolicyMatrix dStar, rfl⟩,
    fun g hg ↦ heq_opt.le.trans (hlow g hg)⟩, heq_opt.trans hopt_eq.symm⟩

/-- **Real-line bilevel reduction for long-run mean-CVaR**
(Eq. (29), `CVaR_MDP_v16.tex:978-984`, Remark 4). -/
theorem bilevel_meanCVaR_real_reduction {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) :
    sInf (randomizedMeanCVaRSet hU c α β) =
      sInf (Set.range fun y : ℝ ↦ optimalAverageCost hU (meanCVaRCost c α β y)) := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨_, hdStar, hfin⟩ := exists_deterministic_optimal_meanCVaR hU c hα β
  have h_lb : ∀ y : ℝ,
      sInf (randomizedMeanCVaRSet hU c α β) ≤ optimalAverageCost hU (meanCVaRCost c α β y) := by
    intro y
    let d_y := optimalAvgGreedyRule hU (meanCVaRCost c α β y)
    calc
      sInf (randomizedMeanCVaRSet hU c α β)
        ≤ longRunMeanCVaR c α β (hU.isUnichain_deterministic d_y) :=
          csInf_le hdStar.bddBelow ⟨deterministicPolicyMatrix d_y,
            isStochasticMatrix_deterministicPolicyMatrix d_y, rfl⟩
      _ ≤ pseudoMeanCVaR c α β (hU.isUnichain_deterministic d_y) y :=
          longRunMeanCVaR_le_pseudoMeanCVaR c hα β
            (isStochasticMatrix_deterministicPolicyMatrix d_y) _ y
      _ = policyAverageCost (meanCVaRCost c α β y) (hU.isUnichain_deterministic d_y) :=
          pseudoMeanCVaR_eq_policyAverageCost c α β _ y
      _ = optimalAverageCost hU (meanCVaRCost c α β y) :=
          policyAverageCost_optimalAvgGreedyRule hU (meanCVaRCost c α β y)
  have hS_bdd : BddBelow (Set.range fun y : ℝ ↦ optimalAverageCost hU (meanCVaRCost c α β y)) :=
    ⟨sInf (randomizedMeanCVaRSet hU c α β), by rintro _ ⟨y, rfl⟩; exact h_lb y⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact h_lb y)) ?_
  rw [hdStar.csInf_eq, hfin]
  exact csInf_le_csInf hS_bdd ((Finset.coe_nonempty.mpr (nonempty_costRange c)).image _)
    (Set.image_subset_range _ _)

/-- **Explicit real-line bilevel reduction for long-run mean-CVaR**.
-/
theorem bilevel_meanCVaR_real_reduction_explicit {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) :
    sInf (randomizedMeanCVaRSet hU c α β) =
      sInf (Set.range fun y : ℝ ↦
        sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          g = pseudoMeanCVaR c α β (hU.isUnichain_stochastic hπ) y}) := by
  rw [bilevel_meanCVaR_real_reduction hU c hα β]
  congr 2; funext y; simp_rw [pseudoMeanCVaR_eq_policyAverageCost]
  exact optimalAverageCost_eq_sInf_stochastic hU (meanCVaRCost c α β y)

/-- **Bilevel minimax order interchange for long-run mean-CVaR**. -/
theorem bilevel_meanCVaR_real_swap {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) :
    sInf (Set.range fun y : ℝ ↦
        sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          g = pseudoMeanCVaR c α β (hU.isUnichain_stochastic hπ) y}) =
      sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        g = sInf (Set.range (pseudoMeanCVaR c α β (hU.isUnichain_stochastic hπ)))} := by
  rw [← bilevel_meanCVaR_real_reduction_explicit hU c hα β, randomizedMeanCVaRSet_def]
  congr 1; ext g; refine exists_congr fun π ↦ exists_congr fun hπ ↦ ?_
  rw [(isLeast_range_pseudoMeanCVaR c hα β hπ (hU.isUnichain_stochastic hπ)).csInf_eq]

end MeanCVaRBilevel

/-! ### 5. Mean-CVaR Policy Iteration Algorithm and Finite Convergence -/

section MeanCVaRPolicyIteration

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **One policy-improvement step of Algorithm 1 for mean-$\mathrm{CVaR}$** (Remark 4). -/
noncomputable def meanCVaRPolicyIterStep (P : S → A → S → ℝ) (c : S → A → ℝ) (α β : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) (i : S) : A := by
  classical
  let hPd := hU.isUnichain_deterministic d
  let y := longRunVaR c α hPd
  let g := meanCVaRPotential c α β hPd y
  let q : A → ℝ := fun a ↦ meanCVaRCost c α β y i a + ∑ j : S, P i a j * g j
  have hA : (Finset.univ : Finset A).Nonempty := ⟨d i, Finset.mem_univ (d i)⟩
  let minVal := Finset.univ.inf' hA q
  exact if q (d i) ≤ minVal then d i
    else (Finset.exists_min_image Finset.univ q hA).choose

/-- `meanCVaRPolicyIterStep` achieves the minimum mean-CVaR Q-value at every state `i : S`. -/
theorem meanCVaRPolicyIterStep_spec (P : S → A → S → ℝ) (c : S → A → ℝ) (α β : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) (i : S) :
    let hPd := hU.isUnichain_deterministic d
    let y := longRunVaR c α hPd
    let g := meanCVaRPotential c α β hPd y
    meanCVaRQValue P c α β y g i (meanCVaRPolicyIterStep P c α β hU d i) =
      Finset.univ.inf' ⟨d i, Finset.mem_univ (d i)⟩
        (fun a : A ↦ meanCVaRQValue P c α β y g i a) := by
  classical
  let q : A → ℝ := fun a ↦ meanCVaRQValue P c α β
    (longRunVaR c α (hU.isUnichain_deterministic d))
    (meanCVaRPotential c α β (hU.isUnichain_deterministic d)
      (longRunVaR c α (hU.isUnichain_deterministic d))) i a
  change q (meanCVaRPolicyIterStep P c α β hU d i) = Finset.univ.inf' ⟨d i, Finset.mem_univ (d i)⟩ q
  dsimp only [meanCVaRPolicyIterStep]
  split_ifs with hkeep
  · exact le_antisymm hkeep (Finset.inf'_le _ (Finset.mem_univ (d i)))
  · have hspec := (Finset.exists_min_image Finset.univ q ⟨d i, Finset.mem_univ (d i)⟩).choose_spec
    exact le_antisymm (Finset.le_inf' ⟨d i, Finset.mem_univ (d i)⟩ _ hspec.2)
      (Finset.inf'_le _ hspec.1)

/-- Strict mean-CVaR Q-value decrease at any state `i` where `meanCVaRPolicyIterStep` changes. -/
theorem meanCVaRPolicyIterStep_strict_of_ne {P : S → A → S → ℝ} {c : S → A → ℝ}
    {α β : ℝ} {hU : IsUnichainMDP P} {d : S → A} {i : S}
    (hne : meanCVaRPolicyIterStep P c α β hU d i ≠ d i) :
    let hPd := hU.isUnichain_deterministic d
    let y := longRunVaR c α hPd
    let g := meanCVaRPotential c α β hPd y
    meanCVaRQValue P c α β y g i (meanCVaRPolicyIterStep P c α β hU d i) <
      meanCVaRQValue P c α β y g i (d i) := by
  classical
  have hspec := meanCVaRPolicyIterStep_spec P c α β hU d i
  dsimp only at hspec ⊢; rw [hspec]
  by_contra hle; push Not at hle; apply hne
  dsimp only [meanCVaRPolicyIterStep]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot

/-- Fixed-point characterization of `meanCVaRPolicyIterStep` via `IsBellmanLocalOptimalMeanCVaR`.
-/
theorem meanCVaRPolicyIterStep_eq_self_iff (P : S → A → S → ℝ) (c : S → A → ℝ) (α β : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) :
    meanCVaRPolicyIterStep P c α β hU d = d ↔
      IsBellmanLocalOptimalMeanCVaR c α β (hU.isUnichain_deterministic d) := by
  classical
  constructor
  · intro heq i a
    have hspec := meanCVaRPolicyIterStep_spec P c α β hU d i
    dsimp only at hspec; rw [heq] at hspec; rw [hspec]
    exact Finset.inf'_le _ (Finset.mem_univ a)
  · intro hbell; funext i; dsimp only [meanCVaRPolicyIterStep]
    refine ite_eq_left_iff.mpr fun hnot ↦
      absurd (Finset.le_inf' ⟨d i, Finset.mem_univ (d i)⟩ _ fun a _ ↦ ?_) hnot
    have h := hbell i a; simp only [meanCVaRQValue_apply] at h; exact h

/-- **Strict monotone descent of mean-CVaR policy iteration** in an ergodic MDP (`IsErgodicMDP P`).
-/
theorem longRunMeanCVaR_meanCVaRPolicyIterStep_lt {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) {d : S → A}
    (hne : meanCVaRPolicyIterStep P c α β hE.isUnichainMDP d ≠ d) :
    longRunMeanCVaR c α β
        (hE.isUnichainMDP.isUnichain_deterministic
          (meanCVaRPolicyIterStep P c α β hE.isUnichainMDP d)) <
      longRunMeanCVaR c α β (hE.isUnichainMDP.isUnichain_deterministic d) := by
  let hU := hE.isUnichainMDP
  let d' := meanCVaRPolicyIterStep P c α β hU d
  have hex_i : ∃ i₀ : S, d' i₀ ≠ d i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * meanCVaRPotential c α β (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic d)) i (d' i) ≤
      (∑ j : S, P i (d i) j * meanCVaRPotential c α β (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic d)) i (d i) := fun i ↦ by
    have hsp := meanCVaRPolicyIterStep_spec P c α β hU d i; dsimp only at hsp
    have hle := hsp.symm ▸ Finset.inf'_le _ (Finset.mem_univ (d i))
    simp only [meanCVaRQValue_apply] at hle; linarith
  have hstrict :
      (∑ j : S, P i₀ (d' i₀) j * meanCVaRPotential c α β (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic d)) i₀ (d' i₀) <
      (∑ j : S, P i₀ (d i₀) j * meanCVaRPotential c α β (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        meanCVaRCost c α β (longRunVaR c α (hU.isUnichain_deterministic d)) i₀ (d i₀) := by
    have hst := meanCVaRPolicyIterStep_strict_of_ne hi₀
    simp only [meanCVaRQValue_apply] at hst; linarith
  exact meanCVaR_lt_of_strict_improve c hα β (hU.isUnichain_deterministic d)
    (hU.isUnichain_deterministic d') (hE.isIrreducible_deterministic d') himp hstrict

/-- **Iterate sequence $d^{(l)}$ of Algorithm 1 for mean-$\mathrm{CVaR}$** (Remark 4). -/
noncomputable def meanCVaRPolicyIter (P : S → A → S → ℝ) (c : S → A → ℝ) (α β : ℝ)
    (hU : IsUnichainMDP P) (d₀ : S → A) : ℕ → (S → A)
  | 0 => d₀
  | l + 1 => meanCVaRPolicyIterStep P c α β hU (meanCVaRPolicyIter P c α β hU d₀ l)

/-- Base case of `meanCVaRPolicyIter`. -/
@[simp]
lemma meanCVaRPolicyIter_zero (P : S → A → S → ℝ) (c : S → A → ℝ) (α β : ℝ)
    (hU : IsUnichainMDP P) (d₀ : S → A) :
    meanCVaRPolicyIter P c α β hU d₀ 0 = d₀ :=
  by rfl

/-- Step recurrence of `meanCVaRPolicyIter`. -/
@[simp]
lemma meanCVaRPolicyIter_succ (P : S → A → S → ℝ) (c : S → A → ℝ) (α β : ℝ)
    (hU : IsUnichainMDP P) (d₀ : S → A) (l : ℕ) :
    meanCVaRPolicyIter P c α β hU d₀ (l + 1) =
      meanCVaRPolicyIterStep P c α β hU (meanCVaRPolicyIter P c α β hU d₀ l) :=
  by rfl

/-- **Finite convergence of mean-CVaR policy iteration to a Bellman local optimality fixed point**
(Theorem 6 part 1 analog, Remark 4). -/
theorem exists_meanCVaRPolicyIter_fixedPoint [Nonempty A] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (d₀ : S → A) :
    ∃ L ≤ Fintype.card (S → A),
      let dStar := meanCVaRPolicyIter P c α β hE.isUnichainMDP d₀ L
      meanCVaRPolicyIterStep P c α β hE.isUnichainMDP dStar = dStar ∧
        IsBellmanLocalOptimalMeanCVaR c α β
          (hE.isUnichainMDP.isUnichain_deterministic dStar) ∧
        IsBellmanLocalOptimalMeanCVaREq c α β
          (hE.isUnichainMDP.isUnichain_deterministic dStar) := by
  let hU := hE.isUnichainMDP
  let N := Fintype.card (S → A)
  by_contra hno_fix; push Not at hno_fix
  have hstep_ne (k : ℕ) (hk : k ≤ N) :
      meanCVaRPolicyIterStep P c α β hU (meanCVaRPolicyIter P c α β hU d₀ k) ≠
        meanCVaRPolicyIter P c α β hU d₀ k := fun hfix ↦ by
    have hbell1 := (meanCVaRPolicyIterStep_eq_self_iff P c α β hU _).mp hfix
    exact hno_fix k hk ⟨hfix, hbell1, (isBellmanLocalOptimalMeanCVaR_iff_eq c hα β _).mp hbell1⟩
  have hstrict_chain : ∀ a b : ℕ, a < b → b ≤ N →
      longRunMeanCVaR c α β (hU.isUnichain_deterministic (meanCVaRPolicyIter P c α β hU d₀ b)) <
        longRunMeanCVaR c α β
          (hU.isUnichain_deterministic (meanCVaRPolicyIter P c α β hU d₀ a)) := by
    intro a b hab hbN; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction m with
    | zero =>
      simpa only [add_zero, meanCVaRPolicyIter_succ] using
        longRunMeanCVaR_meanCVaRPolicyIterStep_lt hE c hα β (hstep_ne a (Nat.le_of_lt hbN))
    | succ k ih =>
      have h1 := ih (by omega) (by omega)
      rw [show a + k + 1 = a + 1 + k by omega] at h1
      have h2 := longRunMeanCVaR_meanCVaRPolicyIterStep_lt hE c hα β
        (hstep_ne (a + 1 + k) (by omega))
      rw [show a + (k + 1) + 1 = (a + 1 + k) + 1 by omega, meanCVaRPolicyIter_succ]
      exact lt_trans h2 h1
  have hinj : Function.Injective (fun k : Fin (N + 1) ↦
      meanCVaRPolicyIter P c α β hU d₀ k.1) := by
    intro k₁ k₂ heq; dsimp only at heq
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq_nat | hgt
    · have hlt_v := hstrict_chain k₁.1 k₂.1 hlt (Nat.lt_succ_iff.mp k₂.2)
      rw [heq] at hlt_v; exact absurd hlt_v (lt_irrefl _)
    · exact Fin.ext heq_nat
    · have hlt_v := hstrict_chain k₂.1 k₁.1 hgt (Nat.lt_succ_iff.mp k₁.2)
      rw [heq] at hlt_v; exact absurd hlt_v (lt_irrefl _)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, N] at hcard; omega

/-- **Finite convergence of Algorithm 1 for mean-$\mathrm{CVaR}$** (Theorem 6 analog, Remark 4)
to a fixed point that is locally optimal whenever $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$. -/
theorem exists_meanCVaRPolicyIter_fixedPoint_and_localOptimal {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (d₀ : S → A) :
    ∃ L ≤ Fintype.card (S → A),
      let dStar := meanCVaRPolicyIter P c α β hE.isUnichainMDP d₀ L
      let hPdStar := hE.isUnichainMDP.isUnichain_deterministic dStar
      meanCVaRPolicyIterStep P c α β hE.isUnichainMDP dStar = dStar ∧
        (∀ (i : S) (a : A),
          (∑ j : S, P i (dStar i) j *
              meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
            meanCVaRCost c α β (longRunVaR c α hPdStar) i (dStar i) ≤
          (∑ j : S, P i a j *
              meanCVaRPotential c α β hPdStar (longRunVaR c α hPdStar) j) +
            meanCVaRCost c α β (longRunVaR c α hPdStar) i a) ∧
        (α < (steadyCostMeasure c hPdStar).real (Set.Iic (longRunVaR c α hPdStar)) →
          IsLocalOptimalMeanCVaR hE.isUnichainMDP c α β dStar) := by
  obtain ⟨s₀⟩ := hE.nonempty_state
  have : Nonempty A := ⟨d₀ s₀⟩
  obtain ⟨L, hL, hfix, hbell1, _⟩ := exists_meanCVaRPolicyIter_fixedPoint hE c hα β d₀
  refine ⟨L, hL, hfix, fun i a ↦ ?_, fun hcdf ↦ ?_⟩
  · have h := hbell1 i a; simp only [meanCVaRQValue_apply] at h; linarith
  · exact isLocalOptimalMeanCVaR_of_isBellmanLocalOptimalMeanCVaR
      hE.isUnichainMDP c hα β hbell1 hcdf

/-- **Convergence of mean-CVaR policy iteration to a mixed-policy local optimum**
(Theorem 6 part 2 analog, Remark 4). -/
theorem meanCVaRPolicyIter_converges_localOptimal [Nonempty A] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (d₀ : S → A)
    (hcdf_all : ∀ d : S → A,
      IsBellmanLocalOptimalMeanCVaR c α β
        (hE.isUnichainMDP.isUnichain_deterministic d) →
        α < (steadyCostMeasure c (hE.isUnichainMDP.isUnichain_deterministic d)).real
          (Set.Iic (longRunVaR c α (hE.isUnichainMDP.isUnichain_deterministic d)))) :
    ∃ L ≤ Fintype.card (S → A),
      IsLocalOptimalMeanCVaR hE.isUnichainMDP c α β
        (meanCVaRPolicyIter P c α β hE.isUnichainMDP d₀ L) := by
  obtain ⟨L, hL, _, hbell, _⟩ := exists_meanCVaRPolicyIter_fixedPoint hE c hα β d₀
  refine ⟨L, hL, isLocalOptimalMeanCVaR_of_isBellmanLocalOptimalMeanCVaR
    hE.isUnichainMDP c hα β hbell (hcdf_all _ hbell)⟩

end MeanCVaRPolicyIteration

end Papers.arxiv_2210_08740
