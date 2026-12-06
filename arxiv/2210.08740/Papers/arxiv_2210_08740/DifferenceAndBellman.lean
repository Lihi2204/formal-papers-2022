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

public import Papers.arxiv_2210_08740.BilevelOptimality

/-!
# Long-Run CVaR Difference Formula, Policy Improvement, and Bellman Local Optimality

Formalizes the middle part of Section 3 of Li Xia and Peter W. Glynn,
*"Risk-Sensitive Markov Decision Processes with Long-Run CVaR Criterion"* (`arXiv:2210.08740v1`):

- Performance potentials / relative value functions $g^d(y)$ solving the policy Poisson equation.
- Performance difference formula for pseudo-$\mathrm{CVaR}$ under any two policies.
- Nonpositivity of the quantile distortion gap $\Delta_{\mathrm{CVaR}}(d', d) \le 0$.
- Closed-form long-run $\mathrm{CVaR}$ difference formula.
- Policy improvement theorem.
- Bellman local optimality equations and their mutual equivalence.

## Main declarations

- `Papers.arxiv_2210_08740.pseudoPotential`,
  `Papers.arxiv_2210_08740.tendsto_sum_pseudoCost_sub_pseudoCVaR_eq_pseudoPotential`: canonical
  Poisson potential $g^\pi(y)$ and its infinite-horizon series
  limit characterization for `pseudoCost c α y`.
- `Papers.arxiv_2210_08740.pseudoCVaR_sub_pseudoCVaR_of_isPolicyPoisson`,
  `Papers.arxiv_2210_08740.pseudoCVaR_sub_pseudoCVaR`: pseudo-$\mathrm{CVaR}$ performance
  difference formula.
- `Papers.arxiv_2210_08740.cvarDistortionGap`,
  `Papers.arxiv_2210_08740.cvarDistortionGap_nonpos`: quantile distortion gap.
- `Papers.arxiv_2210_08740.longRunCVaR_sub_longRunCVaR`: closed-form long-run $\mathrm{CVaR}$
  difference formula.
- `Papers.arxiv_2210_08740.longRunCVaR_le_of_improve`,
  `Papers.arxiv_2210_08740.longRunCVaR_lt_of_strict_improve`: policy improvement monotonicity and
  strict improvement.
- `Papers.arxiv_2210_08740.IsBellmanLocalOptimalCVaR`,
  `Papers.arxiv_2210_08740.IsBellmanLocalOptimalCVaREq`,
  `Papers.arxiv_2210_08740.isBellmanLocalOptimalCVaR_iff_eq`,
  `Papers.arxiv_2210_08740.isBellmanLocalOptimalCVaR_of_optimal`: Bellman local optimality
  equations.

## Source correspondence

- Eq. (15) (`CVaR_MDP_v16.tex:526-531`), Eq. (16) (`CVaR_MDP_v16.tex:535-538`): `pseudoPotential`,
  `tendsto_sum_pseudoCost_sub_pseudoCVaR_eq_pseudoPotential`, `isPolicyPoisson_pseudoPotential`.
- Eq. (14) (`CVaR_MDP_v16.tex:518-523`): `pseudoCVaR_sub_pseudoCVaR_of_isPolicyPoisson`,
  `pseudoCVaR_sub_pseudoCVaR`.
- Eq. (18) (`CVaR_MDP_v16.tex:551-554`): `cvarDistortionGap`, `cvarDistortionGap_nonpos`.
- Lemma 3, Eq. (19) (`CVaR_MDP_v16.tex:559-570`): `longRunCVaR_sub_longRunCVaR_of_isPolicyPoisson`,
  `longRunCVaR_sub_longRunCVaR`.
- Theorem 2, Eq. (20) (`CVaR_MDP_v16.tex:583-595`): `longRunCVaR_le_of_improve`,
  `longRunCVaR_lt_of_strict_improve_recurrent`, `longRunCVaR_lt_of_strict_improve`.
- Theorem 3, Eq. (21)–(22) (`CVaR_MDP_v16.tex:633-646`):
  `IsBellmanLocalOptimalCVaR`, `IsBellmanLocalOptimalCVaREq`, `isBellmanLocalOptimalCVaR_iff_eq`,
  `isBellmanLocalOptimalCVaR_of_optimal`.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2210_08740

/-! ### 1. Performance Potentials and Pseudo-CVaR Difference Formula -/

section PseudoPotentialAndDifference

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Canonical performance potential (relative value function) $g^\pi(y)$ for the pseudo-cost MDP
$\langle S, A, P, \tilde{c}(y) \rangle$. -/
noncomputable def pseudoPotential {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : S → ℝ :=
  policyBias (pseudoCost c α y) hPπ

/-- Definitional equality for `Papers.arxiv_2210_08740.pseudoPotential`. -/
lemma pseudoPotential_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    pseudoPotential c α hPπ y = policyBias (pseudoCost c α y) hPπ :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.pseudoPotential`. -/
@[simp, grind =]
lemma pseudoPotential_apply {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) (s : S) :
    pseudoPotential c α hPπ y s = policyBias (pseudoCost c α y) hPπ s :=
  by rfl

/-- **Infinite-horizon series characterization of `pseudoPotential`**: for
any unichain aperiodic stationary policy `π`, the expected cumulative centered pseudo-cost series
$\sum_{t=0}^T (P^\pi)^t (\tilde{c}^\pi(y) - \widetilde{\mathrm{CVaR}}^\pi(y)\mathbf{1})(i)$
converges to `pseudoPotential c α hPπ y i` as $T \to \infty$. -/
theorem tendsto_sum_pseudoCost_sub_pseudoCVaR_eq_pseudoPotential
    {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) (y : ℝ) (i : S) :
    Tendsto
      (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1),
        (((mdpPolicyTransitionMatrix P π) ^ t *ᵥ
          (mdpPolicyCost (pseudoCost c α y) π - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i))
      atTop (𝓝 (pseudoPotential c α hPπ y i)) := by
  let M := mdpPolicyTransitionMatrix P π
  let r := mdpPolicyCost (pseudoCost c α y) π
  have hstat_r : hPπ.stationaryMatrix *ᵥ r = pseudoCVaR c α hPπ y • (1 : S → ℝ) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, pseudoCVaR_eq_policyAverageCost,
      policyAverageCost_def, policyStationary_apply, r]
  have hterm (t : ℕ) :
      (M ^ t *ᵥ (r - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i =
        ((M ^ t - hPπ.stationaryMatrix) *ᵥ r) i := by
    rw [← hstat_r, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      hPπ.pow_mul_stationaryMatrix t]
  have hsum_eq (T : ℕ) :
      (∑ t ∈ Finset.range (T + 1),
        (M ^ t *ᵥ (r - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i) =
      ∑ j : S, (∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix)) i j * r j := by
    simp_rw [hterm]
    rw [← Finset.sum_apply i (Finset.range (T + 1))
      (fun t ↦ (M ^ t - hPπ.stationaryMatrix) *ᵥ r), ← Matrix.sum_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]
  have hlim_mat :
      Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix))
        atTop (𝓝 hPπ.deviationMatrix) :=
    (hPπ.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
      (fun x _ ↦ (Matrix.isAperiodic_iff M).mp hAp x)).comp (tendsto_add_atTop_nat 1)
  have hlim :
      Tendsto
        (fun T : ℕ ↦
          ∑ j : S, (∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix)) i j * r j)
        atTop (𝓝 (∑ j : S, hPπ.deviationMatrix i j * r j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_mat i) j).mul_const (r j))
  have hrhs : (∑ j : S, hPπ.deviationMatrix i j * r j) = pseudoPotential c α hPπ y i := by
    rw [pseudoPotential_apply, policyBias_apply, Matrix.mulVec, dotProduct]
  rw [hrhs] at hlim
  exact hlim.congr fun T ↦ (hsum_eq T).symm

/-- `pseudoPotential c α hPπ y` solves the policy Poisson equation with gain
`pseudoCVaR c α hPπ y`. -/
theorem isPolicyPoisson_pseudoPotential {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    IsPolicyPoisson P (pseudoCost c α y) π (pseudoCVaR c α hPπ y)
      (pseudoPotential c α hPπ y) := by
  rw [pseudoCVaR_eq_policyAverageCost, pseudoPotential_def]
  exact isPolicyPoisson_policyAverageCost_policyBias (pseudoCost c α y) hPπ

/-- **Pseudo-CVaR performance difference formula for arbitrary Poisson
potentials** between deterministic policies `d` and `d'`. -/
theorem pseudoCVaR_sub_pseudoCVaR_of_isPolicyPoisson {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (y : ℝ) {g : S → ℝ}
    (hg : IsPolicyPoisson P (pseudoCost c α y) (deterministicPolicyMatrix d)
      (pseudoCVaR c α hPd y) g) :
    pseudoCVaR c α hPd' y - pseudoCVaR c α hPd y =
      ∑ i : S, policyStationary hPd' i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) +
          pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)) := by
  rw [pseudoCVaR_eq_policyAverageCost c α hPd' y,
    policyAverageCost_sub_eq_stationary_dotProduct (pseudoCost c α y) hPd'
      (pseudoCVaR c α hPd y) g, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have hpoiss := hg i
  simp only [mdpPolicyCost_deterministicPolicyMatrix,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hpoiss
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    mdpPolicyCost_deterministicPolicyMatrix, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    Matrix.mulVec, dotProduct]
  have hsub_sum : ∑ j : S, (P i (d' i) j - P i (d i) j) * g j =
      (∑ j : S, P i (d' i) j * g j) - ∑ j : S, P i (d i) j * g j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- **Pseudo-CVaR performance difference formula** for deterministic policies
`d` and `d'` using the canonical `pseudoPotential`. -/
theorem pseudoCVaR_sub_pseudoCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (y : ℝ) :
    pseudoCVaR c α hPd' y - pseudoCVaR c α hPd y =
      ∑ i : S, policyStationary hPd' i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd y j) +
          pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)) :=
  pseudoCVaR_sub_pseudoCVaR_of_isPolicyPoisson c α hPd hPd' y
    (isPolicyPoisson_pseudoPotential c α hPd y)

/-- **Pseudo-CVaR performance difference formula** for general randomized stationary policies
`π` and `π'`. -/
theorem pseudoCVaR_sub_pseudoCVaR_stochastic {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π π' : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hPπ' : (mdpPolicyTransitionMatrix P π').IsUnichain) (y : ℝ) :
    pseudoCVaR c α hPπ' y - pseudoCVaR c α hPπ y =
      policyStationary hPπ' ⬝ᵥ
        (mdpPolicyCost (pseudoCost c α y) π' +
          mdpPolicyTransitionMatrix P π' *ᵥ pseudoPotential c α hPπ y -
          (pseudoCVaR c α hPπ y • (1 : S → ℝ) + pseudoPotential c α hPπ y)) := by
  rw [pseudoCVaR_eq_policyAverageCost, pseudoCVaR_eq_policyAverageCost, pseudoPotential_def]
  exact policyAverageCost_sub_policyAverageCost (pseudoCost c α y) hPπ hPπ'

end PseudoPotentialAndDifference

/-! ### 2. Long-Run CVaR Difference Formula and Policy Improvement -/

section CVaRDifferenceAndImprovement

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Quantile distortion gap $\Delta_{\mathrm{CVaR}}(\pi', \pi) := \mathrm{CVaR}^{\pi'} -
\widetilde{\mathrm{CVaR}}^{\pi'}(\mathrm{VaR}^\pi)$. -/
noncomputable def cvarDistortionGap {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π π' : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hPπ' : (mdpPolicyTransitionMatrix P π').IsUnichain) : ℝ :=
  longRunCVaR c α hPπ' - pseudoCVaR c α hPπ' (longRunVaR c α hPπ)

/-- Definitional equality for `Papers.arxiv_2210_08740.cvarDistortionGap`. -/
lemma cvarDistortionGap_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π π' : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hPπ' : (mdpPolicyTransitionMatrix P π').IsUnichain) :
    cvarDistortionGap c α hPπ hPπ' =
      longRunCVaR c α hPπ' - pseudoCVaR c α hPπ' (longRunVaR c α hPπ) :=
  by rfl

/-- **Nonpositivity of the quantile distortion gap**:
$\Delta_{\mathrm{CVaR}}(\pi', \pi) \le 0$ for every $\alpha \in (0, 1)$. -/
theorem cvarDistortionGap_nonpos {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π π' : Matrix S A ℝ}
    (hπ' : IsStochasticMatrix π')
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hPπ' : (mdpPolicyTransitionMatrix P π').IsUnichain) :
    cvarDistortionGap c α hPπ hPπ' ≤ 0 :=
  sub_nonpos.mpr (longRunCVaR_le_pseudoCVaR c hα hπ' hPπ' (longRunVaR c α hPπ))

/-- **Long-run CVaR difference formula** for any
Poisson potential `g` at threshold $y = \mathrm{VaR}^d$. -/
theorem longRunCVaR_sub_longRunCVaR_of_isPolicyPoisson {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    {g : S → ℝ}
    (hg : IsPolicyPoisson P (pseudoCost c α (longRunVaR c α hPd)) (deterministicPolicyMatrix d)
      (pseudoCVaR c α hPd (longRunVaR c α hPd)) g) :
    longRunCVaR c α hPd' - longRunCVaR c α hPd =
      (∑ i : S, policyStationary hPd' i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) +
          pseudoCost c α (longRunVaR c α hPd) i (d' i) -
          pseudoCost c α (longRunVaR c α hPd) i (d i))) +
      cvarDistortionGap c α hPd hPd' := by
  have h1 := longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd
  have h2 := pseudoCVaR_sub_pseudoCVaR_of_isPolicyPoisson c α hPd hPd' (longRunVaR c α hPd) hg
  rw [cvarDistortionGap_def]
  linarith

/-- **Long-run CVaR difference formula** for
deterministic policies `d` and `d'` using `pseudoPotential`. -/
theorem longRunCVaR_sub_longRunCVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain) :
    longRunCVaR c α hPd' - longRunCVaR c α hPd =
      (∑ i : S, policyStationary hPd' i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) *
            pseudoPotential c α hPd (longRunVaR c α hPd) j) +
          pseudoCost c α (longRunVaR c α hPd) i (d' i) -
          pseudoCost c α (longRunVaR c α hPd) i (d i))) +
      cvarDistortionGap c α hPd hPd' :=
  longRunCVaR_sub_longRunCVaR_of_isPolicyPoisson c hα hPd hPd'
    (isPolicyPoisson_pseudoPotential c α hPd (longRunVaR c α hPd))

/-- **Long-run CVaR difference formula** for randomized stationary policies `π` and `π'`. -/
theorem longRunCVaR_sub_longRunCVaR_stochastic {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π π' : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hPπ' : (mdpPolicyTransitionMatrix P π').IsUnichain) :
    longRunCVaR c α hPπ' - longRunCVaR c α hPπ =
      policyStationary hPπ' ⬝ᵥ
        (mdpPolicyCost (pseudoCost c α (longRunVaR c α hPπ)) π' +
          mdpPolicyTransitionMatrix P π' *ᵥ pseudoPotential c α hPπ (longRunVaR c α hPπ) -
          (pseudoCVaR c α hPπ (longRunVaR c α hPπ) • (1 : S → ℝ) +
            pseudoPotential c α hPπ (longRunVaR c α hPπ))) +
      cvarDistortionGap c α hPπ hPπ' := by
  have h1 := longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ
  have h2 := pseudoCVaR_sub_pseudoCVaR_stochastic c α hPπ hPπ' (longRunVaR c α hPπ)
  rw [cvarDistortionGap_def]
  linarith

/-- **Policy improvement monotonicity (Theorem 2, part 1, `CVaR_MDP_v16.tex:583-595`)**: if a
deterministic policy `d'` satisfies Eq. (20) (`CVaR_MDP_v16.tex:586-591`) at every state `i : S`,
then $\mathrm{CVaR}^{d'} \le \mathrm{CVaR}^d$. -/
theorem longRunCVaR_le_of_improve {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d' i) ≤
      (∑ j : S, P i (d i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d i)) :
    longRunCVaR c α hPd' ≤ longRunCVaR c α hPd := by
  have hdiff := longRunCVaR_sub_longRunCVaR c hα hPd hPd'
  have hgap := cvarDistortionGap_nonpos c hα
    (isStochasticMatrix_deterministicPolicyMatrix d') hPd hPd'
  have hsum : ∑ i : S, policyStationary hPd' i *
      ((∑ j : S, (P i (d' i) j - P i (d i) j) *
          pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d' i) -
        pseudoCost c α (longRunVaR c α hPd) i (d i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
      ((isProbDist_policyStationary hPd').nonneg i) ?_
    have hsub_sum : ∑ j : S, (P i (d' i) j - P i (d i) j) *
          pseudoPotential c α hPd (longRunVaR c α hPd) j =
        (∑ j : S, P i (d' i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) -
          ∑ j : S, P i (d i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith [himp i]
  linarith

/-- **Strict policy improvement on the recurrent class**: if `d'` weakly improves at every state
and strictly improves at some state `i₀ ∈ hPd'.uniqueClosedClass`, then $\mathrm{CVaR}^{d'} <
\mathrm{CVaR}^d$. -/
theorem longRunCVaR_lt_of_strict_improve_recurrent {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d' i) ≤
      (∑ j : S, P i (d i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d i))
    {i₀ : S} (hi₀ : i₀ ∈ hPd'.uniqueClosedClass)
    (hstrict :
      (∑ j : S, P i₀ (d' i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i₀ (d' i₀) <
      (∑ j : S, P i₀ (d i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i₀ (d i₀)) :
    longRunCVaR c α hPd' < longRunCVaR c α hPd := by
  have hdiff := longRunCVaR_sub_longRunCVaR c hα hPd hPd'
  have hgap := cvarDistortionGap_nonpos c hα
    (isStochasticMatrix_deterministicPolicyMatrix d') hPd hPd'
  have hsum : ∑ i : S, policyStationary hPd' i *
      ((∑ j : S, (P i (d' i) j - P i (d i) j) *
          pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d' i) -
        pseudoCost c α (longRunVaR c α hPd) i (d i)) < ∑ _i : S, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · refine mul_nonpos_of_nonneg_of_nonpos ((isProbDist_policyStationary hPd').nonneg i) ?_
      have hsub_sum : ∑ j : S, (P i (d' i) j - P i (d i) j) *
            pseudoPotential c α hPd (longRunVaR c α hPd) j =
          (∑ j : S, P i (d' i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) -
            ∑ j : S, P i (d i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith [himp i]
    · refine mul_neg_of_pos_of_neg
        ((policyStationary_pos_iff_mem_uniqueClosedClass hPd' i₀).mpr hi₀) ?_
      have hsub_sum : ∑ j : S, (P i₀ (d' i₀) j - P i₀ (d i₀) j) *
            pseudoPotential c α hPd (longRunVaR c α hPd) j =
          (∑ j : S, P i₀ (d' i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) -
            ∑ j : S, P i₀ (d i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith [hstrict]
  simp only [Finset.sum_const_zero] at hsum
  linarith

/-- **Strict policy improvement (Theorem 2, part 2, `CVaR_MDP_v16.tex:583-595`)**: under
irreducibility (ergodicity) of `P^{d'}`, strict inequality in Eq. (20) (`CVaR_MDP_v16.tex:586-591`)
at any single state `i₀ : S` implies strictly lower long-run CVaR
$\mathrm{CVaR}^{d'} < \mathrm{CVaR}^d$. -/
theorem longRunCVaR_lt_of_strict_improve {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain)
    (hIrr' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsIrreducible)
    (himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d' i) ≤
      (∑ j : S, P i (d i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i (d i))
    {i₀ : S}
    (hstrict :
      (∑ j : S, P i₀ (d' i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i₀ (d' i₀) <
      (∑ j : S, P i₀ (d i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
        pseudoCost c α (longRunVaR c α hPd) i₀ (d i₀)) :
    longRunCVaR c α hPd' < longRunCVaR c α hPd := by
  have : Nonempty S := hPd'.nonempty
  have hi₀ : i₀ ∈ hPd'.uniqueClosedClass := by
    rw [hIrr'.uniqueClosedClass_eq_univ]; exact Set.mem_univ i₀
  exact longRunCVaR_lt_of_strict_improve_recurrent c hα hPd hPd' himp hi₀ hstrict

end CVaRDifferenceAndImprovement

/-! ### 3. Bellman Local Optimality Equations -/

section BellmanLocalOptimality

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- State-action Q-value at threshold `y` using the potential `g`:
$Q(i, a) = \tilde{c}(y, i, a) + \sum_{j \in S} P(i, a, j)\, g(j)$. -/
noncomputable def pseudoQValue (P : S → A → S → ℝ) (c : S → A → ℝ) (α y : ℝ)
    (g : S → ℝ) (i : S) (a : A) : ℝ :=
  pseudoCost c α y i a + ∑ j : S, P i a j * g j

omit [DecidableEq S] [Fintype A] in
/-- Definitional equality for `Papers.arxiv_2210_08740.pseudoQValue`. -/
lemma pseudoQValue_def (P : S → A → S → ℝ) (c : S → A → ℝ) (α y : ℝ) (g : S → ℝ) :
    pseudoQValue P c α y g = fun i a ↦ pseudoCost c α y i a + ∑ j : S, P i a j * g j :=
  by rfl

omit [DecidableEq S] [Fintype A] in
/-- Pointwise evaluation of `Papers.arxiv_2210_08740.pseudoQValue`. -/
@[simp, grind =]
lemma pseudoQValue_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (α y : ℝ) (g : S → ℝ)
    (i : S) (a : A) :
    pseudoQValue P c α y g i a = pseudoCost c α y i a + ∑ j : S, P i a j * g j :=
  by rfl

/-- **Bellman local optimality condition (action-minimizer form)**:
at every state `i : S`, $d(i)$ minimizes $\tilde{c}(\mathrm{VaR}^d, i, a) +
\sum_{j \in S} P(i, a, j)\, g^d(\mathrm{VaR}^d, j)$ over $a \in A$. -/
def IsBellmanLocalOptimalCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) : Prop :=
  ∀ (i : S) (a : A),
    pseudoQValue P c α (longRunVaR c α hPd) (pseudoPotential c α hPd (longRunVaR c α hPd))
      i (d i) ≤
    pseudoQValue P c α (longRunVaR c α hPd) (pseudoPotential c α hPd (longRunVaR c α hPd))
      i a

/-- Definitional equality for `Papers.arxiv_2210_08740.IsBellmanLocalOptimalCVaR`. -/
lemma isBellmanLocalOptimalCVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsBellmanLocalOptimalCVaR c α hPd =
      (∀ (i : S) (a : A),
        pseudoQValue P c α (longRunVaR c α hPd) (pseudoPotential c α hPd (longRunVaR c α hPd))
          i (d i) ≤
        pseudoQValue P c α (longRunVaR c α hPd) (pseudoPotential c α hPd (longRunVaR c α hPd))
          i a) :=
  by rfl

/-- **Bellman local optimality equation (fixed-point form)**:
$g^d(\mathrm{VaR}^d, i) + \mathrm{CVaR}^d = \min_{a \in A}\{\tilde{c}(\mathrm{VaR}^d, i, a) +
\sum_{j \in S} P(i, a, j)\, g^d(\mathrm{VaR}^d, j)\}$ for all $i \in S$. -/
def IsBellmanLocalOptimalCVaREq [Nonempty A] {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) : Prop :=
  ∀ i : S,
    pseudoPotential c α hPd (longRunVaR c α hPd) i + longRunCVaR c α hPd =
      Finset.univ.inf' Finset.univ_nonempty fun a : A ↦
        pseudoQValue P c α (longRunVaR c α hPd) (pseudoPotential c α hPd (longRunVaR c α hPd)) i a

/-- Definitional equality for `Papers.arxiv_2210_08740.IsBellmanLocalOptimalCVaREq`. -/
lemma isBellmanLocalOptimalCVaREq_def [Nonempty A] {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsBellmanLocalOptimalCVaREq c α hPd =
      (∀ i : S,
        pseudoPotential c α hPd (longRunVaR c α hPd) i + longRunCVaR c α hPd =
          Finset.univ.inf' Finset.univ_nonempty fun a : A ↦
            pseudoQValue P c α (longRunVaR c α hPd)
              (pseudoPotential c α hPd (longRunVaR c α hPd)) i a) :=
  by rfl

/-- **Equivalence of Eq. (21) and Eq. (22) (`CVaR_MDP_v16.tex:636-645`)**:
for any unichain deterministic policy `d` and $\alpha \in (0, 1)$, the two forms of the Bellman
local optimality equations are equivalent. -/
theorem isBellmanLocalOptimalCVaR_iff_eq [Nonempty A] {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsBellmanLocalOptimalCVaR c α hPd ↔ IsBellmanLocalOptimalCVaREq c α hPd := by
  have hpoiss (i : S) :
      pseudoPotential c α hPd (longRunVaR c α hPd) i + longRunCVaR c α hPd =
        pseudoQValue P c α (longRunVaR c α hPd) (pseudoPotential c α hPd (longRunVaR c α hPd))
          i (d i) := by
    have hp := isPolicyPoisson_pseudoPotential c α hPd (longRunVaR c α hPd) i
    simp only [mdpPolicyCost_deterministicPolicyMatrix,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hp
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
      (isStochasticMatrix_deterministicPolicyMatrix d) hPd, pseudoQValue_apply]
    linarith
  constructor
  · intro hmin i
    rw [hpoiss i]
    exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ hmin i a)
      (Finset.inf'_le _ (Finset.mem_univ (d i)))
  · intro heq i a
    have hi := heq i
    rw [hpoiss i] at hi
    rw [hi]
    exact Finset.inf'_le _ (Finset.mem_univ a)

/-- **Necessity of the Bellman local optimality equations (Theorem 3, `CVaR_MDP_v16.tex:633-646`)**:
in an ergodic MDP (`IsErgodicMDP P`), every globally optimal deterministic policy $d^*$ satisfies
both Eq. (21) and Eq. (22). -/
theorem isBellmanLocalOptimalCVaR_of_optimal [Nonempty A] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {dStar : S → A}
    (hopt : ∀ d' : S → A,
      longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic dStar) ≤
        longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d')) :
    IsBellmanLocalOptimalCVaR c α (hE.isUnichainMDP.isUnichain_deterministic dStar) ∧
      IsBellmanLocalOptimalCVaREq c α (hE.isUnichainMDP.isUnichain_deterministic dStar) := by
  let hPd := hE.isUnichainMDP.isUnichain_deterministic dStar
  have h1 : IsBellmanLocalOptimalCVaR c α hPd := by
    intro i₀ a₀
    by_contra hlt; push Not at hlt
    let d' : S → A := Function.update dStar i₀ a₀
    let hPd' := hE.isUnichainMDP.isUnichain_deterministic d'
    have himp : ∀ i : S,
        (∑ j : S, P i (d' i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
          pseudoCost c α (longRunVaR c α hPd) i (d' i) ≤
        (∑ j : S, P i (dStar i) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
          pseudoCost c α (longRunVaR c α hPd) i (dStar i) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [d', Function.update_self]
        simp only [pseudoQValue_apply] at hlt
        linarith
      · simp [d', Function.update_of_ne hi]
    have hstrict :
        (∑ j : S, P i₀ (d' i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
          pseudoCost c α (longRunVaR c α hPd) i₀ (d' i₀) <
        (∑ j : S, P i₀ (dStar i₀) j * pseudoPotential c α hPd (longRunVaR c α hPd) j) +
          pseudoCost c α (longRunVaR c α hPd) i₀ (dStar i₀) := by
      simp only [d', Function.update_self]
      simp only [pseudoQValue_apply] at hlt
      linarith
    have hlt_cvar := longRunCVaR_lt_of_strict_improve c hα hPd hPd'
      (hE.isIrreducible_deterministic d') himp hstrict
    exact not_lt_of_ge (hopt d') hlt_cvar
  exact ⟨h1, (isBellmanLocalOptimalCVaR_iff_eq c hα hPd).mp h1⟩

end BellmanLocalOptimality

end Papers.arxiv_2210_08740
