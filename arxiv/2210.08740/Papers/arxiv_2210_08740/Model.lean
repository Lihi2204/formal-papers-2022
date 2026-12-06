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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.Quantile.Finite

/-!
# Problem Formulation for Long-Run CVaR Markov Decision Processes

Formalizes Section 2 of Li Xia and Peter W. Glynn, *"Risk-Sensitive
Markov Decision Processes with Long-Run CVaR Criterion"* (`arXiv:2210.08740v1`), on canonical
`Mathlib`, `TauCeti`, and `PaperLib` Markov decision process and risk-measure carriers:

- Finite ergodic MDPs (`IsErgodicMDP`) and stationary state-action occupancy measures
  (`ProbabilityTheory.policyStateActionOccupancy`).
- Steady-state and time-marginal cost laws on `ℝ` (`steadyCostMeasure`,
  `timeMarginalCostMeasure`), long-run Value-at-Risk (`longRunVaR`), and long-run Conditional
  Value-at-Risk (`longRunCVaR`).
- Pseudo-cost (`pseudoCost`) and pseudo-CVaR (`pseudoCVaR`), their equivalence with the
  Rockafellar–Uryasev excess-loss functional and standard long-run average cost, the identity
  `longRunCVaR = pseudoCVaR (longRunVaR)`, and asymptotic convergence of time-marginal state
  distributions (`tendsto_timeMarginalState_ergodic`), time-marginal VaR (under
  $F^\pi(\mathrm{VaR}^\pi) > \alpha$), time-marginal CVaR, and Cesàro-averaged CVaR under
  aperiodicity.

## Main declarations

- `Papers.arxiv_2210_08740.IsErgodicMDP`: ergodic finite MDP predicate (nonempty state and action
  sets with irreducible and aperiodic Markov chains under every deterministic stationary policy).
- `Papers.arxiv_2210_08740.isProbDist_policyStateActionOccupancy`,
  `Papers.arxiv_2210_08740.policyStateActionOccupancy_flow_balance`,
  `Papers.arxiv_2210_08740.steadyCostMeasure`: probability-distribution and flow-balance
  properties of `ProbabilityTheory.policyStateActionOccupancy`, and the steady-state cost law
  on `ℝ`.
- `Papers.arxiv_2210_08740.longRunVaR`, `Papers.arxiv_2210_08740.longRunCVaR`: long-run
  $\mathrm{VaR}$ and $\mathrm{CVaR}$ at confidence level $\alpha \in (0, 1)$.
- `Papers.arxiv_2210_08740.pseudoCost`, `Papers.arxiv_2210_08740.pseudoCVaR`: pseudo-cost
  $\tilde{c}(y, i, a)$ and long-run pseudo-CVaR $\widetilde{\mathrm{CVaR}}^\pi(y)$.
- `Papers.arxiv_2210_08740.longRunCVaR_eq_pseudoCVaR_longRunVaR`,
  `Papers.arxiv_2210_08740.tendsto_timeMarginalState_ergodic`,
  `Papers.arxiv_2210_08740.eventually_timeMarginalVaR_eq`,
  `Papers.arxiv_2210_08740.tendsto_timeMarginalVaR`,
  `Papers.arxiv_2210_08740.tendsto_timeMarginalCVaR`,
  `Papers.arxiv_2210_08740.tendsto_cesaro_timeMarginalCVaR`: Rockafellar–Uryasev evaluation
  identity and time-marginal / Cesàro convergence.

## Source correspondence

- Section 2 (`CVaR_MDP_v16.tex:257-304`): `IsErgodicMDP`,
  `isErgodicMDP_iff_forall_isStochasticMatrix`, `isProbDist_policyStateActionOccupancy`,
  `policyStateActionOccupancy_flow_balance`, `steadyCostMeasure`,
  `tendsto_timeMarginalState_ergodic`.
- Eq. (1) (`CVaR_MDP_v16.tex:317-325`) and Eq. (2) (`CVaR_MDP_v16.tex:327-329`): `longRunVaR`,
  `longRunCVaR`, `timeMarginalCostMeasure`, `eventually_timeMarginalVaR_eq`,
  `tendsto_timeMarginalVaR`, `tendsto_timeMarginalCVaR`, `tendsto_cesaro_timeMarginalCVaR`.
- Eq. (4) (`CVaR_MDP_v16.tex:345-348`) and Eq. (6) (`CVaR_MDP_v16.tex:365-367`): `pseudoCost`,
  `pseudoCVaR`, `pseudoCVaR_eq_rockafellarUryasevObj`, `pseudoCVaR_eq_policyAverageCost`,
  `longRunCVaR_eq_pseudoCVaR_longRunVaR`.

## Formalization notes

1. **Discrete-atom $\mathrm{CVaR}$ definition (`CVaR_MDP_v16.tex:305-308`)**: Section 2 writes the
   informal conditional expectation $\mathrm{CVaR}(C_t^d) := \mathbb{E}\{C_t^d \mid C_t^d \ge
   F_{C_t^d}^{-1}(\alpha)\}$, which omits tail-splitting when the discrete cost law has a positive
   atom at $\mathrm{VaR}$ and therefore disagrees with Eq. (6) (`CVaR_MDP_v16.tex:365-367`) and
   Lemma 1 (`CVaR_MDP_v16.tex:389-397`) (see
   `Papers.arxiv_2210_08740.counterexample_conditionalExpectation_eq_CVaR3` in `Witnesses.lean`).
   We define `longRunCVaR` via the standard Rockafellar–Uryasev expected shortfall
   `ProbabilityTheory.expectedShortfall (steadyCostMeasure c hPπ) α`, matching Eq. (1), Eq. (6),
   and Lemma 1 unconditionally for all discrete steady-state laws.
2. **Time-marginal $\mathrm{VaR}$ convergence (Eq. (2), `CVaR_MDP_v16.tex:327-329`)**: the paper
   states $\mathrm{VaR}^\pi = \lim_{t \to \infty} \mathrm{VaR}(C_t^\pi)$ unconditionally for
   ergodic MDPs. Because the state-action space is finite, if the steady-state cost CDF hits
   $\alpha$ with equality at $\mathrm{VaR}^\pi$ ($F^\pi(\mathrm{VaR}^\pi) = \alpha$),
   $\mathrm{VaR}(C_t^\pi)$ can jump to the next larger cost atom when
   $F_{C_t^\pi}(\mathrm{VaR}^\pi) < \alpha$ (see `Papers.arxiv_2210_08740.counterexample_eq_VaR1`
   in `Witnesses.lean`). Under the sharp quantile non-degeneracy hypothesis
   $F^\pi(\mathrm{VaR}^\pi) > \alpha$, `eventually_timeMarginalVaR_eq` and `tendsto_timeMarginalVaR`
   establish the limit.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2210_08740

/-! ### 1. Ergodic Finite MDPs and Stationary State-Action Distributions -/

section ErgodicMDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- A finite MDP transition kernel `P : S → A → S → ℝ` is **ergodic** if `S` and `A` are
nonempty, `P` is a valid MDP transition kernel, and every deterministic stationary policy
`d : S → A` induces an irreducible and aperiodic Markov chain `P^d`. -/
def IsErgodicMDP (P : S → A → S → ℝ) : Prop :=
  Nonempty S ∧ Nonempty A ∧ IsMDPTransitionKernel P ∧
    ∀ d : S → A,
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible ∧
        (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic

/-- Definitional equality for `Papers.arxiv_2210_08740.IsErgodicMDP`. -/
lemma isErgodicMDP_def (P : S → A → S → ℝ) :
    IsErgodicMDP P =
      (Nonempty S ∧ Nonempty A ∧ IsMDPTransitionKernel P ∧
        ∀ d : S → A,
          (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible ∧
            (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic) :=
  by rfl

/-- Characterization of `Papers.arxiv_2210_08740.IsErgodicMDP`. -/
@[simp, grind =]
lemma isErgodicMDP_iff (P : S → A → S → ℝ) :
    IsErgodicMDP P ↔
      Nonempty S ∧ Nonempty A ∧ IsMDPTransitionKernel P ∧
        ∀ d : S → A,
          (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible ∧
            (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic :=
  Iff.rfl

/-- Every ergodic MDP acts on a nonempty state space. -/
lemma IsErgodicMDP.nonempty_state {P : S → A → S → ℝ} (hE : IsErgodicMDP P) : Nonempty S := hE.1

/-- Every ergodic MDP acts on a nonempty action space. -/
lemma IsErgodicMDP.nonempty_action {P : S → A → S → ℝ} (hE : IsErgodicMDP P) : Nonempty A :=
  hE.2.1

/-- Every ergodic MDP has a valid MDP transition kernel. -/
lemma IsErgodicMDP.isMDPTransitionKernel {P : S → A → S → ℝ} (hE : IsErgodicMDP P) :
    IsMDPTransitionKernel P := hE.2.2.1

/-- In an ergodic MDP, every deterministic policy induces an irreducible transition matrix. -/
lemma IsErgodicMDP.isIrreducible_deterministic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (d : S → A) :
    (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible := (hE.2.2.2 d).1

/-- In an ergodic MDP, every deterministic policy induces an aperiodic transition matrix. -/
lemma IsErgodicMDP.isAperiodic_deterministic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (d : S → A) :
    (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic := (hE.2.2.2 d).2

/-- Every ergodic MDP is a unichain MDP (`ProbabilityTheory.IsUnichainMDP`). -/
theorem IsErgodicMDP.isUnichainMDP {P : S → A → S → ℝ} (hE : IsErgodicMDP P) :
    IsUnichainMDP P :=
  ⟨hE.isMDPTransitionKernel, fun d ↦
    have : Nonempty S := hE.nonempty_state
    (hE.isIrreducible_deterministic d).isUnichain
      (isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel
        (isStochasticMatrix_deterministicPolicyMatrix d))⟩

private lemma matrix_pow_nonneg_of_nonneg {M : Matrix S S ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih i w) (hM w j)

private lemma matrix_pow_pos_of_pos_imp {M N : Matrix S S ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    (hMN : ∀ i j, 0 < M i j → 0 < N i j) (k : ℕ) :
    ∀ i j, 0 < (M ^ k) i j → 0 < (N ^ k) i j := by
  induction k with
  | zero =>
    intro i j hpos
    simpa [Matrix.one_apply] using hpos
  | succ n ih =>
    intro i j hpos
    rw [pow_succ, Matrix.mul_apply] at hpos ⊢
    obtain ⟨w, _, hw⟩ := Finset.sum_pos_iff_of_nonneg
      (fun w _ ↦ mul_nonneg (matrix_pow_nonneg_of_nonneg hM n i w) (hM w j)) |>.mp hpos
    have h1 : 0 < (M ^ n) i w := by
      by_contra hle; push Not at hle
      have h0 : (M ^ n) i w = 0 := le_antisymm hle (matrix_pow_nonneg_of_nonneg hM n i w)
      simp [h0] at hw
    have h2 : 0 < M w j := by
      by_contra hle; push Not at hle
      have h0 : M w j = 0 := le_antisymm hle (hM w j)
      simp [h0] at hw
    have hterm : 0 < (N ^ n) i w * N w j := mul_pos (ih i w h1) (hMN w j h2)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (matrix_pow_nonneg_of_nonneg hN n i z) (hN z j))
      (Finset.mem_univ w))

/-- In an ergodic MDP, every randomized stationary policy `π` induces an irreducible transition
matrix `P^π`. -/
theorem IsErgodicMDP.isIrreducible_stochastic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    (mdpPolicyTransitionMatrix P π).IsIrreducible := by
  classical
  have : Nonempty S := hE.nonempty_state
  have hM : IsStochasticMatrix (mdpPolicyTransitionMatrix P π) :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel hπ
  have hex_act : ∀ s : S, ∃ a : A, 0 < π s a := fun s ↦ by
    by_contra hNo; push Not at hNo
    have hzero : ∑ a : A, π s a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hNo a) (hπ.nonneg s a)
    linarith [hπ.row_sum s]
  choose d hd_pos using hex_act
  have hMd_irr := hE.isIrreducible_deterministic d
  have hpos_edge : ∀ u v,
      0 < mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) u v →
        0 < mdpPolicyTransitionMatrix P π u v := fun u v hpos ↦ by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hpos
    rw [mdpPolicyTransitionMatrix_apply]
    have hprod : 0 < P u (d u) v * π u (d u) := mul_pos hpos (hd_pos u)
    exact lt_of_lt_of_le hprod (Finset.single_le_sum
      (fun a _ ↦ mul_nonneg (hE.isMDPTransitionKernel.nonneg u a v) (hπ.nonneg u a))
      (Finset.mem_univ (d u)))
  refine ⟨hM.nonneg, fun s s' ↦ ?_⟩
  obtain ⟨p, hp_pos⟩ := hMd_irr.connected s s'
  let qMd := Matrix.toQuiver (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))
  let qM := Matrix.toQuiver (mdpPolicyTransitionMatrix P π)
  have hlift : ∀ {u v : S} (q : @Quiver.Path S qMd u v),
      ∃ q' : @Quiver.Path S qM u v,
        @Quiver.Path.length S qM u v q' = @Quiver.Path.length S qMd u v q := by
    intro u v q
    induction q with
    | nil => exact ⟨Quiver.Path.nil, rfl⟩
    | cons q₁ e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨Quiver.Path.cons q' ⟨hpos_edge _ _ e.down⟩, by
        simp only [Quiver.Path.length_cons, hq']⟩
  obtain ⟨q', hq'⟩ := hlift p
  exact ⟨q', hq' ▸ hp_pos⟩

/-- In an ergodic MDP, every randomized stationary policy `π` induces an aperiodic transition
matrix `P^π`. -/
theorem IsErgodicMDP.isAperiodic_stochastic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    (mdpPolicyTransitionMatrix P π).IsAperiodic := by
  classical
  have : Nonempty S := hE.nonempty_state
  have hM : IsStochasticMatrix (mdpPolicyTransitionMatrix P π) :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel hπ
  have hex_act : ∀ s : S, ∃ a : A, 0 < π s a := fun s ↦ by
    by_contra hNo; push Not at hNo
    have hzero : ∑ a : A, π s a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hNo a) (hπ.nonneg s a)
    linarith [hπ.row_sum s]
  choose d hd_pos using hex_act
  have hMd_stoch := isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel
    (isStochasticMatrix_deterministicPolicyMatrix d)
  have hMd_ap := hE.isAperiodic_deterministic d
  have hpos_edge : ∀ u v,
      0 < mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) u v →
        0 < mdpPolicyTransitionMatrix P π u v := fun u v hpos ↦ by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hpos
    rw [mdpPolicyTransitionMatrix_apply]
    have hprod : 0 < P u (d u) v * π u (d u) := mul_pos hpos (hd_pos u)
    exact lt_of_lt_of_le hprod (Finset.single_le_sum
      (fun a _ ↦ mul_nonneg (hE.isMDPTransitionKernel.nonneg u a v) (hπ.nonneg u a))
      (Finset.mem_univ (d u)))
  rw [Matrix.isAperiodic_iff] at hMd_ap ⊢
  intro s
  obtain ⟨N, hN⟩ := hMd_ap s
  exact ⟨N, fun k hk ↦
    matrix_pow_pos_of_pos_imp hMd_stoch.nonneg hM.nonneg hpos_edge k s s (hN k hk)⟩

/-- An MDP transition kernel `P` is ergodic if and only if `S` and `A` are nonempty, `P` is a
valid transition kernel, and every randomized stationary policy `π` induces an irreducible and
aperiodic transition matrix `P^π`. -/
theorem isErgodicMDP_iff_forall_isStochasticMatrix {P : S → A → S → ℝ} :
    IsErgodicMDP P ↔
      Nonempty S ∧ Nonempty A ∧ IsMDPTransitionKernel P ∧
        ∀ π : Matrix S A ℝ, IsStochasticMatrix π →
          (mdpPolicyTransitionMatrix P π).IsIrreducible ∧
            (mdpPolicyTransitionMatrix P π).IsAperiodic := by
  constructor
  · intro hE
    exact ⟨hE.nonempty_state, hE.nonempty_action, hE.isMDPTransitionKernel,
      fun π hπ ↦ ⟨hE.isIrreducible_stochastic hπ, hE.isAperiodic_stochastic hπ⟩⟩
  · rintro ⟨hS, hA, hP, hπ⟩
    exact ⟨hS, hA, hP, fun d ↦ hπ _ (isStochasticMatrix_deterministicPolicyMatrix d)⟩

/-- In an ergodic MDP, the stationary distribution `policyStationary` of every randomized policy `π`
assigns strictly positive probability to every state `s : S`. -/
theorem IsErgodicMDP.policyStationary_pos {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    0 < policyStationary (hE.isUnichainMDP.isUnichain_stochastic hπ) s := by
  have : Nonempty S := hE.nonempty_state
  have hIrr := hE.isIrreducible_stochastic hπ
  rw [policyStationary_pos_iff_mem_uniqueClosedClass, hIrr.uniqueClosedClass_eq_univ]
  exact Set.mem_univ s

end ErgodicMDP

/-! ### 2. Steady-State State-Action Distribution and Cost Law -/

section SteadyStateCost

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Nonnegativity of `ProbabilityTheory.policyStateActionOccupancy`. -/
lemma policyStateActionOccupancy_nonneg {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (sa : S × A) : 0 ≤ policyStateActionOccupancy hPπ sa :=
  mul_nonneg ((isProbDist_policyStationary hPπ).nonneg sa.1) (hπ.nonneg sa.1 sa.2)

/-- `ProbabilityTheory.policyStateActionOccupancy` is a probability distribution on `S × A`. -/
theorem isProbDist_policyStateActionOccupancy {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsProbDist (policyStateActionOccupancy hPπ) :=
  ⟨policyStateActionOccupancy_nonneg hπ hPπ, sum_policyStateActionOccupancy hπ hPπ⟩

/-- Steady-state flow-balance equations for `ProbabilityTheory.policyStateActionOccupancy`:
$\sum_a \pi^\pi(j, a) = \sum_{i, a} \pi^\pi(i, a)\, P(i, a, j)$. -/
theorem policyStateActionOccupancy_flow_balance {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (j : S) :
    ∑ a : A, policyStateActionOccupancy hPπ (j, a) =
      ∑ i : S, ∑ a : A, policyStateActionOccupancy hPπ (i, a) * P i a j := by
  rw [sum_policyStateActionOccupancy_action hπ hPπ j]
  have hstat := congrFun (isStationaryMeasure_policyStationary hPπ) j
  rw [Matrix.vecMul, dotProduct] at hstat
  rw [← hstat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [policyStateActionOccupancy_apply]
    dsimp only
    ring

/-- Steady-state probability measure of the instantaneous cost on `ℝ` under stationary policy `π`:
$\mu_c^\pi = \sum_{(i, a) \in S \times A} \pi^\pi(i, a)\, \delta_{c(i, a)}$. -/
noncomputable def steadyCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : Measure ℝ :=
  Measure.sum fun sa : S × A ↦
    ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac (c sa.1 sa.2)

/-- Definitional equality for `Papers.arxiv_2210_08740.steadyCostMeasure`. -/
lemma steadyCostMeasure_def {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    steadyCostMeasure c hPπ =
      Measure.sum fun sa : S × A ↦
        ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac (c sa.1 sa.2) :=
  by rfl

/-- Evaluation of `steadyCostMeasure c hPπ` on a set `B : Set ℝ`. -/
@[simp, grind =]
lemma steadyCostMeasure_apply {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (B : Set ℝ) :
    steadyCostMeasure c hPπ B =
      ∑ sa : S × A,
        ENNReal.ofReal (policyStateActionOccupancy hPπ sa) * B.indicator 1 (c sa.1 sa.2) := by
  rw [steadyCostMeasure_def, Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul]

/-- `steadyCostMeasure c hPπ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_steadyCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsProbabilityMeasure (steadyCostMeasure c hPπ) := by
  refine ⟨?_⟩
  rw [steadyCostMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ policyStateActionOccupancy_nonneg hπ hPπ sa),
    sum_policyStateActionOccupancy hπ hPπ, ENNReal.ofReal_one]

/-- Every function `f : ℝ → ℝ` is integrable with respect to `steadyCostMeasure c hPπ`. -/
theorem integrable_steadyCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (f : ℝ → ℝ) :
    Integrable f (steadyCostMeasure c hPπ) := by
  rw [steadyCostMeasure_def]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) Summable.of_finite

/-- Integration against `steadyCostMeasure c hPπ` expands as the finite expectation over
`policyStateActionOccupancy hPπ`. -/
theorem integral_steadyCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (f : ℝ → ℝ) :
    ∫ x, f x ∂(steadyCostMeasure c hPπ) =
      ∑ sa : S × A, policyStateActionOccupancy hPπ sa * f (c sa.1 sa.2) := by
  rw [steadyCostMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [ENNReal.toReal_ofReal (policyStateActionOccupancy_nonneg hπ hPπ sa), smul_eq_mul]

/-- The mean of `steadyCostMeasure c hPπ` equals `policyAverageCost c hPπ`. -/
theorem integral_id_steadyCostMeasure_eq_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    ∫ x, x ∂(steadyCostMeasure c hPπ) = policyAverageCost c hPπ := by
  have hid := integral_steadyCostMeasure c hπ hPπ id
  simp only [id_eq] at hid
  rw [hid, Fintype.sum_prod_type, policyAverageCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [policyStateActionOccupancy_apply, mdpPolicyCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Real-valued measure of a set `B` under `steadyCostMeasure c hPπ`. -/
theorem steadyCostMeasure_real_eq_sum {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (B : Set ℝ) [DecidablePred (· ∈ B)] :
    (steadyCostMeasure c hPπ).real B =
      ∑ sa : S × A, if c sa.1 sa.2 ∈ B then policyStateActionOccupancy hPπ sa else 0 := by
  rw [Measure.real, steadyCostMeasure_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun sa _ ↦ ?_
    by_cases hmem : c sa.1 sa.2 ∈ B
    · split_ifs
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal (policyStateActionOccupancy_nonneg hπ hPπ sa)]
    · simp [hmem]
  · intro sa _
    by_cases hmem : c sa.1 sa.2 ∈ B <;> simp [hmem]

/-- Steady-state cumulative distribution function $F^\pi(w) = \mathbb{P}^\pi(c(X, A) \le w)$. -/
theorem steadyCostMeasure_real_Iic {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (w : ℝ) :
    (steadyCostMeasure c hPπ).real (Set.Iic w) =
      ∑ sa : S × A, if c sa.1 sa.2 ≤ w then policyStateActionOccupancy hPπ sa else 0 := by
  rw [steadyCostMeasure_real_eq_sum c hπ hPπ (Set.Iic w)]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  by_cases h : c sa.1 sa.2 ≤ w <;> simp [h]

/-- Steady-state strict lower tail probability $\mathbb{P}^\pi(c(X, A) < w)$. -/
theorem steadyCostMeasure_real_Iio {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (w : ℝ) :
    (steadyCostMeasure c hPπ).real (Set.Iio w) =
      ∑ sa : S × A, if c sa.1 sa.2 < w then policyStateActionOccupancy hPπ sa else 0 := by
  rw [steadyCostMeasure_real_eq_sum c hπ hPπ (Set.Iio w)]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  by_cases h : c sa.1 sa.2 < w <;> simp [h]

/-- Bridge expressing `steadyCostMeasure c hPπ` as the pushforward of a discrete measure on `S × A`
under `(s, a) ↦ c s a`. -/
lemma steadyCostMeasure_eq_map_discrete {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    let _ : MeasurableSpace (S × A) := ⊤
    steadyCostMeasure c hPπ =
      (Measure.sum fun sa : S × A ↦
        ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac sa).map
        (fun sa : S × A ↦ c sa.1 sa.2) := by
  dsimp only
  let _ : MeasurableSpace (S × A) := ⊤
  have _ : DiscreteMeasurableSpace (S × A) := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
  rw [steadyCostMeasure_def, Measure.map_sum hmeas.aemeasurable]
  congr 1; funext sa
  rw [Measure.map_smul, Measure.map_dirac' hmeas sa]
  exact hmeas.aemeasurable

end SteadyStateCost

/-! ### 3. Long-Run VaR, Long-Run CVaR, Pseudo-Cost, and Pseudo-CVaR -/

section PseudoCostDefs

/-- **Pseudo-cost function** $\tilde{c}(y, i, a) := y + \frac{1}{1 - \alpha} \max(c(i, a) - y,
0)$ parameterized by pseudo-VaR `y : ℝ` and level `α : ℝ`. -/
noncomputable def pseudoCost {S A : Type*} (c : S → A → ℝ) (α y : ℝ) (s : S) (a : A) : ℝ :=
  y + (1 - α)⁻¹ * max (c s a - y) 0

/-- Definitional equality for `Papers.arxiv_2210_08740.pseudoCost`. -/
lemma pseudoCost_def {S A : Type*} (c : S → A → ℝ) (α y : ℝ) :
    pseudoCost c α y = fun s a ↦ y + (1 - α)⁻¹ * max (c s a - y) 0 :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.pseudoCost`. -/
@[simp, grind =]
lemma pseudoCost_apply {S A : Type*} (c : S → A → ℝ) (α y : ℝ) (s : S) (a : A) :
    pseudoCost c α y s a = y + (1 - α)⁻¹ * max (c s a - y) 0 :=
  by rfl

end PseudoCostDefs

section LongRunCVaRDefs

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Long-run Value-at-Risk** $\mathrm{VaR}^\pi$ at confidence level $\alpha$
under stationary policy `π`: the $\alpha$-quantile of the steady-state cost law
`steadyCostMeasure c hPπ`. -/
noncomputable def longRunVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  valueAtRisk (steadyCostMeasure c hPπ) α

/-- Definitional equality for `Papers.arxiv_2210_08740.longRunVaR`. -/
lemma longRunVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    longRunVaR c α hPπ = valueAtRisk (steadyCostMeasure c hPπ) α :=
  by rfl

/-- **Long-run Conditional Value-at-Risk** $\mathrm{CVaR}^\pi$ at confidence
level $\alpha$ under stationary policy `π`: the expected shortfall of the steady-state cost law
`steadyCostMeasure c hPπ`. -/
noncomputable def longRunCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  expectedShortfall (steadyCostMeasure c hPπ) α

/-- Definitional equality for `Papers.arxiv_2210_08740.longRunCVaR`. -/
lemma longRunCVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    longRunCVaR c α hPπ = expectedShortfall (steadyCostMeasure c hPπ) α :=
  by rfl

/-- **Long-run pseudo-CVaR** $\widetilde{\mathrm{CVaR}}^\pi(y) := \sum_{i, a} \pi^\pi(i, a)\,
\tilde{c}(y, i, a)$ under stationary policy `π` at pseudo-VaR `y`. -/
noncomputable def pseudoCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : ℝ :=
  ∑ sa : S × A, policyStateActionOccupancy hPπ sa * pseudoCost c α y sa.1 sa.2

/-- Definitional equality for `Papers.arxiv_2210_08740.pseudoCVaR`. -/
lemma pseudoCVaR_def {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    pseudoCVaR c α hPπ =
      fun y ↦ ∑ sa : S × A, policyStateActionOccupancy hPπ sa * pseudoCost c α y sa.1 sa.2 :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.pseudoCVaR`. -/
@[simp, grind =]
lemma pseudoCVaR_apply {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    pseudoCVaR c α hPπ y =
      ∑ sa : S × A, policyStateActionOccupancy hPπ sa * pseudoCost c α y sa.1 sa.2 :=
  by rfl

/-- `pseudoCVaR c α hPπ y` equals the Rockafellar–Uryasev excess-loss functional
`rockafellarUryasevObj (steadyCostMeasure c hPπ) α y`. -/
theorem pseudoCVaR_eq_rockafellarUryasevObj {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    pseudoCVaR c α hPπ y = rockafellarUryasevObj (steadyCostMeasure c hPπ) α y := by
  rw [pseudoCVaR_apply, rockafellarUryasevObj_apply,
    integral_steadyCostMeasure c hπ hPπ (fun x ↦ max (x - y) 0)]
  have hsum :
      ∑ sa : S × A, policyStateActionOccupancy hPπ sa *
          (y + (1 - α)⁻¹ * max (c sa.1 sa.2 - y) 0) =
      (∑ sa : S × A, policyStateActionOccupancy hPπ sa) * y +
        (1 - α)⁻¹ *
          ∑ sa : S × A, policyStateActionOccupancy hPπ sa * max (c sa.1 sa.2 - y) 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun sa _ ↦ by ring
  simpa only [pseudoCost_apply, sum_policyStateActionOccupancy hπ hPπ, one_mul] using hsum

/-- `pseudoCVaR c α hPπ y` equals the standard long-run average cost `policyAverageCost` of the
MDP with modified cost function `pseudoCost c α y`. -/
theorem pseudoCVaR_eq_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    pseudoCVaR c α hPπ y = policyAverageCost (pseudoCost c α y) hPπ := by
  rw [pseudoCVaR_apply, Fintype.sum_prod_type, policyAverageCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [policyStateActionOccupancy_apply, mdpPolicyCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Evaluation of long-run CVaR at long-run VaR**:
$\mathrm{CVaR}^\pi = \widetilde{\mathrm{CVaR}}^\pi(\mathrm{VaR}^\pi)$ for $\alpha \in (0, 1)$. -/
theorem longRunCVaR_eq_pseudoCVaR_longRunVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    longRunCVaR c α hPπ = pseudoCVaR c α hPπ (longRunVaR c α hPπ) := by
  let _ := isProbabilityMeasure_steadyCostMeasure c hπ hPπ
  rw [pseudoCVaR_eq_rockafellarUryasevObj c α hπ hPπ, longRunVaR_def, longRunCVaR_def]
  exact (rockafellarUryasevObj_valueAtRisk (integrable_steadyCostMeasure c hPπ id) hα).symm

end LongRunCVaRDefs

/-! ### 4. Time-Marginal Cost Distributions and Cesàro Convergence -/

section TimeMarginalConvergence

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- State-action distribution at time step `t : ℕ` starting from initial state distribution `ν`
under stationary policy `π`: `(ν ᵥ* (P^π)^t) i * π i a`. -/
noncomputable def timeMarginalStateAction (P : S → A → S → ℝ) (ν : S → ℝ) (π : Matrix S A ℝ)
    (t : ℕ) (sa : S × A) : ℝ :=
  (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) sa.1 * π sa.1 sa.2

/-- Definitional equality for `Papers.arxiv_2210_08740.timeMarginalStateAction`. -/
lemma timeMarginalStateAction_def (P : S → A → S → ℝ) (ν : S → ℝ) (π : Matrix S A ℝ) (t : ℕ) :
    timeMarginalStateAction P ν π t =
      fun sa ↦ (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) sa.1 * π sa.1 sa.2 :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.timeMarginalStateAction`. -/
@[simp, grind =]
lemma timeMarginalStateAction_apply (P : S → A → S → ℝ) (ν : S → ℝ) (π : Matrix S A ℝ)
    (t : ℕ) (s : S) (a : A) :
    timeMarginalStateAction P ν π t (s, a) =
      (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) s * π s a :=
  by rfl

/-- Time-`t` instantaneous cost distribution on `ℝ` starting from initial distribution `ν` under
stationary policy `π`. -/
noncomputable def timeMarginalCostMeasure (P : S → A → S → ℝ) (c : S → A → ℝ)
    (ν : S → ℝ) (π : Matrix S A ℝ) (t : ℕ) : Measure ℝ :=
  Measure.sum fun sa : S × A ↦
    ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac (c sa.1 sa.2)

/-- Definitional equality for `Papers.arxiv_2210_08740.timeMarginalCostMeasure`. -/
lemma timeMarginalCostMeasure_def (P : S → A → S → ℝ) (c : S → A → ℝ)
    (ν : S → ℝ) (π : Matrix S A ℝ) (t : ℕ) :
    timeMarginalCostMeasure P c ν π t =
      Measure.sum fun sa : S × A ↦
        ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac (c sa.1 sa.2) :=
  by rfl

private lemma isStochasticMatrix_pow {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (t : ℕ) :
    IsStochasticMatrix (M ^ t) := by
  induction t with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hM

private lemma timeMarginalStateAction_nonneg {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (t : ℕ) (sa : S × A) : 0 ≤ timeMarginalStateAction P ν π t sa := by
  have hpow := isStochasticMatrix_pow (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ) t
  refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.nonneg i) (hpow.nonneg i sa.1))
    (hπ.nonneg sa.1 sa.2)

private lemma sum_timeMarginalStateAction_eq_one {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    ∑ sa : S × A, timeMarginalStateAction P ν π t sa = 1 := by
  have hpow := isStochasticMatrix_pow (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ) t
  rw [Fintype.sum_prod_type]
  simp_rw [timeMarginalStateAction, ← Finset.mul_sum, hπ.row_sum, mul_one, Matrix.vecMul,
    dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hpow.row_sum, mul_one]
  exact hν.sum_eq_one

/-- Each time-`t` cost measure `timeMarginalCostMeasure P c ν π t` is a probability measure. -/
theorem isProbabilityMeasure_timeMarginalCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ)
    (hP : IsMDPTransitionKernel P) {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    IsProbabilityMeasure (timeMarginalCostMeasure P c ν π t) := by
  refine ⟨?_⟩
  rw [timeMarginalCostMeasure_def, Measure.sum_apply_of_countable, tsum_fintype]
  have hterm (sa : S × A) :
      (ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac (c sa.1 sa.2))
        Set.univ = ENNReal.ofReal (timeMarginalStateAction P ν π t sa) := by
    rw [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ timeMarginalStateAction_nonneg hP hν hπ t sa),
    sum_timeMarginalStateAction_eq_one hP hν hπ t, ENNReal.ofReal_one]

private lemma integral_timeMarginalCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ)
    (hP : IsMDPTransitionKernel P) {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(timeMarginalCostMeasure P c ν π t) =
      ∑ sa : S × A, timeMarginalStateAction P ν π t sa * f (c sa.1 sa.2) := by
  rw [timeMarginalCostMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    tsum_fintype]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [ENNReal.toReal_ofReal (timeMarginalStateAction_nonneg hP hν hπ t sa), smul_eq_mul]

private lemma integrable_id_timeMarginalCostMeasure {P : S → A → S → ℝ} (c : S → A → ℝ)
    (ν : S → ℝ) (π : Matrix S A ℝ) (t : ℕ) :
    Integrable id (timeMarginalCostMeasure P c ν π t) := by
  rw [timeMarginalCostMeasure_def]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) Summable.of_finite

/-- Under an ergodic MDP (`IsErgodicMDP P`), for every stationary policy `π` and every initial
state distribution `ν`, the time-`t` state marginal `(ν ᵥ* (P^π)^t) s` converges to the stationary
distribution `policyStationary`. -/
theorem tendsto_timeMarginalState_ergodic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) {ν : S → ℝ} (hν : IsProbDist ν) (s : S) :
    Tendsto (fun t : ℕ ↦ (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) s)
      atTop (𝓝 (policyStationary (hE.isUnichainMDP.isUnichain_stochastic hπ) s)) :=
  (hE.isUnichainMDP.isUnichain_stochastic hπ).tendsto_vecMul_pow_of_isAperiodic
    (hE.isAperiodic_stochastic hπ) hν s

/-- Under an aperiodic unichain policy `π`, the time-`t` state-action probabilities converge to
`policyStateActionOccupancy hPπ` as `t → ∞`. -/
theorem tendsto_timeMarginalStateAction {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic)
    {ν : S → ℝ} (hν : IsProbDist ν) (sa : S × A) :
    Tendsto (fun t : ℕ ↦ timeMarginalStateAction P ν π t sa)
      atTop (𝓝 (policyStateActionOccupancy hPπ sa)) :=
  (hPπ.tendsto_vecMul_pow_of_isAperiodic hAp hν sa.1).mul (tendsto_const_nhds (x := π sa.1 sa.2))

/-- **Asymptotic convergence of time-marginal CVaR**: under an aperiodic
unichain policy `π` and confidence level `α ∈ (0, 1)`, the time-`t` instantaneous cost CVaR
converges to `longRunCVaR c α hPπ` as `t → ∞`. -/
theorem tendsto_timeMarginalCVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    (hP : IsMDPTransitionKernel P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦ expectedShortfall (timeMarginalCostMeasure P c ν π t) α)
      atTop (𝓝 (longRunCVaR c α hPπ)) := by
  have h_upper : ∀ t : ℕ, expectedShortfall (timeMarginalCostMeasure P c ν π t) α ≤
      rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α (longRunVaR c α hPπ) :=
    fun t ↦ by
      let _ := isProbabilityMeasure_timeMarginalCostMeasure c hP hν hπ t
      exact expectedShortfall_le_rockafellarUryasevObj
        (integrable_id_timeMarginalCostMeasure c ν π t) hα _
  have h_upper_lim : Tendsto
      (fun t : ℕ ↦ rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α
        (longRunVaR c α hPπ))
      atTop (𝓝 (longRunCVaR c α hPπ)) := by
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ, pseudoCVaR_apply]
    have hrew (t : ℕ) :
        rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α (longRunVaR c α hPπ) =
          ∑ sa : S × A, timeMarginalStateAction P ν π t sa *
            pseudoCost c α (longRunVaR c α hPπ) sa.1 sa.2 := by
      rw [rockafellarUryasevObj_apply,
        integral_timeMarginalCostMeasure c hP hν hπ t (fun x ↦ max (x - longRunVaR c α hPπ) 0)]
      have hs :
          ∑ sa : S × A, timeMarginalStateAction P ν π t sa *
              (longRunVaR c α hPπ + (1 - α)⁻¹ * max (c sa.1 sa.2 - longRunVaR c α hPπ) 0) =
            (∑ sa : S × A, timeMarginalStateAction P ν π t sa) * longRunVaR c α hPπ +
              (1 - α)⁻¹ * ∑ sa : S × A, timeMarginalStateAction P ν π t sa *
                max (c sa.1 sa.2 - longRunVaR c α hPπ) 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun sa _ ↦ by ring
      rw [sum_timeMarginalStateAction_eq_one hP hν hπ t, one_mul] at hs
      simpa only [pseudoCost_apply] using hs.symm
    simp_rw [hrew]
    exact tendsto_finsetSum Finset.univ fun sa _ ↦
      (tendsto_timeMarginalStateAction hPπ hAp hν sa).mul (tendsto_const_nhds)
  let costFinset : Finset ℝ := Finset.univ.image (fun sa : S × A ↦ c sa.1 sa.2)
  have h_lower_finite : ∀ t : ℕ, ∃ y ∈ costFinset,
      rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α y ≤
        expectedShortfall (timeMarginalCostMeasure P c ν π t) α := fun t ↦ by
    let _ : MeasurableSpace (S × A) := ⊤
    have _ : DiscreteMeasurableSpace (S × A) := ⟨fun _ ↦ trivial⟩
    have _ := isProbabilityMeasure_timeMarginalCostMeasure c hP hν hπ t
    have hmap : timeMarginalCostMeasure P c ν π t =
        (Measure.sum fun sa : S × A ↦
          ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac sa).map
          (fun sa : S × A ↦ c sa.1 sa.2) := by
      have hmeas : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
      rw [timeMarginalCostMeasure_def,
        Measure.map_sum (m := fun sa : S × A ↦
          ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac sa)
          hmeas.aemeasurable]
      congr 1; funext sa
      rw [Measure.map_smul, Measure.map_dirac' hmeas sa]
      exact hmeas.aemeasurable
    have hae : ∀ᵐ x ∂(timeMarginalCostMeasure P c ν π t), x ∈ costFinset := by
      rw [hmap, ae_iff]
      have hset : {a : ℝ | a ∉ costFinset} = (costFinset : Set ℝ)ᶜ := rfl
      rw [hset, Measure.map_apply (measurable_of_finite _) (Finset.measurableSet _).compl]
      have hemp :
          (fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' (costFinset : Set ℝ)ᶜ = ∅ := by
        ext sa; simp [costFinset]
      rw [hemp, measure_empty]
    refine ⟨valueAtRisk (timeMarginalCostMeasure P c ν π t) α, ?_, ?_⟩
    · rw [valueAtRisk_apply]
      exact Measure.quantile_mem_finset _ hae hα
    · exact (rockafellarUryasevObj_valueAtRisk
        (integrable_id_timeMarginalCostMeasure c ν π t) hα).le
  have h_each_lim (y : ℝ) : Tendsto
      (fun t : ℕ ↦ rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α y)
      atTop (𝓝 (pseudoCVaR c α hPπ y)) := by
    rw [pseudoCVaR_apply]
    have hrew (t : ℕ) :
        rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α y =
          ∑ sa : S × A, timeMarginalStateAction P ν π t sa * pseudoCost c α y sa.1 sa.2 := by
      rw [rockafellarUryasevObj_apply,
        integral_timeMarginalCostMeasure c hP hν hπ t (fun x ↦ max (x - y) 0)]
      have hs :
          ∑ sa : S × A, timeMarginalStateAction P ν π t sa *
              (y + (1 - α)⁻¹ * max (c sa.1 sa.2 - y) 0) =
            (∑ sa : S × A, timeMarginalStateAction P ν π t sa) * y +
              (1 - α)⁻¹ * ∑ sa : S × A, timeMarginalStateAction P ν π t sa *
                max (c sa.1 sa.2 - y) 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun sa _ ↦ by ring
      rw [sum_timeMarginalStateAction_eq_one hP hν hπ t, one_mul] at hs
      simpa only [pseudoCost_apply] using hs.symm
    simp_rw [hrew]
    exact tendsto_finsetSum Finset.univ fun sa _ ↦
      (tendsto_timeMarginalStateAction hPπ hAp hν sa).mul (tendsto_const_nhds)
  have h_each_ge (y : ℝ) : longRunCVaR c α hPπ ≤ pseudoCVaR c α hPπ y := by
    let _ := isProbabilityMeasure_steadyCostMeasure c hπ hPπ
    rw [longRunCVaR_def, pseudoCVaR_eq_rockafellarUryasevObj c α hπ hPπ y]
    exact expectedShortfall_le_rockafellarUryasevObj (integrable_steadyCostMeasure c hPπ id) hα y
  rw [Metric.tendsto_atTop] at h_upper_lim ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h_upper_lim ε hε
  have hex_N : ∀ y ∈ costFinset, ∃ Ny : ℕ, ∀ t ≥ Ny,
      pseudoCVaR c α hPπ y - ε <
        rockafellarUryasevObj (timeMarginalCostMeasure P c ν π t) α y := fun y _ ↦ by
    obtain ⟨Ny, hNy⟩ := Metric.tendsto_atTop.mp (h_each_lim y) ε hε
    refine ⟨Ny, fun t ht ↦ ?_⟩
    have hdist := Real.dist_eq _ _ ▸ hNy t ht
    linarith [(abs_lt.mp hdist).1]
  choose Ny hNy using hex_N
  refine ⟨max N₀ (costFinset.sup fun y ↦ if hy : y ∈ costFinset then Ny y hy else 0), fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨y, hy, hle⟩ := h_lower_finite t
    have hty : Ny y hy ≤ t := by
      have hsup :
          Ny y hy ≤ costFinset.sup (fun z ↦ if hz : z ∈ costFinset then Ny z hz else 0) := by
        have := Finset.le_sup (f := fun z ↦ if hz : z ∈ costFinset then Ny z hz else 0) hy
        simpa [hy] using this
      exact (le_max_right _ _).trans ht |>.trans' hsup
    linarith [h_each_ge y, hNy y hy t hty, hle]
  · have hdist0 := Real.dist_eq _ _ ▸ hN₀ t ((le_max_left _ _).trans ht)
    linarith [h_upper t, (abs_lt.mp hdist0).2]

private lemma tendsto_cesaro_real {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, u t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  let B : ℝ := ∑ t ∈ Finset.range N, |u t - L|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max (N + 1) M, fun T hT ↦ ?_⟩
  have hTN : N < T := lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans hT)
  have hTM : M ≤ T := (le_max_right _ _).trans hT
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le N) hTN)
  have hsplit : (∑ t ∈ Finset.range T, u t) - (T : ℝ) * L =
      (∑ t ∈ Finset.range N, (u t - L)) + ∑ t ∈ Finset.Ico N T, (u t - L) := by
    rw [← Finset.sum_range_add_sum_Ico u hTN.le, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hTN.le]
    ring
  have hhead : |∑ t ∈ Finset.range N, (u t - L)| ≤ B :=
    Finset.abs_sum_le_sum_abs _ _
  have htail : |∑ t ∈ Finset.Ico N T, (u t - L)| ≤ ((T - N : ℕ) : ℝ) * (ε / 2) := by
    calc
      |∑ t ∈ Finset.Ico N T, (u t - L)|
        ≤ ∑ t ∈ Finset.Ico N T, |u t - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.Ico N T, (ε / 2) := Finset.sum_le_sum fun t ht ↦
          (Real.dist_eq _ _ ▸ hN t (Finset.mem_Ico.mp ht).1).le
      _ = ((T - N : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have htail_le : ((T - N : ℕ) : ℝ) * (ε / 2) ≤ (T : ℝ) * (ε / 2) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T N)) (half_pos hε).le
  have hB_lt : B < (T : ℝ) * (ε / 2) := by
    have hM_lt : 2 * B / ε < (T : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hTM)
    rw [div_lt_iff₀ hε] at hM_lt
    linarith
  rw [Real.dist_eq]
  have hrew : (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, u t) - L =
      (1 / (T : ℝ)) * ((∑ t ∈ Finset.range T, u t) - (T : ℝ) * L) := by
    field_simp [hTpos.ne']
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hTpos), hsplit]
  have habs_le : |(∑ t ∈ Finset.range N, (u t - L)) + ∑ t ∈ Finset.Ico N T, (u t - L)| <
      (T : ℝ) * ε := by
    linarith [abs_add_le (∑ t ∈ Finset.range N, (u t - L)) (∑ t ∈ Finset.Ico N T, (u t - L))]
  calc
    (1 / (T : ℝ)) * |(∑ t ∈ Finset.range N, (u t - L)) + ∑ t ∈ Finset.Ico N T, (u t - L)|
      < (1 / (T : ℝ)) * ((T : ℝ) * ε) :=
        mul_lt_mul_of_pos_left habs_le (one_div_pos.mpr hTpos)
    _ = ε := by field_simp [hTpos.ne']

/-- **Cesàro ergodicity of long-run CVaR**: under an aperiodic unichain
policy `π`, the Cesàro time-average $\frac{1}{T} \sum_{t=0}^{T-1} \mathrm{CVaR}(C_t^\pi)$
converges to `longRunCVaR c α hPπ` as `T → ∞`. -/
theorem tendsto_cesaro_timeMarginalCVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    (hP : IsMDPTransitionKernel P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, expectedShortfall (timeMarginalCostMeasure P c ν π t) α)
      atTop (𝓝 (longRunCVaR c α hPπ)) :=
  tendsto_cesaro_real (tendsto_timeMarginalCVaR c hP hα hπ hPπ hAp hν)

/-- **Eventual equality of time-marginal VaR**: under an aperiodic unichain
policy `π` and confidence level `α ∈ (0, 1)` satisfying the quantile-continuity condition
$F^\pi(\mathrm{VaR}^\pi) > \alpha$, the time-`t` instantaneous cost Value-at-Risk equals
`longRunVaR c α hPπ` for all sufficiently large `t`. -/
theorem eventually_timeMarginalVaR_eq {P : S → A → S → ℝ} (c : S → A → ℝ)
    (hP : IsMDPTransitionKernel P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν)
    (hcdf_gt : α < (steadyCostMeasure c hPπ).real (Set.Iic (longRunVaR c α hPπ))) :
    ∀ᶠ t : ℕ in atTop,
      valueAtRisk (timeMarginalCostMeasure P c ν π t) α = longRunVaR c α hPπ := by
  classical
  let y₀ : ℝ := longRunVaR c α hPπ
  let _ : MeasurableSpace (S × A) := ⊤
  have _ : DiscreteMeasurableSpace (S × A) := ⟨fun _ ↦ trivial⟩
  have hIio_lt : (steadyCostMeasure c hPπ).real (Set.Iio y₀) < α := by
    let μSA : Measure (S × A) := Measure.sum fun sa : S × A ↦
      ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac sa
    have hμSA : IsProbabilityMeasure μSA := by
      refine ⟨?_⟩
      rw [Measure.sum_apply_of_countable, tsum_fintype]
      have hterm (sa : S × A) :
          (ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac sa) Set.univ =
            ENNReal.ofReal (policyStateActionOccupancy hPπ sa) := by
        rw [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ policyStateActionOccupancy_nonneg hπ hPπ sa),
        sum_policyStateActionOccupancy hπ hPπ, ENNReal.ofReal_one]
    have hmap : steadyCostMeasure c hPπ = μSA.map (fun sa : S × A ↦ c sa.1 sa.2) :=
      steadyCostMeasure_eq_map_discrete c hPπ
    have hq : (μSA.map (fun sa : S × A ↦ c sa.1 sa.2)).quantile α = y₀ := by
      dsimp only [y₀]
      rw [← hmap, longRunVaR_def, valueAtRisk_apply]
    have hiff := (Measure.quantile_map_finite_eq_iff μSA (fun sa : S × A ↦ c sa.1 sa.2) hα).mp hq
    have hreal : (steadyCostMeasure c hPπ).real (Set.Iio y₀) =
        μSA.real ((fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' Set.Iio y₀) := by
      rw [hmap, Measure.real, Measure.real,
        Measure.map_apply (measurable_of_finite _) measurableSet_Iio]
    rw [hreal]
    exact hiff.1
  let F_Iic : ℕ → ℝ := fun t ↦
    ∑ sa : S × A, if c sa.1 sa.2 ≤ y₀ then timeMarginalStateAction P ν π t sa else 0
  let F_Iio : ℕ → ℝ := fun t ↦
    ∑ sa : S × A, if c sa.1 sa.2 < y₀ then timeMarginalStateAction P ν π t sa else 0
  have hlim_Iic : Tendsto F_Iic atTop (𝓝 ((steadyCostMeasure c hPπ).real (Set.Iic y₀))) := by
    rw [steadyCostMeasure_real_Iic c hπ hPπ y₀]
    refine tendsto_finsetSum Finset.univ fun sa _ ↦ ?_
    by_cases hle : c sa.1 sa.2 ≤ y₀
    · simp only [hle, ↓reduceIte]
      exact tendsto_timeMarginalStateAction hPπ hAp hν sa
    · simp only [hle, ↓reduceIte]
      exact tendsto_const_nhds
  have hlim_Iio : Tendsto F_Iio atTop (𝓝 ((steadyCostMeasure c hPπ).real (Set.Iio y₀))) := by
    rw [steadyCostMeasure_real_Iio c hπ hPπ y₀]
    refine tendsto_finsetSum Finset.univ fun sa _ ↦ ?_
    by_cases hlt : c sa.1 sa.2 < y₀
    · simp only [hlt, ↓reduceIte]
      exact tendsto_timeMarginalStateAction hPπ hAp hν sa
    · simp only [hlt, ↓reduceIte]
      exact tendsto_const_nhds
  have hev_gt : ∀ᶠ t : ℕ in atTop, α < F_Iic t := hlim_Iic.eventually (eventually_gt_nhds hcdf_gt)
  have hev_lt : ∀ᶠ t : ℕ in atTop, F_Iio t < α := hlim_Iio.eventually (eventually_lt_nhds hIio_lt)
  filter_upwards [hev_gt, hev_lt] with t hgt hlt
  let μSA_t : Measure (S × A) := Measure.sum fun sa : S × A ↦
    ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac sa
  have hμSA_t : IsProbabilityMeasure μSA_t := by
    refine ⟨?_⟩
    rw [Measure.sum_apply_of_countable, tsum_fintype]
    have hterm (sa : S × A) :
        (ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac sa) Set.univ =
          ENNReal.ofReal (timeMarginalStateAction P ν π t sa) := by
      rw [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ timeMarginalStateAction_nonneg hP hν hπ t sa),
      sum_timeMarginalStateAction_eq_one hP hν hπ t, ENNReal.ofReal_one]
  have hmap_t : timeMarginalCostMeasure P c ν π t = μSA_t.map (fun sa : S × A ↦ c sa.1 sa.2) := by
    have hmeas : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
    rw [timeMarginalCostMeasure_def,
      Measure.map_sum (m := fun sa : S × A ↦
        ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac sa)
        hmeas.aemeasurable]
    congr 1; funext sa
    rw [Measure.map_smul, Measure.map_dirac' hmeas sa]
    exact hmeas.aemeasurable
  rw [valueAtRisk_apply, hmap_t,
    Measure.quantile_map_finite_eq_iff μSA_t (fun sa : S × A ↦ c sa.1 sa.2) hα]
  have hreal_Iio : μSA_t.real ((fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' Set.Iio y₀) = F_Iio t := by
    rw [Measure.real, Measure.sum_apply_of_countable, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun sa _ ↦ ?_
      rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases hmem : c sa.1 sa.2 < y₀
      · simp [hmem, ENNReal.toReal_ofReal (timeMarginalStateAction_nonneg hP hν hπ t sa)]
      · simp [hmem]
    · intro sa _
      rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases hmem : c sa.1 sa.2 < y₀ <;> simp [hmem]
  have hreal_Iic : μSA_t.real ((fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' Set.Iic y₀) = F_Iic t := by
    rw [Measure.real, Measure.sum_apply_of_countable, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun sa _ ↦ ?_
      rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases hmem : c sa.1 sa.2 ≤ y₀
      · simp [hmem, ENNReal.toReal_ofReal (timeMarginalStateAction_nonneg hP hν hπ t sa)]
      · simp [hmem]
    · intro sa _
      rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases hmem : c sa.1 sa.2 ≤ y₀ <;> simp [hmem]
  rw [hreal_Iio, hreal_Iic]
  exact ⟨hlt, hgt.le⟩

/-- **Asymptotic convergence of time-marginal VaR**: under an aperiodic
unichain policy `π`, confidence level `α ∈ (0, 1)`, and the quantile-continuity condition
$F^\pi(\mathrm{VaR}^\pi) > \alpha$, the time-`t` instantaneous cost Value-at-Risk converges to
`longRunVaR c α hPπ` as `t → ∞`. -/
theorem tendsto_timeMarginalVaR {P : S → A → S → ℝ} (c : S → A → ℝ)
    (hP : IsMDPTransitionKernel P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν)
    (hcdf_gt : α < (steadyCostMeasure c hPπ).real (Set.Iic (longRunVaR c α hPπ))) :
    Tendsto (fun t : ℕ ↦ valueAtRisk (timeMarginalCostMeasure P c ν π t) α)
      atTop (𝓝 (longRunVaR c α hPπ)) :=
  tendsto_const_nhds.congr'
    (Filter.EventuallyEq.symm (eventually_timeMarginalVaR_eq c hP hα hπ hPπ hAp hν hcdf_gt))

/-- Bridge expressing `timeMarginalCostMeasure P c ν π t` as the pushforward of a discrete measure
on `S × A` under `(s, a) ↦ c s a`. -/
lemma timeMarginalCostMeasure_eq_map_discrete {P : S → A → S → ℝ} (c : S → A → ℝ)
    (ν : S → ℝ) (π : Matrix S A ℝ) (t : ℕ) :
    let _ : MeasurableSpace (S × A) := ⊤
    timeMarginalCostMeasure P c ν π t =
      (Measure.sum fun sa : S × A ↦
        ENNReal.ofReal (timeMarginalStateAction P ν π t sa) • Measure.dirac sa).map
        (fun sa : S × A ↦ c sa.1 sa.2) := by
  dsimp only
  let _ : MeasurableSpace (S × A) := ⊤
  have _ : DiscreteMeasurableSpace (S × A) := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
  rw [timeMarginalCostMeasure_def, Measure.map_sum hmeas.aemeasurable]
  congr 1; funext sa
  rw [Measure.map_smul, Measure.map_dirac' hmeas sa]
  exact hmeas.aemeasurable

/-- **Cesàro ergodicity of long-run pseudo-CVaR**: for any initial distribution
`ν` and unichain policy `π`, the Cesàro time-average of the expected instantaneous pseudo-cost
converges to `pseudoCVaR c α hPπ y` as `T → ∞`. -/
theorem tendsto_cesaro_pseudoCost_eq_pseudoCVaR {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    {ν : S → ℝ} (hν : IsProbDist ν) (y : ℝ) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∑ sa : S × A,
          timeMarginalStateAction P ν π t sa * pseudoCost c α y sa.1 sa.2)
      atTop (𝓝 (pseudoCVaR c α hPπ y)) := by
  have hterm (t : ℕ) :
      ∑ sa : S × A, timeMarginalStateAction P ν π t sa * pseudoCost c α y sa.1 sa.2 =
        (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) ⬝ᵥ mdpPolicyCost (pseudoCost c α y) π := by
    rw [Fintype.sum_prod_type, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [timeMarginalStateAction, mdpPolicyCost_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hterm]
  have hlim := hPπ.tendsto_cesaro_vecMul_pow_dotProduct ν (mdpPolicyCost (pseudoCost c α y) π)
  have hval : (∑ i : S, ν i) * (hPπ.stationary ⬝ᵥ mdpPolicyCost (pseudoCost c α y) π) =
      pseudoCVaR c α hPπ y := by
    rw [hν.sum_eq_one, one_mul, ← policyStationary_def hPπ,
      ← policyAverageCost_eq_dotProduct (pseudoCost c α y) hPπ,
      ← pseudoCVaR_eq_policyAverageCost c α hPπ y]
  rwa [hval] at hlim

end TimeMarginalConvergence

end Papers.arxiv_2210_08740
