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
# Local Optimality in Mixed Policy Space and CVaR Policy Iteration

Formalizes the local optimality and policy-iteration portions of Sections 3 and 4 of Li Xia and
Peter W. Glynn, *"Risk-Sensitive Markov Decision Processes with Long-Run CVaR Criterion"*
(`arXiv:2210.08740v1`):

- Local optimality in the mixed policy space (Definition 1, `CVaR_MDP_v16.tex:732-737`,
  Remark 3): uniform quantifier definition (`IsLocalOptimalCVaR`), equivalence with per-direction
  local optimality (`isLocalOptimalCVaR_iff_forall_exists`), sufficiency of Bellman local optimality
  under the quantile-continuity condition $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$
  (`isLocalOptimalCVaR_of_bellmanLocalOptimality`), unconditional necessity of Bellman local
  optimality for ergodic MDPs (`isBellmanLocalOptimalCVaR_of_isLocalOptimalCVaR`), equivalence
  under $F^d(\mathrm{VaR}^d) > \alpha$ (`isLocalOptimalCVaR_iff_bellmanLocalOptimality_of_cdf_gt`),
  and unconditional active-minimizer characterization
  (`isLocalOptimalCVaR_iff_forall_active_bellman`).
- Policy-iteration Algorithm 1 and finite convergence: one-step improvement `cvarPolicyIterStep`
  (preserving $d(i)$ on ties to
  prevent oscillations), strict monotone descent (`longRunCVaR_cvarPolicyIterStep_lt`), finite
  termination at a Bellman local optimality fixed point (`exists_cvarPolicyIter_fixedPoint`,
  `exists_first_cvarPolicyIter_fixedPoint`), and local optimality under
  $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$ (`exists_cvarPolicyIter_fixedPoint_and_localOptimal`,
  `cvarPolicyIter_converges_localOptimal`).

## Main declarations

- `Papers.arxiv_2210_08740.IsLocalOptimalCVaR`,
  `Papers.arxiv_2210_08740.isLocalOptimalCVaR_iff_forall_exists`: local optimality in the mixed
  policy space and equivalence with directional local optimality.
- `Papers.arxiv_2210_08740.isLocalOptimalCVaR_of_bellmanLocalOptimality`,
  `Papers.arxiv_2210_08740.isBellmanLocalOptimalCVaR_of_isLocalOptimalCVaR`,
  `Papers.arxiv_2210_08740.isLocalOptimalCVaR_iff_bellmanLocalOptimality_of_cdf_gt`,
  `Papers.arxiv_2210_08740.isLocalOptimalCVaR_iff_forall_active_bellman`: sufficiency under
  $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$, unconditional Remark 3 necessity
  for ergodic MDPs, equivalence under $F^d(\mathrm{VaR}^d) > \alpha$, and unconditional
  active-minimizer characterization.
- `Papers.arxiv_2210_08740.cvarPolicyIterStep`,
  `Papers.arxiv_2210_08740.cvarPolicyIterStep_def`,
  `Papers.arxiv_2210_08740.cvarPolicyIter`,
  `Papers.arxiv_2210_08740.exists_cvarPolicyIter_fixedPoint`,
  `Papers.arxiv_2210_08740.exists_first_cvarPolicyIter_fixedPoint`,
  `Papers.arxiv_2210_08740.exists_cvarPolicyIter_fixedPoint_and_localOptimal`,
  `cvarPolicyIter_converges_localOptimal`: Algorithm 1 and finite convergence theorems.

## Source correspondence

- Definition 1 (`CVaR_MDP_v16.tex:732-737`): `IsLocalOptimalCVaR`,
  `isLocalOptimalCVaR_iff_forall_exists`.
- Theorem 4 (`CVaR_MDP_v16.tex:741-745`), Remark 3 (`CVaR_MDP_v16.tex:782-785`):
  `isLocalOptimalCVaR_of_bellmanLocalOptimality`,
  `isBellmanLocalOptimalCVaR_of_isLocalOptimalCVaR`,
  `isLocalOptimalCVaR_iff_bellmanLocalOptimality_of_cdf_gt`,
  `isLocalOptimalCVaR_iff_forall_active_bellman`.
- Algorithm 1 (`CVaR_MDP_v16.tex:797-828`), Theorem 5 (`CVaR_MDP_v16.tex:848-851`):
  `cvarPolicyIterStep`, `cvarPolicyIterStep_def`, `cvarPolicyIter`,
  `exists_cvarPolicyIter_fixedPoint`, `exists_first_cvarPolicyIter_fixedPoint`,
  `exists_cvarPolicyIter_fixedPoint_and_localOptimal`, `cvarPolicyIter_converges_localOptimal`.

## Formalization notes

In Theorem 4 (`CVaR_MDP_v16.tex:741-779`) and Theorem 5 (`CVaR_MDP_v16.tex:848-878`), the paper
assumes that $\mathrm{VaR}^{d^{\delta, d'}}$ varies continuously at $\delta = 0$ and that
$\mathbb{P}^\delta(C \ge \mathrm{VaR}^\delta) = 1 - \alpha$. For discrete cost distributions where
the stationary CDF hits $\alpha$ with equality at $\mathrm{VaR}^d$ ($F^d(\mathrm{VaR}^d) = \alpha$),
$\mathrm{VaR}^{d^{\delta, d'}}$ can jump discontinuously at $\delta = 0^+$, allowing a
Bellman-stationary policy (including a fixed point of Algorithm 1) to fail local optimality
(`counterexample_lemma4_and_theorem5`, `counterexample_theorem6`, and
`counterexample_theorem6_strict_step` in `Witnesses.lean`). Under
$F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$, Theorem 4, Remark 3, and Theorem 5 hold verbatim;
unconditionally, Remark 3 necessity holds for ergodic MDPs, `IsLocalOptimalCVaR` holds iff
Bellman local optimality holds at every active minimizer in `costRange c`, and Algorithm 1
terminates finitely at a Bellman fixed point.
-/

public section

namespace Papers.arxiv_2210_08740

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Local Optimality in Mixed Policy Space -/

section LocalOptimality

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Local optimality in the mixed policy space**: a deterministic policy
`d : S → A` is locally optimal for long-run $\mathrm{CVaR}$ if there exists $\epsilon > 0$ such
that $\mathrm{CVaR}^{d^{\delta, d'}} \ge \mathrm{CVaR}^d$ for all $d' : S \to A$ and
$\delta \in [0, \epsilon]$. -/
def IsLocalOptimalCVaR {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (α : ℝ) (d : S → A) : Prop :=
  ∃ ε > 0, ∀ (d' : S → A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
    longRunCVaR c α (hU.isUnichain_deterministic d) ≤
      longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))

/-- Definitional equality for `Papers.arxiv_2210_08740.IsLocalOptimalCVaR`. -/
lemma isLocalOptimalCVaR_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (α : ℝ) (d : S → A) :
    IsLocalOptimalCVaR hU c α d =
      (∃ ε > 0, ∀ (d' : S → A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
        longRunCVaR c α (hU.isUnichain_deterministic d) ≤
          longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))) :=
  by rfl

/-- Equivalence between uniform local optimality (`IsLocalOptimalCVaR`)
and directional local optimality along each deterministic direction $d' : S \to A$, using finiteness
of $S \to A$. -/
theorem isLocalOptimalCVaR_iff_forall_exists {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α : ℝ) (d : S → A) :
    IsLocalOptimalCVaR hU c α d ↔
      ∀ d' : S → A, ∃ ε > 0, ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
        longRunCVaR c α (hU.isUnichain_deterministic d) ≤
          longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) := by
  constructor
  · rintro ⟨ε, hε, h⟩ d'
    exact ⟨ε, hε, fun {δ} hδ hle ↦ h d' hδ hle⟩
  · intro h
    choose ε hε_pos hε_le using h
    have hne : (Finset.univ : Finset (S → A)).Nonempty := ⟨d, Finset.mem_univ d⟩
    refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun d' _ ↦ hε_pos d',
      fun d' {δ} hδ hle ↦ ?_⟩
    exact hε_le d' hδ (hle.trans (Finset.inf'_le ε (Finset.mem_univ d')))

private lemma pseudoCVaR_le_of_bellmanAtThreshold [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (α : ℝ) {d : S → A} (y : ℝ)
    (hbell : ∀ (i : S) (a : A),
      pseudoQValue P c α y (pseudoPotential c α (hU.isUnichain_deterministic d) y) i (d i) ≤
        pseudoQValue P c α y (pseudoPotential c α (hU.isUnichain_deterministic d) y) i a)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    pseudoCVaR c α (hU.isUnichain_deterministic d) y ≤
      pseudoCVaR c α (hU.isUnichain_stochastic hπ) y := by
  let hPd := hU.isUnichain_deterministic d
  let hPπ := hU.isUnichain_stochastic hπ
  have hsol : IsAvgBellmanSol P (pseudoCost c α y) (pseudoCVaR c α hPd y)
      (pseudoPotential c α hPd y) := by
    rw [isAvgBellmanSol_iff]
    intro i
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro a _
      have hba := hbell i a
      have hp := isPolicyPoisson_pseudoPotential c α hPd y i
      simp only [pseudoQValue_apply, mdpPolicyCost_deterministicPolicyMatrix,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hba hp
      linarith
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (d i))) ?_
      have hp := isPolicyPoisson_pseudoPotential c α hPd y i
      simp only [mdpPolicyCost_deterministicPolicyMatrix,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hp
      linarith
  calc
    pseudoCVaR c α hPd y
      = optimalAverageCost hU (pseudoCost c α y) :=
        eq_optimalAverageCost_of_isAvgBellmanSol hU hsol
    _ ≤ policyAverageCost (pseudoCost c α y) hPπ :=
        optimalAverageCost_le_policyAverageCost hU (pseudoCost c α y) hπ
    _ = pseudoCVaR c α hPπ y := (pseudoCVaR_eq_policyAverageCost c α hPπ y).symm

/-- **Sufficiency of Bellman local optimality in the mixed policy space**:
if a deterministic policy $d^*$ satisfies the Bellman local optimality condition
`IsBellmanLocalOptimalCVaR` and the quantile-continuity condition
$F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$, then $d^*$ is a local optimum of long-run $\mathrm{CVaR}$
in the mixed policy space (`IsLocalOptimalCVaR`). -/
theorem isLocalOptimalCVaR_of_bellmanLocalOptimality [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {dStar : S → A}
    (hbell : IsBellmanLocalOptimalCVaR c α (hU.isUnichain_deterministic dStar))
    (hcdf_gt : α < (steadyCostMeasure c (hU.isUnichain_deterministic dStar)).real
      (Set.Iic (longRunVaR c α (hU.isUnichain_deterministic dStar)))) :
    IsLocalOptimalCVaR hU c α dStar := by
  refine (isLocalOptimalCVaR_iff_forall_exists hU c α dStar).mpr fun d' ↦ ?_
  let hPd := hU.isUnichain_deterministic dStar
  let y₀ := longRunVaR c α hPd
  obtain ⟨ε, hε, hev⟩ := exists_eventually_longRunVaR_eq_of_cdf_gt hU c hα dStar d' hcdf_gt
  refine ⟨ε, hε, fun {δ} hδ hδ_le ↦ ?_⟩
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy dStar d' hδ)
  have hvar := (hev hδ hδ_le).1
  rw [isBellmanLocalOptimalCVaR_def] at hbell
  calc
    longRunCVaR c α hPd
      = pseudoCVaR c α hPd y₀ :=
        longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
          (isStochasticMatrix_deterministicPolicyMatrix dStar) hPd
    _ ≤ pseudoCVaR c α hPδ y₀ :=
        pseudoCVaR_le_of_bellmanAtThreshold hU c α y₀ hbell
          (isStochasticMatrix_mixedPolicy dStar d' hδ)
    _ = longRunCVaR c α hPδ := by
        rw [longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
          (isStochasticMatrix_mixedPolicy dStar d' hδ) hPδ, hvar]

private lemma bellmanAtThreshold_of_isLocalOptimalCVaR {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {d : S → A} (hloc : IsLocalOptimalCVaR hE.isUnichainMDP c α d)
    {y : ℝ} (hy_mem : y ∈ costRange c)
    (hy_eq : pseudoCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) y =
      longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d))
    (i₀ : S) (a₀ : A) :
    pseudoQValue P c α y (pseudoPotential c α (hE.isUnichainMDP.isUnichain_deterministic d) y)
        i₀ (d i₀) ≤
      pseudoQValue P c α y (pseudoPotential c α (hE.isUnichainMDP.isUnichain_deterministic d) y)
        i₀ a₀ := by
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
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd z j) +
      pseudoCost c α z i (d' i) - pseudoCost c α z i (d i))
  let F_CVaR : ℝ → ℝ := fun δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
    else 0
  have hderiv : HasDerivWithinAt F_CVaR (activeSet.inf' hact_ne D) (Set.Icc (0 : ℝ) 1) 0 :=
    hasDerivWithinAt_mixedPolicy_longRunCVaR_general hU c hα d d'
  have htend : Tendsto (slope F_CVaR 0) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (activeSet.inf' hact_ne D)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hne_bot : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
    rw [Metric.nhdsWithin_basis_ball.neBot_iff]
    intro r hr
    refine ⟨min (r / 2) 1, ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (lt_min (half_pos hr) zero_lt_one)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    · exact (lt_min (half_pos hr) zero_lt_one).le
    · exact min_le_right _ _
    · exact (lt_min (half_pos hr) zero_lt_one).ne'
  obtain ⟨ε, hε, hle_loc⟩ := hloc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0 : F_CVaR 0 = longRunCVaR c α hPd := by
    simp only [F_CVaR, h0, ↓reduceDIte]
    congr 1; ext s a; simp
  have hev_nn : ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0, 0 ≤ slope F_CVaR 0 δ := by
    rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    refine ⟨ε, hε, fun {δ} hmem ↦ ?_⟩
    obtain ⟨hdist, hδ, hδ_ne⟩ := hmem
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
    have hδ_le : δ ≤ ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hdist
      exact hdist.le
    rw [slope_def_field, sub_zero, hF0]
    simp only [F_CVaR, hδ, ↓reduceDIte]
    exact div_nonneg (sub_nonneg.mpr (hle_loc d' hδ hδ_le)) hδ_pos.le
  have hinf_nn : 0 ≤ activeSet.inf' hact_ne D :=
    let _ := hne_bot
    ge_of_tendsto htend hev_nn
  have hy_act : y ∈ activeSet := Finset.mem_filter.mpr ⟨hy_mem, hy_eq⟩
  have hDy_nn : 0 ≤ D y := hinf_nn.trans (Finset.inf'_le D hy_act)
  have hDy_eq : D y = policyStationary hPd i₀ *
      (pseudoQValue P c α y (pseudoPotential c α hPd y) i₀ a₀ -
        pseudoQValue P c α y (pseudoPotential c α hPd y) i₀ (d i₀)) := by
    have hterm (i : S) :
        policyStationary hPd i *
            ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd y j) +
              pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)) =
          if i = i₀ then policyStationary hPd i₀ *
            (pseudoQValue P c α y (pseudoPotential c α hPd y) i₀ a₀ -
              pseudoQValue P c α y (pseudoPotential c α hPd y) i₀ (d i₀))
          else 0 := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, d', Function.update_self, pseudoQValue_apply]
        have hsub : ∑ j : S, (P i a₀ j - P i (d i) j) * pseudoPotential c α hPd y j =
            (∑ j : S, P i a₀ j * pseudoPotential c α hPd y j) -
              ∑ j : S, P i (d i) j * pseudoPotential c α hPd y j := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hsub]
        ring
      · simp [hi, d']
    simp_rw [D, hterm]
    simp
  rw [hDy_eq] at hDy_nn
  have hpi_pos : 0 < policyStationary hPd i₀ :=
    hE.policyStationary_pos (isStochasticMatrix_deterministicPolicyMatrix d) i₀
  linarith [nonneg_of_mul_nonneg_right hDy_nn hpi_pos]

private lemma exists_eventually_longRunVaR_mem_activeSet {P : S → A → S → ℝ}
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
  let F_y : ℝ → ℝ → ℝ := fun y δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      pseudoCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) y
    else 0
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFy0 (y : ℝ) : F_y y 0 = pseudoCVaR c α hPd y := by
    simp only [F_y, h0, ↓reduceDIte]
    congr 1; ext s a; simp
  let inactiveSet : Finset ℝ :=
    (costRange c).filter (fun y ↦ pseudoCVaR c α hPd y ≠ longRunCVaR c α hPd)
  have hinact_ev : ∀ y ∈ inactiveSet, ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0,
      F_y (longRunVaR c α hPd) δ < F_y y δ := fun y hy ↦ by
    have hy_ne : pseudoCVaR c α hPd y ≠ longRunCVaR c α hPd := (Finset.mem_filter.mp hy).2
    have hy_ge : longRunCVaR c α hPd ≤ pseudoCVaR c α hPd y :=
      longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd y
    have hy_gt : F_y (longRunVaR c α hPd) 0 < F_y y 0 := by
      rw [hFy0, hFy0, ← longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
        (isStochasticMatrix_deterministicPolicyMatrix d) hPd]
      exact lt_of_le_of_ne hy_ge hy_ne.symm
    exact (continuousWithinAt_pseudoCVaR_mixedPolicy hU c α d d'
      (longRunVaR c α hPd)).eventually_lt
      (continuousWithinAt_pseudoCVaR_mixedPolicy hU c α d d' y) hy_gt
  have hex_ri : ∀ y ∈ inactiveSet, ∃ ri > 0, ∀ ⦃δ : ℝ⦄,
      δ ∈ Metric.ball 0 ri ∩ Set.Icc (0 : ℝ) 1 → F_y (longRunVaR c α hPd) δ < F_y y δ :=
    fun y hy ↦ Metric.nhdsWithin_basis_ball.eventually_iff.mp (hinact_ev y hy)
  choose ri hri_pos hri using hex_ri
  let r_inact : ℝ := if hin : inactiveSet.Nonempty then
      inactiveSet.inf' hin fun y ↦ if hy : y ∈ inactiveSet then ri y hy else 1
    else 1
  have hr_inact_pos : 0 < r_inact := by
    dsimp only [r_inact]; split_ifs with hin
    · rw [Finset.lt_inf'_iff]; intro y hy; simp [hy, hri_pos y hy]
    · exact zero_lt_one
  refine ⟨r_inact / 2, half_pos hr_inact_pos, fun {δ} hδ hδ_le ↦ ?_⟩
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  have hvar_mem : longRunVaR c α hPδ ∈ costRange c :=
    longRunVaR_mem_costRange c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
  refine ⟨hvar_mem, ?_⟩
  by_contra hne
  have hinact : longRunVaR c α hPδ ∈ inactiveSet :=
    Finset.mem_filter.mpr ⟨hvar_mem, hne⟩
  have hdist_ri : dist δ 0 < ri (longRunVaR c α hPδ) hinact := by
    have hle : r_inact ≤ ri (longRunVaR c α hPδ) hinact := by
      have hin : inactiveSet.Nonempty := ⟨_, hinact⟩
      simp only [r_inact, hin, ↓reduceDIte]
      have hinf :=
        Finset.inf'_le (f := fun y ↦ if hy : y ∈ inactiveSet then ri y hy else 1) hinact
      simp only [hinact, ↓reduceDIte] at hinf
      exact hinf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    exact lt_of_le_of_lt hδ_le (lt_of_lt_of_le (half_lt_self hr_inact_pos) hle)
  have hlt := hri (longRunVaR c α hPδ) hinact ⟨Metric.mem_ball.mpr hdist_ri, hδ⟩
  have hle := longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
    (longRunVaR c α hPd)
  simp only [F_y, hδ, ↓reduceDIte] at hlt
  rw [← longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
    (isStochasticMatrix_mixedPolicy d d' hδ) hPδ] at hlt
  linarith

/-- **Unconditional necessity of Bellman local optimality (Remark 3)**: in an ergodic MDP
(`IsErgodicMDP P`), every deterministic policy `d` that is locally optimal in the mixed policy
space (`IsLocalOptimalCVaR`) satisfies the Bellman local optimality condition
`IsBellmanLocalOptimalCVaR`, without requiring $F^d(\mathrm{VaR}^d) > \alpha$. -/
theorem isBellmanLocalOptimalCVaR_of_isLocalOptimalCVaR {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {d : S → A} (hloc : IsLocalOptimalCVaR hE.isUnichainMDP c α d) :
    IsBellmanLocalOptimalCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) := by
  let hPd := hE.isUnichainMDP.isUnichain_deterministic d
  rw [isBellmanLocalOptimalCVaR_def]
  exact fun i₀ a₀ ↦ bellmanAtThreshold_of_isLocalOptimalCVaR hE c hα hloc
    (longRunVaR_mem_costRange c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd)
    (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
      (isStochasticMatrix_deterministicPolicyMatrix d) hPd).symm
    i₀ a₀

/-- **Necessary and sufficient Bellman characterization of local optimality under
$F^d(\mathrm{VaR}^d) > \alpha$ (Theorem 4 and Remark 3, `CVaR_MDP_v16.tex:741-785`)**: in an ergodic
MDP, when $F^d(\mathrm{VaR}^d) > \alpha$, mixed-policy local optimality (`IsLocalOptimalCVaR`) is
equivalent to the Bellman local optimality condition (`IsBellmanLocalOptimalCVaR`). -/
theorem isLocalOptimalCVaR_iff_bellmanLocalOptimality_of_cdf_gt [Nonempty A]
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d : S → A}
    (hcdf_gt : α < (steadyCostMeasure c (hE.isUnichainMDP.isUnichain_deterministic d)).real
      (Set.Iic (longRunVaR c α (hE.isUnichainMDP.isUnichain_deterministic d)))) :
    IsLocalOptimalCVaR hE.isUnichainMDP c α d ↔
      IsBellmanLocalOptimalCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) :=
  ⟨fun hloc ↦ isBellmanLocalOptimalCVaR_of_isLocalOptimalCVaR hE c hα hloc,
    fun hbell ↦ isLocalOptimalCVaR_of_bellmanLocalOptimality hE.isUnichainMDP c hα hbell hcdf_gt⟩

/-- **Unconditional exact characterization of local optimality in the mixed policy space
(Remark 3)**: in an ergodic MDP, a deterministic policy `d` is locally optimal
(`IsLocalOptimalCVaR`) if and only if `d` satisfies the Bellman action-minimality inequality at
every active Rockafellar–Uryasev minimizer $y \in \mathbb{C}$ with
$\widetilde{\mathrm{CVaR}}^d(y) = \mathrm{CVaR}^d$. -/
theorem isLocalOptimalCVaR_iff_forall_active_bellman [Nonempty A] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {d : S → A} :
    IsLocalOptimalCVaR hE.isUnichainMDP c α d ↔
      ∀ y ∈ costRange c,
        pseudoCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) y =
          longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) →
        ∀ (i : S) (a : A),
          pseudoQValue P c α y
              (pseudoPotential c α (hE.isUnichainMDP.isUnichain_deterministic d) y) i (d i) ≤
            pseudoQValue P c α y
              (pseudoPotential c α (hE.isUnichainMDP.isUnichain_deterministic d) y) i a := by
  constructor
  · intro hloc y hy_mem hy_eq i a
    exact bellmanAtThreshold_of_isLocalOptimalCVaR hE c hα hloc hy_mem hy_eq i a
  · intro hall
    refine (isLocalOptimalCVaR_iff_forall_exists hE.isUnichainMDP c α d).mpr fun d' ↦ ?_
    let hU := hE.isUnichainMDP
    let hPd := hU.isUnichain_deterministic d
    obtain ⟨ε, hε, hev⟩ := exists_eventually_longRunVaR_mem_activeSet hU c hα d d'
    refine ⟨ε, hε, fun {δ} hδ hδ_le ↦ ?_⟩
    let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
    obtain ⟨hy_mem, hy_eq⟩ := hev hδ hδ_le
    let y := longRunVaR c α hPδ
    calc
      longRunCVaR c α hPd
        = pseudoCVaR c α hPd y := hy_eq.symm
      _ ≤ pseudoCVaR c α hPδ y :=
          pseudoCVaR_le_of_bellmanAtThreshold hU c α y (hall y hy_mem hy_eq)
            (isStochasticMatrix_mixedPolicy d d' hδ)
      _ = longRunCVaR c α hPδ :=
          (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
            (isStochasticMatrix_mixedPolicy d d' hδ) hPδ).symm

end LocalOptimality

/-! ### 2. Policy-Iteration Algorithm 1 and Convergence -/

section PolicyIterationAlgorithm

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **One policy-improvement step of Algorithm 1**:
given current deterministic policy `d`, evaluates $\mathrm{VaR}^d$ and $g^d(\mathrm{VaR}^d)$ and
updates $d'(i) := \arg\min_{a \in A}\{\tilde{c}(\mathrm{VaR}^d, i, a) +
\sum_{j \in S} P(i, a, j)\, g^d(\mathrm{VaR}^d, j)\}$, keeping $d'(i) = d(i)$ whenever $d(i)$
already attains the minimum (to avoid oscillations). -/
noncomputable def cvarPolicyIterStep (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) (i : S) : A := by
  classical
  let hPd := hU.isUnichain_deterministic d
  let y := longRunVaR c α hPd
  let g := pseudoPotential c α hPd y
  let minVal := Finset.univ.inf' Finset.univ_nonempty (fun a : A ↦ pseudoQValue P c α y g i a)
  exact if pseudoQValue P c α y g i (d i) ≤ minVal then d i
    else (Finset.exists_min_image Finset.univ (fun a : A ↦ pseudoQValue P c α y g i a)
      Finset.univ_nonempty).choose

/-- Definitional equality for `Papers.arxiv_2210_08740.cvarPolicyIterStep`. -/
lemma cvarPolicyIterStep_def (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) (i : S) :
    cvarPolicyIterStep P c α hU d i = by
      classical
      let hPd := hU.isUnichain_deterministic d
      let y := longRunVaR c α hPd
      let g := pseudoPotential c α hPd y
      let minVal := Finset.univ.inf' Finset.univ_nonempty (fun a : A ↦ pseudoQValue P c α y g i a)
      exact if pseudoQValue P c α y g i (d i) ≤ minVal then d i
        else (Finset.exists_min_image Finset.univ (fun a : A ↦ pseudoQValue P c α y g i a)
          Finset.univ_nonempty).choose :=
  by rfl

/-- `cvarPolicyIterStep` achieves the minimum Q-value at every state `i : S`. -/
theorem cvarPolicyIterStep_spec (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) (i : S) :
    let hPd := hU.isUnichain_deterministic d
    let y := longRunVaR c α hPd
    let g := pseudoPotential c α hPd y
    pseudoQValue P c α y g i (cvarPolicyIterStep P c α hU d i) =
      Finset.univ.inf' Finset.univ_nonempty (fun a : A ↦ pseudoQValue P c α y g i a) := by
  classical
  dsimp only [cvarPolicyIterStep]
  split_ifs with hkeep
  · exact le_antisymm hkeep (Finset.inf'_le _ (Finset.mem_univ (d i)))
  · have hspec := (Finset.exists_min_image Finset.univ
      (fun a : A ↦ pseudoQValue P c α (longRunVaR c α (hU.isUnichain_deterministic d))
        (pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d))) i a)
      Finset.univ_nonempty).choose_spec
    exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ hspec.2)
      (Finset.inf'_le _ hspec.1)

/-- At any state `i` where `cvarPolicyIterStep` changes the action (`d'(i) ≠ d(i)`), the Q-value
strictly decreases. -/
theorem cvarPolicyIterStep_strict_of_ne {P : S → A → S → ℝ} {c : S → A → ℝ} {α : ℝ}
    {hU : IsUnichainMDP P} {d : S → A} {i : S}
    (hne : cvarPolicyIterStep P c α hU d i ≠ d i) :
    let hPd := hU.isUnichain_deterministic d
    let y := longRunVaR c α hPd
    let g := pseudoPotential c α hPd y
    pseudoQValue P c α y g i (cvarPolicyIterStep P c α hU d i) <
      pseudoQValue P c α y g i (d i) := by
  classical
  dsimp only [cvarPolicyIterStep] at hne ⊢
  split_ifs at hne ⊢ with hkeep
  · exact absurd rfl hne
  · push Not at hkeep
    have hspec := (Finset.exists_min_image Finset.univ
      (fun a : A ↦ pseudoQValue P c α (longRunVaR c α (hU.isUnichain_deterministic d))
        (pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d))) i a)
      Finset.univ_nonempty).choose_spec
    exact lt_of_le_of_lt (Finset.le_inf' Finset.univ_nonempty _ hspec.2) hkeep

/-- A deterministic policy `d` is a fixed point of `cvarPolicyIterStep` if and only if `d`
satisfies the Bellman local optimality condition `IsBellmanLocalOptimalCVaR`. -/
theorem cvarPolicyIterStep_eq_self_iff (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d : S → A) :
    cvarPolicyIterStep P c α hU d = d ↔
      IsBellmanLocalOptimalCVaR c α (hU.isUnichain_deterministic d) := by
  classical
  rw [isBellmanLocalOptimalCVaR_def]
  constructor
  · intro heq i a
    have hspec := cvarPolicyIterStep_spec P c α hU d i
    dsimp only at hspec
    rw [heq] at hspec
    rw [hspec]
    exact Finset.inf'_le _ (Finset.mem_univ a)
  · intro hbell
    funext i
    dsimp only [cvarPolicyIterStep]
    exact ite_eq_left_iff.mpr fun hnot ↦
      absurd (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ hbell i a) hnot

/-- **Strict monotone descent of Algorithm 1**: in an ergodic MDP (`IsErgodicMDP P`), if
$d^{(l+1)} \ne d^{(l)}$, then $\mathrm{CVaR}^{d^{(l+1)}} < \mathrm{CVaR}^{d^{(l)}}$ strictly. -/
theorem longRunCVaR_cvarPolicyIterStep_lt {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {d : S → A}
    (hne : cvarPolicyIterStep P c α hE.isUnichainMDP d ≠ d) :
    longRunCVaR c α
        (hE.isUnichainMDP.isUnichain_deterministic
          (cvarPolicyIterStep P c α hE.isUnichainMDP d)) <
      longRunCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) := by
  let hU := hE.isUnichainMDP
  let d' := cvarPolicyIterStep P c α hU d
  have hex_i : ∃ i₀ : S, d' i₀ ≠ d i₀ := by
    by_contra hall; push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have himp : ∀ i : S,
      (∑ j : S, P i (d' i) j * pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i (d' i) ≤
      (∑ j : S, P i (d i) j * pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i (d i) := fun i ↦ by
    have hsp := cvarPolicyIterStep_spec P c α hU d i
    dsimp only at hsp
    have hle : pseudoQValue P c α (longRunVaR c α (hU.isUnichain_deterministic d))
        (pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d))) i (d' i) ≤
        pseudoQValue P c α (longRunVaR c α (hU.isUnichain_deterministic d))
          (pseudoPotential c α (hU.isUnichain_deterministic d)
            (longRunVaR c α (hU.isUnichain_deterministic d))) i (d i) := by
      rw [hsp]; exact Finset.inf'_le _ (Finset.mem_univ (d i))
    simp only [pseudoQValue_apply] at hle
    linarith
  have hstrict :
      (∑ j : S, P i₀ (d' i₀) j * pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i₀ (d' i₀) <
      (∑ j : S, P i₀ (d i₀) j * pseudoPotential c α (hU.isUnichain_deterministic d)
          (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
        pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i₀ (d i₀) := by
    have hst := cvarPolicyIterStep_strict_of_ne hi₀
    simp only [pseudoQValue_apply] at hst
    linarith
  exact longRunCVaR_lt_of_strict_improve c hα (hU.isUnichain_deterministic d)
    (hU.isUnichain_deterministic d') (hE.isIrreducible_deterministic d') himp hstrict

/-- **Iterate sequence $d^{(l)}$ of Algorithm 1** starting from initial
deterministic policy $d^{(0)} : S \to A$. -/
noncomputable def cvarPolicyIter (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d₀ : S → A) : ℕ → (S → A)
  | 0 => d₀
  | l + 1 => cvarPolicyIterStep P c α hU (cvarPolicyIter P c α hU d₀ l)

/-- Base case of `cvarPolicyIter`. -/
@[simp]
lemma cvarPolicyIter_zero (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d₀ : S → A) :
    cvarPolicyIter P c α hU d₀ 0 = d₀ :=
  by rfl

/-- Step recurrence of `cvarPolicyIter`. -/
@[simp]
lemma cvarPolicyIter_succ (P : S → A → S → ℝ) (c : S → A → ℝ) (α : ℝ)
    (hU : IsUnichainMDP P) (d₀ : S → A) (l : ℕ) :
    cvarPolicyIter P c α hU d₀ (l + 1) =
      cvarPolicyIterStep P c α hU (cvarPolicyIter P c α hU d₀ l) :=
  by rfl

/-- **Finite convergence of Algorithm 1 to a Bellman local optimality fixed point**
(Theorem 5, part 1, `CVaR_MDP_v16.tex:848-878`): in an ergodic MDP (`IsErgodicMDP P`), from any
initial deterministic policy `d₀ : S → A`, Algorithm 1 terminates in at most $|A|^{|S|}$ iterations
at a deterministic policy $d^*$ satisfying both Bellman local optimality equations (Eq. (21) and
Eq. (22), `CVaR_MDP_v16.tex:636-645`). -/
theorem exists_cvarPolicyIter_fixedPoint {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (d₀ : S → A) :
    ∃ L ≤ Fintype.card (S → A),
      let dStar := cvarPolicyIter P c α hE.isUnichainMDP d₀ L
      cvarPolicyIterStep P c α hE.isUnichainMDP dStar = dStar ∧
        IsBellmanLocalOptimalCVaR c α (hE.isUnichainMDP.isUnichain_deterministic dStar) ∧
        IsBellmanLocalOptimalCVaREq c α (hE.isUnichainMDP.isUnichain_deterministic dStar) := by
  let hU := hE.isUnichainMDP
  let N := Fintype.card (S → A)
  by_contra hno_fix
  push Not at hno_fix
  have hstep_ne (k : ℕ) (hk : k ≤ N) :
      cvarPolicyIterStep P c α hU (cvarPolicyIter P c α hU d₀ k) ≠
        cvarPolicyIter P c α hU d₀ k := by
    intro hfix
    have hbell1 : IsBellmanLocalOptimalCVaR c α
        (hU.isUnichain_deterministic (cvarPolicyIter P c α hU d₀ k)) :=
      (cvarPolicyIterStep_eq_self_iff P c α hU _).mp hfix
    have hbell2 := (isBellmanLocalOptimalCVaR_iff_eq c hα _).mp hbell1
    exact hno_fix k hk ⟨hfix, hbell1, hbell2⟩
  have hstrict_chain : ∀ a b : ℕ, a < b → b ≤ N →
      longRunCVaR c α (hU.isUnichain_deterministic (cvarPolicyIter P c α hU d₀ b)) <
        longRunCVaR c α (hU.isUnichain_deterministic (cvarPolicyIter P c α hU d₀ a)) := by
    intro a b hab hbN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction m with
    | zero =>
      simpa only [add_zero, cvarPolicyIter_succ] using
        longRunCVaR_cvarPolicyIterStep_lt hE c hα (hstep_ne a (Nat.le_of_lt hbN))
    | succ k ih =>
      have h1 := ih (by omega) (by omega)
      rw [show a + k + 1 = a + 1 + k by omega] at h1
      have h2 := longRunCVaR_cvarPolicyIterStep_lt hE c hα (hstep_ne (a + 1 + k) (by omega))
      rw [show a + (k + 1) + 1 = (a + 1 + k) + 1 by omega, cvarPolicyIter_succ]
      exact lt_trans h2 h1
  have hinj : Function.Injective (fun k : Fin (N + 1) ↦ cvarPolicyIter P c α hU d₀ k.1) := by
    intro k₁ k₂ heq
    dsimp only at heq
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq_nat | hgt
    · have hlt_v := hstrict_chain k₁.1 k₂.1 hlt (Nat.lt_succ_iff.mp k₂.2)
      rw [heq] at hlt_v
      exact absurd hlt_v (lt_irrefl _)
    · exact Fin.ext heq_nat
    · have hlt_v := hstrict_chain k₂.1 k₁.1 hgt (Nat.lt_succ_iff.mp k₁.2)
      rw [heq] at hlt_v
      exact absurd hlt_v (lt_irrefl _)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, N] at hcard
  omega

/-- **First-stopping-time finite convergence of Algorithm 1**:
in an ergodic MDP (`IsErgodicMDP P`), from any initial deterministic policy `d₀ : S → A`, there
exists a first stopping index $L \le |A|^{|S|}$ such that:
- every preceding step $l < L$ strictly changes the policy and strictly decreases long-run
  $\mathrm{CVaR}$;
- the stopping condition $d^{(l)} = d^{(l-1)}$ (`CVaR_MDP_v16.tex:823`) holds at $L + 1$
  (`cvarPolicyIter ... (L + 1) = cvarPolicyIter ... L`);
- $d^* := d^{(L)}$ satisfies both Bellman local optimality equations (`IsBellmanLocalOptimalCVaR`
  and `IsBellmanLocalOptimalCVaREq`); and
- whenever $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$, $d^*$ is locally optimal in the mixed policy
  space (`IsLocalOptimalCVaR`). -/
theorem exists_first_cvarPolicyIter_fixedPoint {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (d₀ : S → A) :
    ∃ L ≤ Fintype.card (S → A),
      (∀ l < L,
        cvarPolicyIter P c α hE.isUnichainMDP d₀ (l + 1) ≠
          cvarPolicyIter P c α hE.isUnichainMDP d₀ l ∧
        longRunCVaR c α
            (hE.isUnichainMDP.isUnichain_deterministic
              (cvarPolicyIter P c α hE.isUnichainMDP d₀ (l + 1))) <
          longRunCVaR c α
            (hE.isUnichainMDP.isUnichain_deterministic
              (cvarPolicyIter P c α hE.isUnichainMDP d₀ l))) ∧
      let dStar := cvarPolicyIter P c α hE.isUnichainMDP d₀ L
      let hPdStar := hE.isUnichainMDP.isUnichain_deterministic dStar
      cvarPolicyIter P c α hE.isUnichainMDP d₀ (L + 1) = dStar ∧
        IsBellmanLocalOptimalCVaR c α hPdStar ∧
        IsBellmanLocalOptimalCVaREq c α hPdStar ∧
        (α < (steadyCostMeasure c hPdStar).real (Set.Iic (longRunVaR c α hPdStar)) →
          IsLocalOptimalCVaR hE.isUnichainMDP c α dStar) := by
  classical
  let hU := hE.isUnichainMDP
  have hex : ∃ L : ℕ, cvarPolicyIter P c α hU d₀ (L + 1) = cvarPolicyIter P c α hU d₀ L := by
    obtain ⟨L₀, _, hfix, _, _⟩ := exists_cvarPolicyIter_fixedPoint hE c hα d₀
    exact ⟨L₀, hfix⟩
  let L := Nat.find hex
  have hfixL : cvarPolicyIter P c α hU d₀ (L + 1) = cvarPolicyIter P c α hU d₀ L :=
    Nat.find_spec hex
  have hne_lt : ∀ l < L,
      cvarPolicyIter P c α hU d₀ (l + 1) ≠ cvarPolicyIter P c α hU d₀ l :=
    fun l hl ↦ Nat.find_min hex hl
  have hL_le : L ≤ Fintype.card (S → A) := by
    obtain ⟨L₀, hL₀, hfix₀, _, _⟩ := exists_cvarPolicyIter_fixedPoint hE c hα d₀
    exact (Nat.find_le hfix₀).trans hL₀
  have hbell1 : IsBellmanLocalOptimalCVaR c α
      (hU.isUnichain_deterministic (cvarPolicyIter P c α hU d₀ L)) :=
    (cvarPolicyIterStep_eq_self_iff P c α hU _).mp hfixL
  have hbell2 := (isBellmanLocalOptimalCVaR_iff_eq c hα _).mp hbell1
  refine ⟨L, hL_le, fun l hl ↦ ⟨hne_lt l hl, ?_⟩, hfixL, hbell1, hbell2, fun hcdf ↦ ?_⟩
  · simpa only [cvarPolicyIter_succ] using
      longRunCVaR_cvarPolicyIterStep_lt hE c hα (hne_lt l hl)
  · exact isLocalOptimalCVaR_of_bellmanLocalOptimality hU c hα hbell1 hcdf

/-- **Sharper finite convergence of Algorithm 1**: in an ergodic MDP
(`IsErgodicMDP P`), from any initial deterministic policy `d₀ : S → A`, Algorithm 1 terminates in
at most $|A|^{|S|}$ iterations at a deterministic policy $d^*$ satisfying both Bellman local
optimality equations (`IsBellmanLocalOptimalCVaR` and `IsBellmanLocalOptimalCVaREq`), and
whenever $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$ at that terminal policy $d^*$, $d^*$ is locally
optimal in the mixed policy space (`IsLocalOptimalCVaR`). -/
theorem exists_cvarPolicyIter_fixedPoint_and_localOptimal {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (d₀ : S → A) :
    ∃ L ≤ Fintype.card (S → A),
      let dStar := cvarPolicyIter P c α hE.isUnichainMDP d₀ L
      let hPdStar := hE.isUnichainMDP.isUnichain_deterministic dStar
      cvarPolicyIterStep P c α hE.isUnichainMDP dStar = dStar ∧
        IsBellmanLocalOptimalCVaR c α hPdStar ∧
        IsBellmanLocalOptimalCVaREq c α hPdStar ∧
        (α < (steadyCostMeasure c hPdStar).real (Set.Iic (longRunVaR c α hPdStar)) →
          IsLocalOptimalCVaR hE.isUnichainMDP c α dStar) := by
  obtain ⟨L, hL, hfix, hbell1, hbell2⟩ := exists_cvarPolicyIter_fixedPoint hE c hα d₀
  exact ⟨L, hL, hfix, hbell1, hbell2, fun hcdf ↦
    isLocalOptimalCVaR_of_bellmanLocalOptimality hE.isUnichainMDP c hα hbell1 hcdf⟩

/-- **Convergence of Algorithm 1 to a mixed-policy local optimum (Theorem 5, part 2,
`CVaR_MDP_v16.tex:848-878`)**: whenever the terminal policy $d^*$ of Algorithm 1 satisfies the
quantile-continuity condition $F^{d^*}(\mathrm{VaR}^{d^*}) > \alpha$, $d^*$ is a local optimum
of long-run $\mathrm{CVaR}$ in the mixed policy space. -/
theorem cvarPolicyIter_converges_localOptimal {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (d₀ : S → A)
    (hcdf_all : ∀ d : S → A,
      IsBellmanLocalOptimalCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) →
        α < (steadyCostMeasure c (hE.isUnichainMDP.isUnichain_deterministic d)).real
          (Set.Iic (longRunVaR c α (hE.isUnichainMDP.isUnichain_deterministic d)))) :
    ∃ L ≤ Fintype.card (S → A),
      IsLocalOptimalCVaR hE.isUnichainMDP c α
        (cvarPolicyIter P c α hE.isUnichainMDP d₀ L) := by
  obtain ⟨L, hL, _, hbell, _⟩ := exists_cvarPolicyIter_fixedPoint hE c hα d₀
  refine ⟨L, hL, isLocalOptimalCVaR_of_bellmanLocalOptimality hE.isUnichainMDP c hα hbell
    (hcdf_all _ hbell)⟩

end PolicyIterationAlgorithm

end Papers.arxiv_2210_08740
