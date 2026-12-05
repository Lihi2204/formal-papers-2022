module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Shared Carriers, System Model, and Equilibrium Definitions for `arXiv:2212.10968v1`

This module defines the shared carriers, Gaussian exogenous probability space, local graphical
payoffs, Bayesian Nash equilibrium predicates (bridged to `GameTheory.IsNashEquilibriumOn` and
`GameTheory.IsEpsNashEquilibriumOn`), affine coordination strategies, and standard Gaussian CDF/PDF
primitives for Yi Wei and Marcos M. Vasconcelos, *Strategic multi-task coordination over regular
networks of robots with limited computation and communication capabilities* (`arXiv:2212.10968v1`),
in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10968.TaskId`, `task1`, `task2`: Canonical binary task carrier `Fin 2`.
* `Papers.arxiv_2212_10968.degree_pos_of_connected`, `fig1RegularGraph`,
  `fig1RegularGraph_isRegularOfDegree`, `fig1RegularGraph_connected`: Positive degree in connected
  graphs and concrete 4-regular 10-agent connected network (`N = 10`, `K = 4`).
* `Papers.arxiv_2212_10968.pairwiseUtility`, `printedPairwiseUtility`, `localUtility`:
  Pairwise coordination utility and graphical local utility.
* `Papers.arxiv_2212_10968.GaussianGameParams`, `priorMeasure`, `noiseVecMeasure`,
  `noiseMeasure`, `exogenousMeasure`, `obsMarginalMeasure`, `agentObs`:
  Multi-task Gaussian observation probability space and posterior parameter formulas.
* `Papers.arxiv_2212_10968.Policy`, `StrategyProfile`, `realizedActions`, `expectedPayoff`,
  `IsBayesianNashEquilibrium`, `IsEpsBayesianNashEquilibrium`: Measurable policies, expected
  payoff functional, and BNE / ε-BNE predicates bridged to `GameTheory`.
* `Papers.arxiv_2212_10968.affineStrategy`, `minStrategy`, `minProfile`,
  `minStrategy_eq_affineStrategy`: Affine coordination strategies and minimum-observation rule.
* `Papers.arxiv_2212_10968.graphDensity`, `stdNormalCdf`, `stdNormalPdf`: Regular graph
  density and standard Gaussian CDF / PDF primitives.

## Source correspondence

* Section II, Figure 1, Equations (1)–(4): `TaskId`, `fig1RegularGraph`, `GaussianGameParams`,
  `priorMeasure`, `noiseMeasure`, `exogenousMeasure`, `obsMarginalMeasure`, `agentObs`.
* Section II-A, Figure 2, Equations (8)–(9): `pairwiseUtility`, `printedPairwiseUtility`,
  `localUtility`.
* Section II-B, Definition 1, Equations (10)–(12): `Policy`, `StrategyProfile`,
  `expectedPayoff`, `IsBayesianNashEquilibrium`, `IsEpsBayesianNashEquilibrium`.
* Section III-A, Definition 2, Equation (13) & Section III-B, Equation (14): `affineStrategy`,
  `minStrategy`, `minProfile`, `minStrategy_eq_affineStrategy`.
* Section IV-C, Equation (26): `graphDensity`.

## Formalization Notes

* Equation (8) (`MTGG.tex` lines 243–245) prints `1 / |N_j|` in the `a_i = 2` branch instead of
  `1 / |N_i|` as in Figure 2 and Equation (15); both `pairwiseUtility` and
  `printedPairwiseUtility` are defined here and compared in `BimatrixGame.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

/-! ### Section 1: Binary Task Space and Connected Influence Graphs -/

/-- The binary task / action space `{1, 2}` modeled canonically as `Fin 2`. -/
abbrev TaskId : Type := Fin 2

/-- Task 1 (`0 : Fin 2`). -/
abbrev task1 : TaskId := 0

/-- Task 2 (`1 : Fin 2`). -/
abbrev task2 : TaskId := 1

/-- Numerical index of `task1` in `Fin 2`. -/
theorem task1_val : (task1 : ℕ) = 0 := (rfl)

/-- Numerical index of `task2` in `Fin 2`. -/
theorem task2_val : (task2 : ℕ) = 1 := (rfl)

/-- `task1` and `task2` are distinct task choices. -/
theorem task1_ne_task2 : task1 ≠ task2 := by decide

/-- `task2` and `task1` are distinct task choices. -/
theorem task2_ne_task1 : task2 ≠ task1 := by decide

/-- Every task decision is either `task1` or `task2`. -/
theorem eq_task1_or_eq_task2 (a : TaskId) : a = task1 ∨ a = task2 := by
  fin_cases a <;> simp

theorem not_eq_task1_iff (a : TaskId) : a ≠ task1 ↔ a = task2 := by
  fin_cases a <;> decide

theorem not_eq_task2_iff (a : TaskId) : a ≠ task2 ↔ a = task1 := by
  fin_cases a <;> decide

/-- In a connected simple graph on `Fin N` with `1 < N`, every agent has at least one neighbor. -/
theorem neighborFinset_nonempty_of_connected {N : ℕ} (hN : 1 < N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected) (i : Fin N) :
    (G.neighborFinset i).Nonempty := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨p⟩ := hG.preconnected i j
  cases p with
  | nil => exact (hij rfl).elim
  | @cons _ u _ hadj _ =>
    exact ⟨u, (G.mem_neighborFinset i u).mpr hadj⟩

/-- In a connected simple graph on `Fin N` with `1 < N`, every agent has positive degree. -/
theorem degree_pos_of_connected {N : ℕ} (hN : 1 < N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected) (i : Fin N) :
    0 < G.degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
  exact neighborFinset_nonempty_of_connected hN hG i

/-- Concrete connected 4-regular 10-agent simple graph modeling the `N = 10`, `K = 4` regular
network setting of Figure 1 and Example 1, built as the distance-2 circulant graph on `Fin 10`. -/
@[expose] def fig1RegularGraph : SimpleGraph (Fin 10) where
  Adj i j := j - i = 1 ∨ j - i = 2 ∨ j - i = 8 ∨ j - i = 9
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig1RegularGraphAdj : DecidableRel fig1RegularGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j - i = 1 ∨ j - i = 2 ∨ j - i = 8 ∨ j - i = 9))

/-- The 10-agent network `fig1RegularGraph` is 4-regular (`|N_i| = 4` for every agent `i`). -/
theorem fig1RegularGraph_isRegularOfDegree : fig1RegularGraph.IsRegularOfDegree 4 := by
  intro i
  revert i
  decide

private theorem fig1RegularGraph_reachable_zero (v : Fin 10) :
    fig1RegularGraph.Reachable 0 v := by
  have h01 : fig1RegularGraph.Adj 0 1 := by decide
  have h02 : fig1RegularGraph.Adj 0 2 := by decide
  have h08 : fig1RegularGraph.Adj 0 8 := by decide
  have h09 : fig1RegularGraph.Adj 0 9 := by decide
  have h13 : fig1RegularGraph.Adj 1 3 := by decide
  have h24 : fig1RegularGraph.Adj 2 4 := by decide
  have h45 : fig1RegularGraph.Adj 4 5 := by decide
  have h86 : fig1RegularGraph.Adj 8 6 := by decide
  have h97 : fig1RegularGraph.Adj 9 7 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h02.reachable
  · exact h01.reachable.trans h13.reachable
  · exact h02.reachable.trans h24.reachable
  · exact (h02.reachable.trans h24.reachable).trans h45.reachable
  · exact h08.reachable.trans h86.reachable
  · exact h09.reachable.trans h97.reachable
  · exact h08.reachable
  · exact h09.reachable

/-- The 10-agent 4-regular network `fig1RegularGraph` is connected. -/
theorem fig1RegularGraph_connected : fig1RegularGraph.Connected where
  preconnected u v :=
    (fig1RegularGraph_reachable_zero u).symm.trans (fig1RegularGraph_reachable_zero v)

/-! ### Section 2: Pairwise and Local Graphical Coordination Utilities -/

/-- Pairwise coordination utility of agent `i` when playing action `a_i` against neighbor action
`a_j` under task difficulties `θ = [θ_1, θ_2]^T`:
`1 / |N_i| * 1(a_j = a_i) - θ_{a_i} / N`. -/
def pairwiseUtility {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a_i a_j : TaskId) : ℝ :=
  if a_i = task1 then
    (if a_j = task1 then 1 / (G.degree i : ℝ) else 0) - θ 0 / (N : ℝ)
  else
    (if a_j = task2 then 1 / (G.degree i : ℝ) else 0) - θ 1 / (N : ℝ)

theorem pairwiseUtility_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a_i a_j : TaskId) :
    pairwiseUtility G θ i a_i a_j =
      if a_i = task1 then
        (if a_j = task1 then 1 / (G.degree i : ℝ) else 0) - θ 0 / (N : ℝ)
      else
        (if a_j = task2 then 1 / (G.degree i : ℝ) else 0) - θ 1 / (N : ℝ) := (rfl)

@[simp]
theorem pairwiseUtility_task1_task1 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) :
    pairwiseUtility G θ i task1 task1 = 1 / (G.degree i : ℝ) - θ 0 / (N : ℝ) := by
  simp [pairwiseUtility]

@[simp]
theorem pairwiseUtility_task1_task2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) :
    pairwiseUtility G θ i task1 task2 = -(θ 0 / (N : ℝ)) := by
  simp [pairwiseUtility]

@[simp]
theorem pairwiseUtility_task2_task1 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) :
    pairwiseUtility G θ i task2 task1 = -(θ 1 / (N : ℝ)) := by
  simp [pairwiseUtility]

@[simp]
theorem pairwiseUtility_task2_task2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) :
    pairwiseUtility G θ i task2 task2 = 1 / (G.degree i : ℝ) - θ 1 / (N : ℝ) := by
  simp [pairwiseUtility]

/-- Literal Equation (8) variant of the pairwise utility where the second branch divides by
`|N_j|` instead of `|N_i|`. -/
def printedPairwiseUtility {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a_i a_j : TaskId) : ℝ :=
  if a_i = task1 then
    (if a_j = task1 then 1 / (G.degree i : ℝ) else 0) - θ 0 / (N : ℝ)
  else
    (if a_j = task2 then 1 / (G.degree j : ℝ) else 0) - θ 1 / (N : ℝ)

theorem printedPairwiseUtility_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a_i a_j : TaskId) :
    printedPairwiseUtility G θ i j a_i a_j =
      if a_i = task1 then
        (if a_j = task1 then 1 / (G.degree i : ℝ) else 0) - θ 0 / (N : ℝ)
      else
        (if a_j = task2 then 1 / (G.degree j : ℝ) else 0) - θ 1 / (N : ℝ) := (rfl)

/-- Local utility `V_i(a_i, a_{-i}, θ) = ∑_{j ∈ N_i} U_i(a_i, a_j, θ)` of agent `i` in the
graphical coordination game. -/
def localUtility {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a_i : TaskId) (a : Fin N → TaskId) : ℝ :=
  ∑ j ∈ G.neighborFinset i, pairwiseUtility G θ i a_i (a j)

theorem localUtility_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a_i : TaskId) (a : Fin N → TaskId) :
    localUtility G θ i a_i a =
      ∑ j ∈ G.neighborFinset i, pairwiseUtility G θ i a_i (a j) := (rfl)

/-- Closed-form expression for agent `i`'s local utility when choosing `task1`:
`(1 / |N_i|) * ∑_{j ∈ N_i} 1(a_j = 1) - |N_i| * (θ_1 / N)`. -/
theorem localUtility_task1 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a : Fin N → TaskId) :
    localUtility G θ i task1 a =
      (1 / (G.degree i : ℝ)) *
        (∑ j ∈ G.neighborFinset i, if a j = task1 then (1 : ℝ) else 0) -
      (G.degree i : ℝ) * (θ 0 / (N : ℝ)) := by
  rw [localUtility, Finset.mul_sum]
  simp only [pairwiseUtility, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Closed-form expression for agent `i`'s local utility when choosing `task2`:
`(1 / |N_i|) * ∑_{j ∈ N_i} 1(a_j = 2) - |N_i| * (θ_2 / N)`. -/
theorem localUtility_task2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a : Fin N → TaskId) :
    localUtility G θ i task2 a =
      (1 / (G.degree i : ℝ)) *
        (∑ j ∈ G.neighborFinset i, if a j = task2 then (1 : ℝ) else 0) -
      (G.degree i : ℝ) * (θ 1 / (N : ℝ)) := by
  rw [localUtility, Finset.mul_sum]
  simp only [pairwiseUtility, task2_ne_task1, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Because a simple graph has no self-loops (`i ∉ G.neighborFinset i`), `localUtility G θ i a_i a`
is invariant under updating `a` at index `i`. -/
@[simp]
theorem localUtility_update_self {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a_i a_i' : TaskId) (a : Fin N → TaskId) :
    localUtility G θ i a_i (Function.update a i a_i') = localUtility G θ i a_i a := by
  rw [localUtility_def, localUtility_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := ((G.mem_neighborFinset i j).mp hj).ne'
  simp [hji]

/-! ### Section 3: Gaussian Observation Model and Posterior Parameters -/

/-- Parameters of the multi-task Gaussian observation model: task prior standard deviations
`σ_t > 0` and observation noise standard deviations `α_t > 0` for `t ∈ {1, 2}`. -/
structure GaussianGameParams where
  /-- Prior standard deviations `σ_1, σ_2`. -/
  σ : Fin 2 → ℝ
  /-- Observation noise standard deviations `α_1, α_2`. -/
  α : Fin 2 → ℝ
  /-- Strict positivity of prior standard deviations. -/
  hσ : ∀ t, 0 < σ t
  /-- Strict positivity of noise standard deviations. -/
  hα : ∀ t, 0 < α t

namespace GaussianGameParams

/-- Prior variance `σ_t^2` as a nonnegative real `ℝ≥0`. -/
def priorVar (P : GaussianGameParams) (t : Fin 2) : ℝ≥0 :=
  ⟨P.σ t ^ 2, sq_nonneg _⟩

theorem priorVar_def (P : GaussianGameParams) (t : Fin 2) :
    P.priorVar t = ⟨P.σ t ^ 2, sq_nonneg _⟩ := (rfl)

/-- Noise variance `α_t^2` as a nonnegative real `ℝ≥0`. -/
def noiseVar (P : GaussianGameParams) (t : Fin 2) : ℝ≥0 :=
  ⟨P.α t ^ 2, sq_nonneg _⟩

theorem noiseVar_def (P : GaussianGameParams) (t : Fin 2) :
    P.noiseVar t = ⟨P.α t ^ 2, sq_nonneg _⟩ := (rfl)

@[simp]
theorem coe_priorVar (P : GaussianGameParams) (t : Fin 2) :
    (P.priorVar t : ℝ) = P.σ t ^ 2 := by
  exact (rfl)

@[simp]
theorem coe_noiseVar (P : GaussianGameParams) (t : Fin 2) :
    (P.noiseVar t : ℝ) = P.α t ^ 2 := by
  exact (rfl)

theorem priorVar_pos (P : GaussianGameParams) (t : Fin 2) : 0 < P.priorVar t :=
  Subtype.mk_lt_mk.mpr (sq_pos_of_pos (P.hσ t))

theorem noiseVar_pos (P : GaussianGameParams) (t : Fin 2) : 0 < P.noiseVar t :=
  Subtype.mk_lt_mk.mpr (sq_pos_of_pos (P.hα t))

theorem priorVar_ne_zero (P : GaussianGameParams) (t : Fin 2) : P.priorVar t ≠ 0 :=
  (P.priorVar_pos t).ne'

theorem noiseVar_ne_zero (P : GaussianGameParams) (t : Fin 2) : P.noiseVar t ≠ 0 :=
  (P.noiseVar_pos t).ne'

/-- Posterior shrinkage factor `d_t = σ_t^2 / (α_t^2 + σ_t^2)`. -/
def posteriorShrinkage (P : GaussianGameParams) (t : Fin 2) : ℝ :=
  P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2)

/-- Posterior variance `σ̃_t^2 = (α_t^2 * σ_t^2) / (α_t^2 + σ_t^2)`. -/
def posteriorVarReal (P : GaussianGameParams) (t : Fin 2) : ℝ :=
  (P.α t ^ 2 * P.σ t ^ 2) / (P.α t ^ 2 + P.σ t ^ 2)

/-- Posterior standard deviation `σ̃_t = √((α_t^2 * σ_t^2) / (α_t^2 + σ_t^2))`. -/
def posteriorStdDev (P : GaussianGameParams) (t : Fin 2) : ℝ :=
  √(P.posteriorVarReal t)

theorem posteriorShrinkage_def (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorShrinkage t = P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2) := (rfl)

theorem posteriorVarReal_def (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorVarReal t = (P.α t ^ 2 * P.σ t ^ 2) / (P.α t ^ 2 + P.σ t ^ 2) := (rfl)

theorem posteriorStdDev_def (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorStdDev t = √(P.posteriorVarReal t) := (rfl)

theorem posteriorShrinkage_pos (P : GaussianGameParams) (t : Fin 2) :
    0 < P.posteriorShrinkage t := by
  rw [posteriorShrinkage_def]
  have hσ2 : 0 < P.σ t ^ 2 := sq_pos_of_pos (P.hσ t)
  have hα2 : 0 < P.α t ^ 2 := sq_pos_of_pos (P.hα t)
  positivity

theorem posteriorShrinkage_lt_one (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorShrinkage t < 1 := by
  rw [posteriorShrinkage_def, div_lt_one]
  · linarith [sq_pos_of_pos (P.hα t)]
  · linarith [sq_pos_of_pos (P.hα t), sq_pos_of_pos (P.hσ t)]

theorem posteriorVarReal_pos (P : GaussianGameParams) (t : Fin 2) :
    0 < P.posteriorVarReal t := by
  rw [posteriorVarReal_def]
  have hσ2 : 0 < P.σ t ^ 2 := sq_pos_of_pos (P.hσ t)
  have hα2 : 0 < P.α t ^ 2 := sq_pos_of_pos (P.hα t)
  positivity

theorem posteriorVarReal_nonneg (P : GaussianGameParams) (t : Fin 2) :
    0 ≤ P.posteriorVarReal t :=
  (P.posteriorVarReal_pos t).le

/-- Posterior variance `σ̃_t^2` as a nonnegative real `ℝ≥0`. -/
def posteriorVar (P : GaussianGameParams) (t : Fin 2) : ℝ≥0 :=
  ⟨P.posteriorVarReal t, P.posteriorVarReal_nonneg t⟩

theorem posteriorVar_def (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorVar t = ⟨P.posteriorVarReal t, P.posteriorVarReal_nonneg t⟩ := (rfl)

@[simp]
theorem coe_posteriorVar (P : GaussianGameParams) (t : Fin 2) :
    (P.posteriorVar t : ℝ) = P.posteriorVarReal t := by
  exact (rfl)

theorem posteriorVar_pos (P : GaussianGameParams) (t : Fin 2) : 0 < P.posteriorVar t :=
  Subtype.mk_lt_mk.mpr (P.posteriorVarReal_pos t)

theorem posteriorVar_ne_zero (P : GaussianGameParams) (t : Fin 2) : P.posteriorVar t ≠ 0 :=
  (P.posteriorVar_pos t).ne'

theorem posteriorStdDev_pos (P : GaussianGameParams) (t : Fin 2) :
    0 < P.posteriorStdDev t :=
  Real.sqrt_pos.mpr (P.posteriorVarReal_pos t)

@[simp]
theorem sq_posteriorStdDev (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorStdDev t ^ 2 = P.posteriorVarReal t := by
  rw [posteriorStdDev_def]
  exact Real.sq_sqrt (P.posteriorVarReal_nonneg t)

/-- Prior distribution of `Θ = (Θ_1, Θ_2) ∈ Fin 2 → ℝ`, with independent components
`Θ_t ∼ N(0, σ_t^2)`. -/
def priorMeasure (P : GaussianGameParams) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun t ↦ gaussianReal 0 (P.priorVar t)

theorem priorMeasure_def (P : GaussianGameParams) :
    P.priorMeasure = Measure.pi fun t ↦ gaussianReal 0 (P.priorVar t) := (rfl)

/-- Single-agent observation noise law `Z^{(i)} ∼ N(0, α_1^2) × N(0, α_2^2)` on `Fin 2 → ℝ`. -/
def noiseVecMeasure (P : GaussianGameParams) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun t ↦ gaussianReal 0 (P.noiseVar t)

theorem noiseVecMeasure_def (P : GaussianGameParams) :
    P.noiseVecMeasure = Measure.pi fun t ↦ gaussianReal 0 (P.noiseVar t) := (rfl)

/-- Joint distribution of all agents' observation noise vectors `Z = (Z^{(i)})_{i ∈ Fin N}`. -/
def noiseMeasure (P : GaussianGameParams) (N : ℕ) : Measure (Fin N → Fin 2 → ℝ) :=
  Measure.pi fun _ ↦ P.noiseVecMeasure

theorem noiseMeasure_def (P : GaussianGameParams) (N : ℕ) :
    P.noiseMeasure N = Measure.pi fun _ ↦ P.noiseVecMeasure := (rfl)

/-- Joint distribution of all exogenous random variables `(Θ, Z)` in the `N`-agent game. -/
def exogenousMeasure (P : GaussianGameParams) (N : ℕ) :
    Measure ((Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) :=
  P.priorMeasure.prod (P.noiseMeasure N)

theorem exogenousMeasure_def (P : GaussianGameParams) (N : ℕ) :
    P.exogenousMeasure N = P.priorMeasure.prod (P.noiseMeasure N) := (rfl)

/-- Marginal 2D Gaussian distribution of a single agent's observation `Y^{(i)} = Θ + Z^{(i)}`,
with independent components `Y^{(i)}_t ∼ N(0, σ_t^2 + α_t^2)`. -/
def obsMarginalMeasure (P : GaussianGameParams) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun t ↦ gaussianReal 0 (P.priorVar t + P.noiseVar t)

theorem obsMarginalMeasure_def (P : GaussianGameParams) :
    P.obsMarginalMeasure =
      Measure.pi fun t ↦ gaussianReal 0 (P.priorVar t + P.noiseVar t) := (rfl)

instance instIsProbabilityMeasurePriorMeasure (P : GaussianGameParams) :
    IsProbabilityMeasure P.priorMeasure := by
  rw [priorMeasure_def]
  infer_instance

instance instIsProbabilityMeasureNoiseVecMeasure (P : GaussianGameParams) :
    IsProbabilityMeasure P.noiseVecMeasure := by
  rw [noiseVecMeasure_def]
  infer_instance

instance instIsProbabilityMeasureNoiseMeasure (P : GaussianGameParams) (N : ℕ) :
    IsProbabilityMeasure (P.noiseMeasure N) := by
  rw [noiseMeasure_def]
  infer_instance

instance instIsProbabilityMeasureExogenousMeasure (P : GaussianGameParams) (N : ℕ) :
    IsProbabilityMeasure (P.exogenousMeasure N) := by
  rw [exogenousMeasure_def]
  infer_instance

instance instIsProbabilityMeasureObsMarginalMeasure (P : GaussianGameParams) :
    IsProbabilityMeasure P.obsMarginalMeasure := by
  rw [obsMarginalMeasure_def]
  infer_instance

end GaussianGameParams

/-! ### Section 4: Policies, Expected Payoffs, BNE, and Affine Strategies -/

/-- Observation vector `Y^{(i)} = Θ + Z^{(i)} ∈ Fin 2 → ℝ` of agent `i` on the exogenous
sample space `(Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)`. -/
def agentObs {N : ℕ} (i : Fin N) (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) : Fin 2 → ℝ :=
  fun t ↦ ω.1 t + ω.2 i t

theorem agentObs_def {N : ℕ} (i : Fin N) (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) :
    agentObs i ω = fun t ↦ ω.1 t + ω.2 i t := (rfl)

@[simp]
theorem agentObs_apply {N : ℕ} (i : Fin N) (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ))
    (t : Fin 2) :
    agentObs i ω t = ω.1 t + ω.2 i t := (rfl)

@[fun_prop]
theorem measurable_agentObs {N : ℕ} (i : Fin N) : Measurable (agentObs i) := by
  rw [show agentObs i = fun ω t ↦ ω.1 t + ω.2 i t from funext (agentObs_def i)]
  fun_prop

/-- A coordination policy mapping an agent's 2D observation `y^{(i)} ∈ Fin 2 → ℝ` to a task
decision in `TaskId`. -/
abbrev Policy : Type := (Fin 2 → ℝ) → TaskId

/-- A coordination strategy profile `Γ = (γ_1, ..., γ_N)` for an `N`-agent network. -/
abbrev StrategyProfile (N : ℕ) : Type := Fin N → Policy

/-- Realized action profile `(γ_1(Y^{(1)}), ..., γ_N(Y^{(N)}))` induced by a strategy profile `Γ`
at exogenous sample `ω = (Θ, Z)`. -/
def realizedActions {N : ℕ} (Γ : StrategyProfile N)
    (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) : Fin N → TaskId :=
  fun j ↦ Γ j (agentObs j ω)

theorem realizedActions_def {N : ℕ} (Γ : StrategyProfile N)
    (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) :
    realizedActions Γ ω = fun j ↦ Γ j (agentObs j ω) := (rfl)

@[simp]
theorem realizedActions_apply {N : ℕ} (Γ : StrategyProfile N)
    (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) (j : Fin N) :
    realizedActions Γ ω j = Γ j (agentObs j ω) := (rfl)

/-- Expected payoff `J_i(γ_i, Γ_{-i}) = E[V_i(γ_i(Y^{(i)}), Γ_{-i}(Y^{(-i)}), Θ)]` of agent `i`
when using policy `γ_i` against the strategy profile `Γ` of the remaining agents. -/
def expectedPayoff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (i : Fin N) (γ_i : Policy) (Γ : StrategyProfile N) : ℝ :=
  ∫ ω, localUtility G ω.1 i (γ_i (agentObs i ω)) (realizedActions Γ ω) ∂(P.exogenousMeasure N)

theorem expectedPayoff_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (i : Fin N) (γ_i : Policy) (Γ : StrategyProfile N) :
    expectedPayoff G P i γ_i Γ =
      ∫ ω, localUtility G ω.1 i (γ_i (agentObs i ω)) (realizedActions Γ ω)
        ∂(P.exogenousMeasure N) := (rfl)

/-- Because `i ∉ G.neighborFinset i`, `expectedPayoff G P i γ_i Γ` depends only on `Γ_{-i}` and
is invariant under updating `Γ` at `i`. -/
@[simp]
theorem expectedPayoff_update_self {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (i : Fin N) (γ_i γ_i' : Policy) (Γ : StrategyProfile N) :
    expectedPayoff G P i γ_i (Function.update Γ i γ_i') = expectedPayoff G P i γ_i Γ := by
  rw [expectedPayoff_def, expectedPayoff_def]
  congr with ω
  rw [localUtility_def, localUtility_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := ((G.mem_neighborFinset i j).mp hj).ne'
  simp [realizedActions_apply, hji]

/-- A strategy profile `Γ` is a Bayesian Nash Equilibrium (BNE) for the multi-task Gaussian global
game if every policy `Γ i` is measurable and no agent `i` can strictly increase its expected payoff
`J_i(γ_i, Γ_{-i})` by unilaterally deviating to another measurable policy `γ_i`. -/
def IsBayesianNashEquilibrium {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (Γ : StrategyProfile N) : Prop :=
  (∀ i, Measurable (Γ i)) ∧
    ∀ (i : Fin N) (γ_i : Policy), Measurable γ_i →
      expectedPayoff G P i γ_i Γ ≤ expectedPayoff G P i (Γ i) Γ

theorem isBayesianNashEquilibrium_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (Γ : StrategyProfile N) :
    IsBayesianNashEquilibrium G P Γ ↔
      (∀ i, Measurable (Γ i)) ∧
        ∀ (i : Fin N) (γ_i : Policy), Measurable γ_i →
          expectedPayoff G P i γ_i Γ ≤ expectedPayoff G P i (Γ i) Γ := Iff.rfl

/-- Approximate `ε`-Bayesian Nash Equilibrium for the multi-task Gaussian global game: every
policy `Γ i` is measurable and unilateral measurable deviations gain at most `ε`. -/
def IsEpsBayesianNashEquilibrium {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (ε : ℝ) (Γ : StrategyProfile N) : Prop :=
  (∀ i, Measurable (Γ i)) ∧
    ∀ (i : Fin N) (γ_i : Policy), Measurable γ_i →
      expectedPayoff G P i γ_i Γ ≤ expectedPayoff G P i (Γ i) Γ + ε

theorem isEpsBayesianNashEquilibrium_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (ε : ℝ) (Γ : StrategyProfile N) :
    IsEpsBayesianNashEquilibrium G P ε Γ ↔
      (∀ i, Measurable (Γ i)) ∧
        ∀ (i : Fin N) (γ_i : Policy), Measurable γ_i →
          expectedPayoff G P i γ_i Γ ≤ expectedPayoff G P i (Γ i) Γ + ε := Iff.rfl

/-- Bridge identifying `IsBayesianNashEquilibrium` with `GameTheory.IsNashEquilibriumOn` over the
feasible sets of measurable coordination policies. -/
theorem isBayesianNashEquilibrium_iff_isNashEquilibriumOn {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (Γ : StrategyProfile N) :
    IsBayesianNashEquilibrium G P Γ ↔
      GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ {γ : Policy | Measurable γ})
        (fun i Γ' ↦ expectedPayoff G P i (Γ' i) Γ') Γ := by
  rw [isBayesianNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff]
  refine and_congr Iff.rfl ⟨fun h i γ hγ ↦ ?_, fun h i γ hγ ↦ ?_⟩
  · simpa only [Function.update_self, expectedPayoff_update_self] using h i γ hγ
  · simpa only [Function.update_self, expectedPayoff_update_self] using h i γ hγ

/-- Bridge identifying `IsEpsBayesianNashEquilibrium` with `GameTheory.IsEpsNashEquilibriumOn`
over measurable coordination policies. -/
theorem isEpsBayesianNashEquilibrium_iff_isEpsNashEquilibriumOn {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (ε : ℝ) (Γ : StrategyProfile N) :
    IsEpsBayesianNashEquilibrium G P ε Γ ↔
      GameTheory.IsEpsNashEquilibriumOn (fun _ : Fin N ↦ {γ : Policy | Measurable γ})
        (fun i Γ' ↦ expectedPayoff G P i (Γ' i) Γ') ε Γ := by
  rw [isEpsBayesianNashEquilibrium_def, GameTheory.isEpsNashEquilibriumOn_iff]
  refine and_congr Iff.rfl ⟨fun h i γ hγ ↦ ?_, fun h i γ hγ ↦ ?_⟩
  · simpa only [Function.update_self, expectedPayoff_update_self] using h i γ hγ
  · simpa only [Function.update_self, expectedPayoff_update_self] using h i γ hγ

@[simp]
theorem isEpsBayesianNashEquilibrium_zero_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (Γ : StrategyProfile N) :
    IsEpsBayesianNashEquilibrium G P 0 Γ ↔ IsBayesianNashEquilibrium G P Γ := by
  simp [isEpsBayesianNashEquilibrium_def, isBayesianNashEquilibrium_def]

/-- An affine coordination strategy `γ(y)` parametrized by weight vector `lam ∈ Fin 2 → ℝ` and
threshold `τ ∈ ℝ`: selects `task1` if `lam_1 * y_1 + lam_2 * y_2 ≤ τ`, and `task2` otherwise. -/
def affineStrategy (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) : TaskId :=
  if lam 0 * y 0 + lam 1 * y 1 ≤ τ then task1 else task2

theorem affineStrategy_def (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    affineStrategy lam τ y =
      if lam 0 * y 0 + lam 1 * y 1 ≤ τ then task1 else task2 := (rfl)

@[simp]
theorem affineStrategy_eq_task1_iff (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    affineStrategy lam τ y = task1 ↔ lam 0 * y 0 + lam 1 * y 1 ≤ τ := by
  simp [affineStrategy]

@[simp]
theorem affineStrategy_eq_task2_iff (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    affineStrategy lam τ y = task2 ↔ τ < lam 0 * y 0 + lam 1 * y 1 := by
  simp [affineStrategy]

/-- The minimum-measurement coordination policy `γ^{min}(y)`: selects `task1` if `y_1 ≤ y_2`, and
`task2` otherwise. -/
def minStrategy (y : Fin 2 → ℝ) : TaskId :=
  if y 0 ≤ y 1 then task1 else task2

theorem minStrategy_def (y : Fin 2 → ℝ) :
    minStrategy y = if y 0 ≤ y 1 then task1 else task2 := (rfl)

@[simp]
theorem minStrategy_eq_task1_iff (y : Fin 2 → ℝ) :
    minStrategy y = task1 ↔ y 0 ≤ y 1 := by
  simp [minStrategy]

@[simp]
theorem minStrategy_eq_task2_iff (y : Fin 2 → ℝ) :
    minStrategy y = task2 ↔ y 1 < y 0 := by
  simp [minStrategy]

/-- The homogeneous minimum-measurement strategy profile `γ^{min} = (γ^{min}, ..., γ^{min})`. -/
def minProfile (N : ℕ) : StrategyProfile N :=
  fun _ ↦ minStrategy

theorem minProfile_def (N : ℕ) :
    minProfile N = fun _ ↦ minStrategy := (rfl)

@[simp]
theorem minProfile_apply (N : ℕ) (i : Fin N) :
    minProfile N i = minStrategy := (rfl)

/-- `minStrategy` is the affine coordination strategy with weight vector `lam = [1, -1]^T` and
threshold `τ = 0`. -/
theorem minStrategy_eq_affineStrategy :
    minStrategy = affineStrategy ![1, -1] 0 := by
  funext y
  rw [minStrategy_def, affineStrategy_def]
  simp only [Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, neg_one_mul]
  have h : (y 0 ≤ y 1) ↔ (y 0 + -y 1 ≤ 0) := by
    constructor <;> intro hy <;> linarith
  exact if_congr h rfl rfl

/-- Every affine coordination strategy is measurable. -/
@[fun_prop]
theorem measurable_affineStrategy (lam : Fin 2 → ℝ) (τ : ℝ) :
    Measurable (affineStrategy lam τ) := by
  rw [show affineStrategy lam τ = fun y ↦ if lam 0 * y 0 + lam 1 * y 1 ≤ τ then task1 else task2
    from funext (affineStrategy_def lam τ)]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (by fun_prop) measurable_const

/-- The minimum-measurement coordination strategy `minStrategy` is measurable. -/
@[fun_prop]
theorem measurable_minStrategy : Measurable minStrategy := by
  rw [minStrategy_eq_affineStrategy]
  exact measurable_affineStrategy ![1, -1] 0

/-! ### Section 5: Graph Density and Standard Gaussian CDF / PDF Primitives -/

/-- Density `ρ = K / N` of a `K`-regular graph on `N` agents. -/
def graphDensity (N K : ℕ) : ℝ :=
  (K : ℝ) / (N : ℝ)

theorem graphDensity_def (N K : ℕ) :
    graphDensity N K = (K : ℝ) / (N : ℝ) := (rfl)

theorem graphDensity_nonneg (N K : ℕ) : 0 ≤ graphDensity N K := by
  rw [graphDensity_def]
  positivity

theorem graphDensity_pos {N K : ℕ} (hN : 0 < N) (hK : 0 < K) : 0 < graphDensity N K := by
  rw [graphDensity_def]
  positivity

/-- The cumulative distribution function `Φ(x)` of the standard Gaussian distribution `N(0, 1)`. -/
def stdNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- The probability density function `φ(x)` of the standard Gaussian distribution `N(0, 1)`. -/
def stdNormalPdf (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = cdf (gaussianReal 0 1) x := (rfl)

theorem stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = gaussianPDFReal 0 1 x := (rfl)

/-- Closed-form expression for the standard Gaussian density `φ(x) = (√(2π))⁻¹ * exp(-x² / 2)`. -/
theorem stdNormalPdf_eq (x : ℝ) :
    stdNormalPdf x = (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2)) := by
  rw [stdNormalPdf_def]
  exact gaussianPDFReal_zero_one x

/-- The standard Gaussian density `φ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stdNormalPdf : Continuous stdNormalPdf := by
  have h : stdNormalPdf = fun x : ℝ ↦ (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2)) :=
    funext stdNormalPdf_eq
  rw [h]
  fun_prop

/-- The standard Gaussian density `φ` is measurable. -/
@[fun_prop]
theorem measurable_stdNormalPdf : Measurable stdNormalPdf :=
  continuous_stdNormalPdf.measurable

/-- The standard Gaussian density `φ(x)` is strictly positive for all `x : ℝ`. -/
theorem stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x := by
  rw [stdNormalPdf_def]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard Gaussian density `φ(x)` is nonnegative for all `x : ℝ`. -/
theorem stdNormalPdf_nonneg (x : ℝ) : 0 ≤ stdNormalPdf x := by
  rw [stdNormalPdf_def]
  exact gaussianPDFReal_nonneg 0 1 x

/-- The standard Gaussian density `φ(x)` is bounded above by `(√(2 * π))⁻¹`. -/
theorem stdNormalPdf_le_inv_sqrt_two_pi (x : ℝ) :
    stdNormalPdf x ≤ (√(2 * π))⁻¹ := by
  rw [stdNormalPdf_eq]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The standard Gaussian density `φ` is an even function: `φ(-x) = φ(x)`. -/
@[simp]
theorem stdNormalPdf_neg (x : ℝ) : stdNormalPdf (-x) = stdNormalPdf x := by
  rw [stdNormalPdf_def, stdNormalPdf_def]
  exact gaussianPDFReal_zero_neg 1 x

/-- Reflection symmetry of the standard Gaussian CDF: `Φ(-x) = 1 - Φ(x)`. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x := by
  rw [stdNormalCdf_def, stdNormalCdf_def]
  exact cdf_gaussianReal_zero_one_neg x

/-- Value of the standard Gaussian CDF at zero: `Φ(0) = 1 / 2`. -/
@[simp]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_def]
  exact cdf_gaussianReal_self 0 one_ne_zero

/-- The standard Gaussian CDF is strictly positive everywhere. -/
theorem stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x := by
  rw [stdNormalCdf_def]
  exact cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard Gaussian CDF is strictly bounded above by `1`. -/
theorem stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 := by
  rw [stdNormalCdf_def]
  exact cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- The standard Gaussian CDF is nonnegative everywhere. -/
theorem stdNormalCdf_nonneg (x : ℝ) : 0 ≤ stdNormalCdf x := by
  rw [stdNormalCdf_def]
  exact cdf_nonneg (gaussianReal 0 1) x

/-- The standard Gaussian CDF is bounded above by `1`. -/
theorem stdNormalCdf_le_one (x : ℝ) : stdNormalCdf x ≤ 1 := by
  rw [stdNormalCdf_def]
  exact cdf_le_one (gaussianReal 0 1) x

/-- The standard Gaussian CDF `Φ` is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf := by
  rw [show stdNormalCdf = cdf (gaussianReal 0 1) from funext stdNormalCdf_def]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard Gaussian CDF `Φ` is monotone on `ℝ`. -/
theorem monotone_stdNormalCdf : Monotone stdNormalCdf :=
  strictMono_stdNormalCdf.monotone

/-- The standard Gaussian CDF `Φ` has derivative `φ(x)` at every `x : ℝ`. -/
theorem hasDerivAt_stdNormalCdf (x : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf x) x := by
  rw [show stdNormalCdf = cdf (gaussianReal 0 1) from funext stdNormalCdf_def, stdNormalPdf_def]
  exact hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- The standard Gaussian CDF `Φ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCdf x).continuousAt

/-- The standard Gaussian CDF `Φ` is measurable. -/
@[fun_prop]
theorem measurable_stdNormalCdf : Measurable stdNormalCdf :=
  continuous_stdNormalCdf.measurable

/-- `stdNormalCdf` is integrable with respect to any Gaussian measure `gaussianReal μ v`. -/
theorem integrable_stdNormalCdf_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable stdNormalCdf (gaussianReal μ v) :=
  Integrable.of_mem_Icc 0 1 measurable_stdNormalCdf.aemeasurable
    (ae_of_all _ fun x ↦ ⟨stdNormalCdf_nonneg x, stdNormalCdf_le_one x⟩)

/-- `x ↦ stdNormalCdf (-x)` is integrable with respect to any Gaussian measure
`gaussianReal μ v`. -/
theorem integrable_stdNormalCdf_neg_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ stdNormalCdf (-x)) (gaussianReal μ v) :=
  Integrable.of_mem_Icc 0 1 (measurable_stdNormalCdf.comp measurable_neg).aemeasurable
    (ae_of_all _ fun x ↦ ⟨stdNormalCdf_nonneg (-x), stdNormalCdf_le_one (-x)⟩)

/-- `w ↦ stdNormalCdf (m - w)` is integrable under any Gaussian measure `gaussianReal μ v`. -/
theorem integrable_stdNormalCdf_sub_gaussianReal (m μ : ℝ) (v : ℝ≥0) :
    Integrable (fun w ↦ stdNormalCdf (m - w)) (gaussianReal μ v) :=
  Integrable.of_mem_Icc 0 1
    (measurable_stdNormalCdf.comp (measurable_const.sub measurable_id)).aemeasurable
    (ae_of_all _ fun w ↦ ⟨stdNormalCdf_nonneg (m - w), stdNormalCdf_le_one (m - w)⟩)

end Papers.arxiv_2212_10968
