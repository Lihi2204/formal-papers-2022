module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v2),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_00179.CesaroMatrix
public import Papers.arxiv_2201_00179.ShapleySaddle

/-!
# Zero-Sum Two-Person Perfect Information Semi-Markov Games under Limiting Ratio Average Payoff

This module formalizes Section 2 (*Preliminaries*, lines 163–223) and Section 3 (*Results*,
Theorem 1, lines 224–388) of Sagnik Sinha and Kushal Guha Bakshi, *On Zero-Sum Two Person
Perfect Information Semi-Markov Games* (`arXiv:2201.00179v2`,
`main.tex`):

1. **Finite zero-sum two-person semi-Markov games and strategy hierarchy (Section 2.1,
   lines 164–177)**:
   * `Papers.arxiv_2201_00179.FiniteSemiMarkovGame`: a finite zero-sum two-person semi-Markov
     game $\Gamma = \langle S, \{A(s)\}_{s \in S}, \{B(s)\}_{s \in S}, q, P, r \rangle$ with
     transition probabilities $q(s' \mid s, i, j)$, nonnegative conditional transition-time means
     $\mu_{ij}^{s s'} = \int_0^\infty t\,dP_{ij}^{s s'}(t) \ge 0$, strictly positive expected
     sojourn times
     $\bar{\tau}(s, i, j) = \sum_{s' \in S} q(s' \mid s, i, j) \mu_{ij}^{s s'} > 0$
     (line 183), and immediate rewards $r(s, i, j)$.
   * Decision-epoch histories and the complete hierarchy of strategy spaces: behavioural
     strategies $\Pi_1, \Pi_2$ (`BehavioralStrategyI`, `BehavioralStrategyII`, line 168),
     semi-Markov strategies (`SemiMarkovStrategyI`, `SemiMarkovStrategyII`, line 169), stationary
     strategies $F_1, F_2$ (`StationaryStrategyI`, `StationaryStrategyII`, line 170), pure
     stationary strategies $F_1^s, F_2^s$ (`PureStationaryStrategyI`, `PureStationaryStrategyII`,
     line 171), semi-stationary strategies $\xi_1, \xi_2$ (`SemiStationaryStrategyI`,
     `SemiStationaryStrategyII`, line 172), and pure semi-stationary strategies
     $\xi_1^{sp}, \xi_2^{sp}$ (`PureSemiStationaryStrategyI`, `PureSemiStationaryStrategyII`,
     line 172).
   * **Definition 1** (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.IsPerfectInformation`,
     lines 173–177): partition $S = S_1 \cup S_2$ with $S_1 \cap S_2 = \emptyset$, $|B(s)| = 1$
     on $S_1$, and $|A(s)| = 1$ on $S_2$.
2. **Stationary transition matrix $Q(f, g)$, limiting ratio average payoff $\phi(s, f, g)$, and
   game value (Section 2.2, lines 178–223)**:
   * **Definition 2** (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.transitionMatrix`,
     lines 184–185): $Q(f, g) = [q(s' \mid s, f, g)]_{s, s' \in S}$ where
     $q(s' \mid s, f, g) =
     \sum_{i \in A(s)} \sum_{j \in B(s)} q(s' \mid s, i, j) f(s, i) g(s, j)$,
     together with row-stochasticity (`isStochasticMatrix_transitionMatrix`).
   * Decision-epoch expectations $r^m(s, f, g) = [Q^{m-1}(f, g) r(f, g)](s)$ (`epochReward`,
     lines 194–198) and $\bar{\tau}^m(s, f, g) = [Q^{m-1}(f, g) \bar{\tau}(f, g)](s)$
     (`epochSojourn`, lines 200–204).
   * Limiting ratio average (undiscounted) payoff
     $\phi(s, f, g) = \liminf_{n \to \infty}
     \frac{\sum_{m=1}^n r^m(s, f, g)}{\sum_{m=1}^n \bar{\tau}^m(s, f, g)}$
     (`limitingRatioPayoff`, line 189) and its exact Cesàro ratio evaluation
     $\phi(s, f, g) = \frac{[Q^*(f, g) r(f, g)](s)}{[Q^*(f, g) \bar{\tau}(f, g)](s)}$
     (`cesaroRatioPayoff`, `limitingRatioPayoff_eq_cesaroRatioPayoff`, lines 205–221).
   * **Definition 3** (`IsOptimalPureSemiStationaryPair`, lines 222–223, 229–237, 386–388):
     value vector and optimal pure semi-stationary strategy pair.
3. **Theorem 1 and $2 \times 2$ submatrix analysis (Section 3, lines 224–388)**:
   * Under the separable Cesàro decomposition of equation (256) (`HasSeparableCesaroLimit`),
     every $2 \times 2$ submatrix of the pure stationary payoff matrix $A(s)$ has a pure saddle
     point (`hasTwoByTwoSaddlePoint_purePayoffMatrix`), and by Shapley's Theorem 2.1
     (`ShapleySaddle.lean`) every initial state $s \in S$ admits a pure saddle point, yielding a
     value vector and an optimal pure semi-stationary strategy pair
     (`exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit`, Theorem 1,
     ).

## Main declarations

* `Papers.arxiv_2201_00179.AdmissibleTriplet`,
  `Papers.arxiv_2201_00179.admissibleTripletEquivSigma`,
  `Papers.arxiv_2201_00179.sum_admissibleTriplet`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.ofExpectedSojourn`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.IsPerfectInformation`.
* `Papers.arxiv_2201_00179.StationaryStrategyI`,
  `Papers.arxiv_2201_00179.StationaryStrategyII`,
  `Papers.arxiv_2201_00179.PureStationaryStrategyI`,
  `Papers.arxiv_2201_00179.PureStationaryStrategyII`,
  `Papers.arxiv_2201_00179.SemiStationaryStrategyI`,
  `Papers.arxiv_2201_00179.SemiStationaryStrategyII`,
  `Papers.arxiv_2201_00179.PureSemiStationaryStrategyI`,
  `Papers.arxiv_2201_00179.PureSemiStationaryStrategyII`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.transitionMatrix`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.isStochasticMatrix_transitionMatrix`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.limitingRatioPayoff`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.cesaroRatioPayoff`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.limitingRatioPayoff_eq_cesaroRatioPayoff`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.purePayoffMatrix`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.HasSeparableCesaroLimit`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.hasTwoByTwoSaddlePoint_purePayoffMatrix`,
  `FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit`
  (in `Papers.arxiv_2201_00179`).

## Source correspondence

* `main.tex`:
  * Section 2.1, finite zero-sum two-person SMG and strategy classes (lines 164–172):
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame`,
    `Papers.arxiv_2201_00179.AdmissibleTriplet`,
    `Papers.arxiv_2201_00179.History`,
    `Papers.arxiv_2201_00179.BehavioralStrategyI`,
    `Papers.arxiv_2201_00179.BehavioralStrategyII`,
    `Papers.arxiv_2201_00179.SemiMarkovStrategyI`,
    `Papers.arxiv_2201_00179.SemiMarkovStrategyII`,
    `Papers.arxiv_2201_00179.StationaryStrategyI`,
    `Papers.arxiv_2201_00179.StationaryStrategyII`,
    `Papers.arxiv_2201_00179.PureStationaryStrategyI`,
    `Papers.arxiv_2201_00179.PureStationaryStrategyII`,
    `Papers.arxiv_2201_00179.SemiStationaryStrategyI`,
    `Papers.arxiv_2201_00179.SemiStationaryStrategyII`,
    `Papers.arxiv_2201_00179.PureSemiStationaryStrategyI`,
    `Papers.arxiv_2201_00179.PureSemiStationaryStrategyII`.
  * Definition 1, PISMG (lines 173–177):
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.IsPerfectInformation`.
  * Section 2.2 & Definition 2, transition matrix $Q(f, g)$ and limiting ratio average payoff
    $\phi(s, f, g)$ (lines 178–221):
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.expectedSojourn`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.transitionMatrix`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.stationaryReward`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.stationarySojourn`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.epochReward`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.epochSojourn`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.limitingRatioPayoff`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.cesaroRatioPayoff`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.limitingRatioPayoff_eq_cesaroRatioPayoff`.
  * Definition 3, value vector and optimal strategy pair (lines 222–223):
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.IsOptimalPureSemiStationaryPair`.
  * Section 3, Theorem 1 (, lines 225–388):
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.HasSeparableCesaroLimit`,
    `FiniteSemiMarkovGame.purePayoffMatrix_eq_cesaroSeparableRatioMatrix`,
    `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.hasTwoByTwoSaddlePoint_purePayoffMatrix`,
    `FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit`.

## Formalization notes

In the proof of Theorem 1 (`main.tex`, line 256,
`arXiv:2201.00179v2`), the Cesàro limiting probabilities $q^*(t \mid s, f, g)$ for $t \in S_1$
and $q^*(v \mid s, f, g)$ for $v \in S_2$ are written as $q^*(t \mid s, f_{i.})$ and
$q^*(v \mid s, g_{.j})$, assuming that the limiting visits to Player I's states depend only on
$f_{i.}$ and the limiting visits to Player II's states depend only on $g_{.j}$. While the one-step
transition probabilities $q(s' \mid s, f, g)$ of a PISMG decouple by state owner, the Cesàro
limit $Q^*(f, g)$ of a multichain/coupled Markov chain can couple $f$ and $g$, and when
$|S_1| \ge 2$ a $2 \times 2$ submatrix of $A(s)$ that varies Player I's actions across two states
simultaneously can fail to have a pure saddle point. The explicit 3-state counterexample lives in
`Papers/arxiv_2201_00179/ThreeStateCounterexample.lean`
(`Papers.arxiv_2201_00179.threeStateCounterexamplePISMG`,
`Papers.arxiv_2201_00179.not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG`). See
`Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Finite Zero-Sum Two-Person Semi-Markov Games (Section 2.1, lines 164–167, 183) -/

section FiniteSemiMarkovGame

/-- The set $K = \{(s, i, j) : s \in S, i \in A(s), j \in B(s)\}$ of admissible state-action
triplets (`main.tex`, line 165). -/
@[ext]
structure AdmissibleTriplet (S : Type*) (A B : S → Type*) where
  /-- Current state $s \in S$. -/
  state : S
  /-- Player I action $i \in A(s)$. -/
  actI : A state
  /-- Player II action $j \in B(s)$. -/
  actII : B state

/-- Equivalence between `AdmissibleTriplet S A B` and the dependent sum
$\Sigma_{s \in S} A(s) \times B(s)$. -/
def admissibleTripletEquivSigma {S : Type*} {A B : S → Type*} :
    AdmissibleTriplet S A B ≃ Σ s : S, A s × B s where
  toFun t := ⟨t.state, t.actI, t.actII⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv | ⟨_, _, _⟩ => rfl
  right_inv | ⟨_, _, _⟩ => rfl

@[simp, grind =]
theorem admissibleTripletEquivSigma_apply {S : Type*} {A B : S → Type*}
    (t : AdmissibleTriplet S A B) :
    admissibleTripletEquivSigma t = ⟨t.state, t.actI, t.actII⟩ := by
  rfl

@[simp, grind =]
theorem admissibleTripletEquivSigma_symm_apply {S : Type*} {A B : S → Type*}
    (p : Σ s : S, A s × B s) :
    admissibleTripletEquivSigma.symm p = ⟨p.1, p.2.1, p.2.2⟩ := by
  rfl

instance instFintypeAdmissibleTriplet {S : Type*} [Fintype S] {A B : S → Type*}
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] :
    Fintype (AdmissibleTriplet S A B) :=
  Fintype.ofEquiv (Σ s : S, A s × B s) admissibleTripletEquivSigma.symm

instance instDecidableEqAdmissibleTriplet {S : Type*} [DecidableEq S] {A B : S → Type*}
    [∀ s, DecidableEq (A s)] [∀ s, DecidableEq (B s)] :
    DecidableEq (AdmissibleTriplet S A B) :=
  admissibleTripletEquivSigma.decidableEq

/-- Sum over all admissible state-action triplets decomposed by state and action pairs. -/
theorem sum_admissibleTriplet {S : Type*} [Fintype S] {A B : S → Type*}
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] {M : Type*} [AddCommMonoid M]
    (f : AdmissibleTriplet S A B → M) :
    ∑ t : AdmissibleTriplet S A B, f t =
      ∑ s : S, ∑ i : A s, ∑ j : B s, f ⟨s, i, j⟩ := by
  rw [Fintype.sum_equiv admissibleTripletEquivSigma f
    (fun p ↦ f ⟨p.1, p.2.1, p.2.2⟩) (fun t ↦ by cases t; rfl)]
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]

/-- A finite zero-sum two-person semi-Markov game
$\Gamma = \langle S, \{A(s)\}_{s \in S}, \{B(s)\}_{s \in S}, q, P, r \rangle$
(`main.tex`, Section 2.1, lines 165–167 and 183):
* `transitionProb s i j s'` is the transition law $q(s' \mid s, i, j) \ge 0$ with
  $\sum_{s' \in S} q(s' \mid s, i, j) = 1$,
* `condSojournMean s i j s'` is the conditional expected transition time
  $\int_0^\infty t\,dP_{ij}^{s s'}(t) \ge 0$ from state $s$ to state $s'$ under action pair
  $(i, j)$, such that
  $\bar{\tau}(s, i, j) = \sum_{s' \in S} q(s' \mid s, i, j) \mu_{ij}^{s s'} > 0$,
* `reward s i j` is the immediate expected reward $r(s, i, j)$ to Player I (and $-r(s, i, j)$ to
  Player II). -/
structure FiniteSemiMarkovGame (S : Type*) [Fintype S] (A B : S → Type*) where
  /-- One-step transition probability $q(s' \mid s, i, j)$. -/
  transitionProb : ∀ s : S, A s → B s → S → ℝ
  /-- Nonnegativity $q(s' \mid s, i, j) \ge 0$ of transition probabilities. -/
  transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s'
  /-- Normalization $\sum_{s' \in S} q(s' \mid s, i, j) = 1$ of transition probabilities. -/
  sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1
  /-- Conditional expected transition time $\int_0^\infty t\,dP_{ij}^{s s'}(t)$
  on $[0, \infty)$. -/
  condSojournMean : ∀ s : S, A s → B s → S → ℝ
  /-- Nonnegativity $\int_0^\infty t\,dP_{ij}^{s s'}(t) \ge 0$ of transition times. -/
  condSojournMean_nonneg : ∀ s i j s', 0 ≤ condSojournMean s i j s'
  /-- Strict positivity $\bar{\tau}(s, i, j) =
  \sum_{s' \in S} q(s' \mid s, i, j) \int_0^\infty t\,dP_{ij}^{s s'}(t) > 0$
  of expected sojourn times. -/
  sum_transitionProb_mul_condSojournMean_pos : ∀ s i j,
    0 < ∑ s' : S, transitionProb s i j s' * condSojournMean s i j s'
  /-- Immediate expected reward $r(s, i, j)$ for Player I. -/
  reward : ∀ s : S, A s → B s → ℝ

namespace FiniteSemiMarkovGame

variable {S : Type*} [Fintype S] {A B : S → Type*}

/-- Immediate expected reward $-r(s, i, j)$ for Player II in the zero-sum game $\Gamma$
(line 165). -/
def playerTwoReward (Γ : FiniteSemiMarkovGame S A B) (s : S) (i : A s) (j : B s) : ℝ :=
  -Γ.reward s i j

@[simp, grind =]
theorem playerTwoReward_apply (Γ : FiniteSemiMarkovGame S A B) (s : S) (i : A s) (j : B s) :
    Γ.playerTwoReward s i j = -Γ.reward s i j := by
  rfl

/-- Expected sojourn time $\bar{\tau}(s, i, j) = \sum_{s' \in S} q(s' \mid s, i, j)
\int_0^\infty t\,dP_{ij}^{s s'}(t)$ in state $s$ under action pair $(i, j) \in A(s) \times B(s)$
(`main.tex`, line 183). -/
def expectedSojourn (Γ : FiniteSemiMarkovGame S A B) (s : S) (i : A s) (j : B s) : ℝ :=
  ∑ s' : S, Γ.transitionProb s i j s' * Γ.condSojournMean s i j s'

theorem expectedSojourn_def (Γ : FiniteSemiMarkovGame S A B) (s : S) (i : A s) (j : B s) :
    Γ.expectedSojourn s i j =
      ∑ s' : S, Γ.transitionProb s i j s' * Γ.condSojournMean s i j s' := by
  rfl

/-- For every state $s \in S$ and action pair $(i, j) \in A(s) \times B(s)$, the expected sojourn
time $\bar{\tau}(s, i, j)$ is strictly positive. -/
theorem expectedSojourn_pos (Γ : FiniteSemiMarkovGame S A B) (s : S) (i : A s) (j : B s) :
    0 < Γ.expectedSojourn s i j :=
  Γ.sum_transitionProb_mul_condSojournMean_pos s i j

/-- Construct a `FiniteSemiMarkovGame` directly from cell data $(r, q, \bar{\tau})$ as in the
tabular representation of Section 5 (`main.tex`, lines 406–440),
where the conditional transition-time mean equals $\bar{\tau}(s, i, j) > 0$. -/
def ofExpectedSojourn
    (transitionProb : ∀ s : S, A s → B s → S → ℝ)
    (transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s')
    (sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1)
    (sojourn : ∀ s : S, A s → B s → ℝ)
    (sojourn_pos : ∀ s i j, 0 < sojourn s i j)
    (reward : ∀ s : S, A s → B s → ℝ) :
    FiniteSemiMarkovGame S A B where
  transitionProb := transitionProb
  transitionProb_nonneg := transitionProb_nonneg
  sum_transitionProb := sum_transitionProb
  condSojournMean s i j _ := sojourn s i j
  condSojournMean_nonneg s i j _ := (sojourn_pos s i j).le
  sum_transitionProb_mul_condSojournMean_pos s i j := by
    simpa only [← sum_mul, sum_transitionProb, one_mul] using sojourn_pos s i j
  reward := reward

@[simp, grind =]
theorem transitionProb_ofExpectedSojourn
    (transitionProb : ∀ s : S, A s → B s → S → ℝ)
    (transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s')
    (sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1)
    (sojourn : ∀ s : S, A s → B s → ℝ)
    (sojourn_pos : ∀ s i j, 0 < sojourn s i j)
    (reward : ∀ s : S, A s → B s → ℝ)
    (s : S) (i : A s) (j : B s) (s' : S) :
    (ofExpectedSojourn transitionProb transitionProb_nonneg sum_transitionProb
      sojourn sojourn_pos reward).transitionProb s i j s' = transitionProb s i j s' := by
  rfl

@[simp, grind =]
theorem condSojournMean_ofExpectedSojourn
    (transitionProb : ∀ s : S, A s → B s → S → ℝ)
    (transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s')
    (sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1)
    (sojourn : ∀ s : S, A s → B s → ℝ)
    (sojourn_pos : ∀ s i j, 0 < sojourn s i j)
    (reward : ∀ s : S, A s → B s → ℝ)
    (s : S) (i : A s) (j : B s) (s' : S) :
    (ofExpectedSojourn transitionProb transitionProb_nonneg sum_transitionProb
      sojourn sojourn_pos reward).condSojournMean s i j s' = sojourn s i j := by
  rfl

@[simp, grind =]
theorem expectedSojourn_ofExpectedSojourn
    (transitionProb : ∀ s : S, A s → B s → S → ℝ)
    (transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s')
    (sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1)
    (sojourn : ∀ s : S, A s → B s → ℝ)
    (sojourn_pos : ∀ s i j, 0 < sojourn s i j)
    (reward : ∀ s : S, A s → B s → ℝ)
    (s : S) (i : A s) (j : B s) :
    (ofExpectedSojourn transitionProb transitionProb_nonneg sum_transitionProb
      sojourn sojourn_pos reward).expectedSojourn s i j = sojourn s i j := by
  simp only [expectedSojourn, ofExpectedSojourn, ← sum_mul, sum_transitionProb, one_mul]

@[simp, grind =]
theorem reward_ofExpectedSojourn
    (transitionProb : ∀ s : S, A s → B s → S → ℝ)
    (transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s')
    (sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1)
    (sojourn : ∀ s : S, A s → B s → ℝ)
    (sojourn_pos : ∀ s i j, 0 < sojourn s i j)
    (reward : ∀ s : S, A s → B s → ℝ)
    (s : S) (i : A s) (j : B s) :
    (ofExpectedSojourn transitionProb transitionProb_nonneg sum_transitionProb
      sojourn sojourn_pos reward).reward s i j = reward s i j := by
  rfl

end FiniteSemiMarkovGame

end FiniteSemiMarkovGame

/-! ### 2. Strategy Hierarchy and Definition 1 (PISMG) (Section 2.1, lines 168–177) -/

section StrategiesAndPISMG

variable (S : Type*) (A B : S → Type*)

/-- A finite history $hist_n = (s_1, a_1, b_1, \dots, s_{n-1}, a_{n-1}, b_{n-1}, s_n)$ up to the
$(n + 1)$-st decision epoch (`main.tex`, line 168). -/
structure History (n : ℕ) where
  /-- Initial state $s_1 \in S$ at the first decision epoch. -/
  initState : S
  /-- Realized state-action triplets $(s_k, a_k, b_k) \in K$ at previous decision epochs. -/
  steps : Fin n → AdmissibleTriplet S A B
  /-- Current state $s_{n+1} \in S$ at the current decision epoch. -/
  currState : S

/-- A **behavioural strategy** $\pi_1 = \{(\pi_1)_n(\cdot \mid hist_n)\}_{n=1}^\infty \in \Pi_1$
for Player I (`main.tex`, line 168), associating with each decision
epoch $n$ and history $hist_n$ a probability distribution on $A(s_n)$. -/
structure BehavioralStrategyI [∀ s, Fintype (A s)] where
  /-- Action probability $(\pi_1)_n(i \mid hist_n)$ assigned to action $i \in A(s_n)$. -/
  prob : ∀ (n : ℕ) (h : History S A B n), A h.currState → ℝ
  /-- Nonnegativity of action probabilities. -/
  prob_nonneg : ∀ n h i, 0 ≤ prob n h i
  /-- Normalization $\sum_{i \in A(s_n)} (\pi_1)_n(i \mid hist_n) = 1$. -/
  sum_prob : ∀ n h, ∑ i : A h.currState, prob n h i = 1

/-- A **behavioural strategy** $\pi_2 = \{(\pi_2)_n(\cdot \mid hist_n)\}_{n=1}^\infty \in \Pi_2$
for Player II (`main.tex`, line 168). -/
structure BehavioralStrategyII [∀ s, Fintype (B s)] where
  /-- Action probability $(\pi_2)_n(j \mid hist_n)$ assigned to action $j \in B(s_n)$. -/
  prob : ∀ (n : ℕ) (h : History S A B n), B h.currState → ℝ
  /-- Nonnegativity of action probabilities. -/
  prob_nonneg : ∀ n h j, 0 ≤ prob n h j
  /-- Normalization $\sum_{j \in B(s_n)} (\pi_2)_n(j \mid hist_n) = 1$. -/
  sum_prob : ∀ n h, ∑ j : B h.currState, prob n h j = 1

/-- A **semi-Markov strategy** $f = \{f_n\}_{n=1}^\infty$ for Player I, where each $f_n$
depends on the initial state $s_1$, the current state $s_n$, and the decision epoch $n$
(`main.tex`, line 169). -/
structure SemiMarkovStrategyI [∀ s, Fintype (A s)] where
  /-- Probability $f_n(s_1, s_n, i)$ of choosing action $i \in A(s_n)$ at epoch $n$ starting from
  initial state $s_1$. -/
  prob : ℕ → S → ∀ s : S, A s → ℝ
  /-- Nonnegativity of action probabilities. -/
  prob_nonneg : ∀ n s₁ s i, 0 ≤ prob n s₁ s i
  /-- Normalization $\sum_{i \in A(s)} f_n(s_1, s, i) = 1$. -/
  sum_prob : ∀ n s₁ s, ∑ i : A s, prob n s₁ s i = 1

/-- A **semi-Markov strategy** $g = \{g_n\}_{n=1}^\infty$ for Player II
(`main.tex`, line 169). -/
structure SemiMarkovStrategyII [∀ s, Fintype (B s)] where
  /-- Probability $g_n(s_1, s_n, j)$ of choosing action $j \in B(s_n)$ at epoch $n$ starting from
  initial state $s_1$. -/
  prob : ℕ → S → ∀ s : S, B s → ℝ
  /-- Nonnegativity of action probabilities. -/
  prob_nonneg : ∀ n s₁ s j, 0 ≤ prob n s₁ s j
  /-- Normalization $\sum_{j \in B(s)} g_n(s_1, s, j) = 1$. -/
  sum_prob : ∀ n s₁ s, ∑ j : B s, prob n s₁ s j = 1

/-- A **stationary strategy** $f = (f(s))_{s \in S} \in F_1$ for Player I, assigning to each state
$s \in S$ a probability distribution $f(s, \cdot)$ on $A(s)$
(`main.tex`, line 170). -/
@[ext]
structure StationaryStrategyI [∀ s, Fintype (A s)] where
  /-- Probability $f(s, i)$ of choosing action $i \in A(s)$ in state $s$. -/
  prob : ∀ s : S, A s → ℝ
  /-- Nonnegativity $f(s, i) \ge 0$. -/
  prob_nonneg : ∀ s i, 0 ≤ prob s i
  /-- Normalization $\sum_{i \in A(s)} f(s, i) = 1$. -/
  sum_prob : ∀ s, ∑ i : A s, prob s i = 1

/-- A **stationary strategy** $g = (g(s))_{s \in S} \in F_2$ for Player II, assigning to each
state $s \in S$ a probability distribution $g(s, \cdot)$ on $B(s)$
(`main.tex`, line 170). -/
@[ext]
structure StationaryStrategyII [∀ s, Fintype (B s)] where
  /-- Probability $g(s, j)$ of choosing action $j \in B(s)$ in state $s$. -/
  prob : ∀ s : S, B s → ℝ
  /-- Nonnegativity $g(s, j) \ge 0$. -/
  prob_nonneg : ∀ s j, 0 ≤ prob s j
  /-- Normalization $\sum_{j \in B(s)} g(s, j) = 1$. -/
  sum_prob : ∀ s, ∑ j : B s, prob s j = 1

/-- A **pure stationary strategy** $f \in F_1^s$ for Player I selects a particular action
$f(s) \in A(s)$ with probability $1$ in each state $s \in S$
(`main.tex`, line 171). -/
abbrev PureStationaryStrategyI : Type _ :=
  ∀ s : S, A s

/-- A **pure stationary strategy** $g \in F_2^s$ for Player II selects a particular action
$g(s) \in B(s)$ with probability $1$ in each state $s \in S$
(`main.tex`, line 171). -/
abbrev PureStationaryStrategyII : Type _ :=
  ∀ s : S, B s

/-- A **semi-stationary strategy** $f^* \in \xi_1$ for Player I is a semi-Markov strategy
independent of the decision epoch $n$, assigning to each initial state $s_1 \in S$ a stationary
strategy $f^*(s_1) \in F_1$ (`main.tex`, line 172). -/
abbrev SemiStationaryStrategyI [∀ s, Fintype (A s)] : Type _ :=
  S → StationaryStrategyI S A

/-- A **semi-stationary strategy** $g^* \in \xi_2$ for Player II
(`main.tex`, line 172). -/
abbrev SemiStationaryStrategyII [∀ s, Fintype (B s)] : Type _ :=
  S → StationaryStrategyII S B

/-- A **pure semi-stationary strategy** $f^* = (f_s)_{s \in S} \in \xi_1^{sp}$ for Player I
assigns to each initial state $s_1 \in S$ a pure stationary strategy $f_{s_1} \in F_1^s$
(`main.tex`, lines 172 and 387). -/
abbrev PureSemiStationaryStrategyI : Type _ :=
  S → PureStationaryStrategyI S A

/-- A **pure semi-stationary strategy** $g^* = (g_s)_{s \in S} \in \xi_2^{sp}$ for Player II
(`main.tex`, lines 172 and 387). -/
abbrev PureSemiStationaryStrategyII : Type _ :=
  S → PureStationaryStrategyII S B

variable {S A B}

/-- Canonical embedding of a pure stationary strategy $f_0 \in F_1^s$ into $F_1$, placing
probability $1$ on $f_0(s)$ in each state $s \in S$ (line 171). -/
def PureStationaryStrategyI.toStationary [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (f₀ : PureStationaryStrategyI S A) : StationaryStrategyI S A where
  prob s i := if i = f₀ s then 1 else 0
  prob_nonneg s i := by split_ifs <;> positivity
  sum_prob s := by simp

@[simp, grind =]
theorem PureStationaryStrategyI.toStationary_prob [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (f₀ : PureStationaryStrategyI S A) (s : S) (i : A s) :
    (PureStationaryStrategyI.toStationary f₀).prob s i = if i = f₀ s then 1 else 0 := by
  rfl

/-- Canonical embedding of a pure stationary strategy $g_0 \in F_2^s$ into $F_2$, placing
probability $1$ on $g_0(s)$ in each state $s \in S$ (line 171). -/
def PureStationaryStrategyII.toStationary [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
    (g₀ : PureStationaryStrategyII S B) : StationaryStrategyII S B where
  prob s j := if j = g₀ s then 1 else 0
  prob_nonneg s j := by split_ifs <;> positivity
  sum_prob s := by simp

@[simp, grind =]
theorem PureStationaryStrategyII.toStationary_prob [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
    (g₀ : PureStationaryStrategyII S B) (s : S) (j : B s) :
    (PureStationaryStrategyII.toStationary g₀).prob s j = if j = g₀ s then 1 else 0 := by
  rfl

/-- Embedding of a pure semi-stationary strategy $f^* \in \xi_1^{sp}$ into $\xi_1$. -/
def PureSemiStationaryStrategyI.toSemiStationary [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (fstar : PureSemiStationaryStrategyI S A) : SemiStationaryStrategyI S A :=
  fun s₁ ↦ PureStationaryStrategyI.toStationary (fstar s₁)

@[simp, grind =]
theorem PureSemiStationaryStrategyI.toSemiStationary_apply
    [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (fstar : PureSemiStationaryStrategyI S A) (s₁ : S) :
    PureSemiStationaryStrategyI.toSemiStationary fstar s₁ =
      PureStationaryStrategyI.toStationary (fstar s₁) := by
  rfl

/-- Embedding of a pure semi-stationary strategy $g^* \in \xi_2^{sp}$ into $\xi_2$. -/
def PureSemiStationaryStrategyII.toSemiStationary [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
    (gstar : PureSemiStationaryStrategyII S B) : SemiStationaryStrategyII S B :=
  fun s₁ ↦ PureStationaryStrategyII.toStationary (gstar s₁)

@[simp, grind =]
theorem PureSemiStationaryStrategyII.toSemiStationary_apply
    [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
    (gstar : PureSemiStationaryStrategyII S B) (s₁ : S) :
    PureSemiStationaryStrategyII.toSemiStationary gstar s₁ =
      PureStationaryStrategyII.toStationary (gstar s₁) := by
  rfl

/-- Embedding of a semi-stationary strategy $f^* \in \xi_1$ into semi-Markov strategies
(independent of the decision epoch $n$, line 172). -/
def SemiStationaryStrategyI.toSemiMarkov [∀ s, Fintype (A s)]
    (fstar : SemiStationaryStrategyI S A) : SemiMarkovStrategyI S A where
  prob _ s₁ s i := (fstar s₁).prob s i
  prob_nonneg _ s₁ s i := (fstar s₁).prob_nonneg s i
  sum_prob _ s₁ s := (fstar s₁).sum_prob s

@[simp, grind =]
theorem SemiStationaryStrategyI.toSemiMarkov_prob [∀ s, Fintype (A s)]
    (fstar : SemiStationaryStrategyI S A) (n : ℕ) (s₁ s : S) (i : A s) :
    (SemiStationaryStrategyI.toSemiMarkov fstar).prob n s₁ s i = (fstar s₁).prob s i := by
  rfl

/-- Embedding of a semi-stationary strategy $g^* \in \xi_2$ into semi-Markov strategies
(independent of the decision epoch $n$, line 172). -/
def SemiStationaryStrategyII.toSemiMarkov [∀ s, Fintype (B s)]
    (gstar : SemiStationaryStrategyII S B) : SemiMarkovStrategyII S B where
  prob _ s₁ s j := (gstar s₁).prob s j
  prob_nonneg _ s₁ s j := (gstar s₁).prob_nonneg s j
  sum_prob _ s₁ s := (gstar s₁).sum_prob s

@[simp, grind =]
theorem SemiStationaryStrategyII.toSemiMarkov_prob [∀ s, Fintype (B s)]
    (gstar : SemiStationaryStrategyII S B) (n : ℕ) (s₁ s : S) (j : B s) :
    (SemiStationaryStrategyII.toSemiMarkov gstar).prob n s₁ s j = (gstar s₁).prob s j := by
  rfl

/-- Embedding of a semi-Markov strategy $f$ for Player I into behavioural strategies $\Pi_1$
(line 169). -/
def SemiMarkovStrategyI.toBehavioral (B : S → Type*) [∀ s, Fintype (A s)]
    (f : SemiMarkovStrategyI S A) : BehavioralStrategyI S A B where
  prob n h i := f.prob n h.initState h.currState i
  prob_nonneg n h i := f.prob_nonneg n h.initState h.currState i
  sum_prob n h := f.sum_prob n h.initState h.currState

@[simp, grind =]
theorem SemiMarkovStrategyI.toBehavioral_prob (B : S → Type*) [∀ s, Fintype (A s)]
    (f : SemiMarkovStrategyI S A) (n : ℕ) (h : History S A B n) (i : A h.currState) :
    (f.toBehavioral B).prob n h i = f.prob n h.initState h.currState i := by
  rfl

/-- Embedding of a semi-Markov strategy $g$ for Player II into behavioural strategies $\Pi_2$
(line 169). -/
def SemiMarkovStrategyII.toBehavioral (A : S → Type*) [∀ s, Fintype (B s)]
    (g : SemiMarkovStrategyII S B) : BehavioralStrategyII S A B where
  prob n h j := g.prob n h.initState h.currState j
  prob_nonneg n h j := g.prob_nonneg n h.initState h.currState j
  sum_prob n h := g.sum_prob n h.initState h.currState

@[simp, grind =]
theorem SemiMarkovStrategyII.toBehavioral_prob (A : S → Type*) [∀ s, Fintype (B s)]
    (g : SemiMarkovStrategyII S B) (n : ℕ) (h : History S A B n) (j : B h.currState) :
    (g.toBehavioral A).prob n h j = g.prob n h.initState h.currState j := by
  rfl

namespace FiniteSemiMarkovGame

variable [Fintype S] [DecidableEq S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

/-- **Definition 1 (Perfect Information Semi-Markov Game, PISMG)**
(`main.tex`, lines 173–177):
a zero-sum two-person semi-Markov game $\Gamma$ is a PISMG with state partition $(S_1, S_2)$ if:
(i) $S = S_1 \cup S_2$ and $S_1 \cap S_2 = \emptyset$,
(ii) $|B(s)| = 1$ for all $s \in S_1$ (on $S_1$, Player II is a dummy), and
(iii) $|A(s)| = 1$ for all $s \in S_2$ (on $S_2$, Player I is a dummy). -/
structure IsPerfectInformation (_Γ : FiniteSemiMarkovGame S A B) (S₁ S₂ : Finset S) : Prop where
  /-- $S = S_1 \cup S_2$. -/
  union_eq_univ : S₁ ∪ S₂ = Finset.univ
  /-- $S_1 \cap S_2 = \emptyset$. -/
  disjoint : Disjoint S₁ S₂
  /-- (ii) $|B(s)| = 1$ for all $s \in S_1$ (Player II is a dummy on $S_1$). -/
  card_B_eq_one : ∀ s ∈ S₁, Fintype.card (B s) = 1
  /-- (iii) $|A(s)| = 1$ for all $s \in S_2$ (Player I is a dummy on $S_2$). -/
  card_A_eq_one : ∀ s ∈ S₂, Fintype.card (A s) = 1

theorem IsPerfectInformation.mem_or_mem {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) (s : S) :
    s ∈ S₁ ∨ s ∈ S₂ := by
  have hmem : s ∈ S₁ ∪ S₂ := hPI.union_eq_univ.symm ▸ mem_univ s
  exact mem_union.mp hmem

theorem IsPerfectInformation.subsingleton_B {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) {s : S} (hs : s ∈ S₁) :
    Subsingleton (B s) :=
  Fintype.card_le_one_iff_subsingleton.mp (le_of_eq (hPI.card_B_eq_one s hs))

theorem IsPerfectInformation.subsingleton_A {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) {s : S} (hs : s ∈ S₂) :
    Subsingleton (A s) :=
  Fintype.card_le_one_iff_subsingleton.mp (le_of_eq (hPI.card_A_eq_one s hs))

end FiniteSemiMarkovGame

end StrategiesAndPISMG

/-! ### 3. Definition 2, Transition Matrix $Q(f, g)$, and Limiting Ratio Average Payoff -/

section StationaryPayoff

namespace FiniteSemiMarkovGame

variable {S : Type*} [Fintype S]
variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

/-- **Definition 2 (Stationary transition probability matrix $Q(f, g)$)**
(`main.tex`, lines 184–185):
for each pair of stationary strategies $(f, g) \in F_1 \times F_2$,
$q(s' \mid s, f, g) = \sum_{i \in A(s)} \sum_{j \in B(s)} q(s' \mid s, i, j) f(s, i) g(s, j)$. -/
def transitionMatrix (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) : Matrix S S ℝ :=
  fun s s' ↦ ∑ i : A s, ∑ j : B s, Γ.transitionProb s i j s' * f.prob s i * g.prob s j

theorem transitionMatrix_def (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) :
    Γ.transitionMatrix f g =
      fun s s' ↦ ∑ i : A s, ∑ j : B s, Γ.transitionProb s i j s' * f.prob s i * g.prob s j := by
  rfl

theorem transitionMatrix_apply (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s s' : S) :
    Γ.transitionMatrix f g s s' =
      ∑ i : A s, ∑ j : B s, Γ.transitionProb s i j s' * f.prob s i * g.prob s j := by
  rfl

/-- For every stationary strategy pair $(f, g) \in F_1 \times F_2$, the transition matrix
$Q(f, g)$ is a row-stochastic (Markov) matrix (`main.tex`,
line 205). -/
theorem isStochasticMatrix_transitionMatrix (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) :
    IsStochasticMatrix (Γ.transitionMatrix f g) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Γ.transitionProb_nonneg s i j s') (f.prob_nonneg s i))
        (g.prob_nonneg s j)
  · simp only [transitionMatrix_apply]
    have hswap :
        (∑ s' : S, ∑ i : A s, ∑ j : B s,
          Γ.transitionProb s i j s' * f.prob s i * g.prob s j) =
        ∑ i : A s, f.prob s i *
          (∑ j : B s, g.prob s j * ∑ s' : S, Γ.transitionProb s i j s') := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_sum]
      exact sum_congr rfl fun s' _ ↦ by ring
    rw [hswap]
    simp only [Γ.sum_transitionProb, mul_one, g.sum_prob, f.sum_prob]

/-- Expected one-step reward vector $r(f, g) = [r(s, f, g)]_{s \in S}$ under stationary strategies
$(f, g) \in F_1 \times F_2$ (`main.tex`, line 192). -/
def stationaryReward (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) : ℝ :=
  ∑ i : A s, ∑ j : B s, Γ.reward s i j * f.prob s i * g.prob s j

theorem stationaryReward_apply (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) :
    Γ.stationaryReward f g s =
      ∑ i : A s, ∑ j : B s, Γ.reward s i j * f.prob s i * g.prob s j := by
  rfl

/-- Expected one-step sojourn time vector $\bar{\tau}(f, g) = [\bar{\tau}(s, f, g)]_{s \in S}$
under stationary strategies $(f, g) \in F_1 \times F_2$
(`main.tex`, line 192). -/
def stationarySojourn (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) : ℝ :=
  ∑ i : A s, ∑ j : B s, Γ.expectedSojourn s i j * f.prob s i * g.prob s j

theorem stationarySojourn_apply (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) :
    Γ.stationarySojourn f g s =
      ∑ i : A s, ∑ j : B s, Γ.expectedSojourn s i j * f.prob s i * g.prob s j := by
  rfl

/-- Every coordinate $\bar{\tau}(s, f, g)$ of the expected sojourn time vector is strictly
positive. -/
theorem stationarySojourn_pos (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) :
    0 < Γ.stationarySojourn f g s := by
  have hA : Nonempty (A s) := by
    by_contra h
    have hempty : IsEmpty (A s) := not_nonempty_iff.mp h
    have hsum := f.sum_prob s
    simp [univ_eq_empty] at hsum
  have hB : Nonempty (B s) := by
    by_contra h
    have hempty : IsEmpty (B s) := not_nonempty_iff.mp h
    have hsum := g.sum_prob s
    simp [univ_eq_empty] at hsum
  let τmin : ℝ :=
    (univ : Finset (A s × B s)).inf' univ_nonempty fun p ↦ Γ.expectedSojourn s p.1 p.2
  obtain ⟨p₀, _, hp₀⟩ :=
    exists_mem_eq_inf' (univ_nonempty : (univ : Finset (A s × B s)).Nonempty)
      (fun p ↦ Γ.expectedSojourn s p.1 p.2)
  have hτmin_pos : 0 < τmin := by
    change 0 < (univ : Finset (A s × B s)).inf' univ_nonempty fun p ↦ Γ.expectedSojourn s p.1 p.2
    rw [hp₀]
    exact Γ.expectedSojourn_pos s p₀.1 p₀.2
  have hprob_sum : ∑ i : A s, ∑ j : B s, f.prob s i * g.prob s j = 1 := by
    simp_rw [← mul_sum, g.sum_prob s, mul_one, f.sum_prob s]
  calc
    0 < τmin := hτmin_pos
    _ = τmin * ∑ i : A s, ∑ j : B s, f.prob s i * g.prob s j := by rw [hprob_sum, mul_one]
    _ = ∑ i : A s, ∑ j : B s, τmin * (f.prob s i * g.prob s j) := by
        simp_rw [mul_sum]
    _ ≤ ∑ i : A s, ∑ j : B s, Γ.expectedSojourn s i j * f.prob s i * g.prob s j := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        rw [mul_assoc (Γ.expectedSojourn s i j)]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (f.prob_nonneg s i) (g.prob_nonneg s j))
        exact inf'_le (fun p : A s × B s ↦ Γ.expectedSojourn s p.1 p.2) (mem_univ (i, j))
    _ = Γ.stationarySojourn f g s := rfl

section PureEvaluation

variable [∀ s, DecidableEq (A s)] [∀ s, DecidableEq (B s)]

@[simp, grind =]
theorem transitionMatrix_pure (Γ : FiniteSemiMarkovGame S A B)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) (s s' : S) :
    Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀) s s' =
      Γ.transitionProb s (f₀ s) (g₀ s) s' := by
  simp [transitionMatrix_apply]

@[simp, grind =]
theorem stationaryReward_pure (Γ : FiniteSemiMarkovGame S A B)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) (s : S) :
    Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀) s =
      Γ.reward s (f₀ s) (g₀ s) := by
  simp [stationaryReward_apply]

@[simp, grind =]
theorem stationarySojourn_pure (Γ : FiniteSemiMarkovGame S A B)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) (s : S) :
    Γ.stationarySojourn (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀) s =
      Γ.expectedSojourn s (f₀ s) (g₀ s) := by
  simp [stationarySojourn_apply]

end PureEvaluation

variable [DecidableEq S]

/-- Expected reward $r^{m+1}(s, f, g) = [Q^m(f, g) r(f, g)](s)$ at the $(m + 1)$-st decision epoch
(`main.tex`, lines 194–198). -/
def epochReward (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) (s : S) : ℝ :=
  (((Γ.transitionMatrix f g) ^ m) *ᵥ Γ.stationaryReward f g) s

theorem epochReward_def (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) :
    Γ.epochReward f g m = ((Γ.transitionMatrix f g) ^ m) *ᵥ Γ.stationaryReward f g := by
  rfl

@[simp, grind =]
theorem epochReward_apply (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) (s : S) :
    Γ.epochReward f g m s =
      (((Γ.transitionMatrix f g) ^ m) *ᵥ Γ.stationaryReward f g) s := by
  rfl

/-- Expected sojourn time $\bar{\tau}^{m+1}(s, f, g) = [Q^m(f, g) \bar{\tau}(f, g)](s)$ at the
$(m + 1)$-st decision epoch (`main.tex`, lines 200–204). -/
def epochSojourn (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) (s : S) : ℝ :=
  (((Γ.transitionMatrix f g) ^ m) *ᵥ Γ.stationarySojourn f g) s

theorem epochSojourn_def (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) :
    Γ.epochSojourn f g m = ((Γ.transitionMatrix f g) ^ m) *ᵥ Γ.stationarySojourn f g := by
  rfl

@[simp, grind =]
theorem epochSojourn_apply (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) (s : S) :
    Γ.epochSojourn f g m s =
      (((Γ.transitionMatrix f g) ^ m) *ᵥ Γ.stationarySojourn f g) s := by
  rfl

/-- **Limiting ratio average (undiscounted) payoff**
$\phi(s, f, g) = \liminf_{n \to \infty}
\frac{\sum_{m=1}^n r^m(s, f, g)}{\sum_{m=1}^n \bar{\tau}^m(s, f, g)}$
(`main.tex`, lines 189–190). -/
noncomputable def limitingRatioPayoff (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) : ℝ :=
  liminf
    (fun n : ℕ ↦
      (∑ m ∈ Finset.range n, Γ.epochReward f g m s) /
        (∑ m ∈ Finset.range n, Γ.epochSojourn f g m s))
    atTop

theorem limitingRatioPayoff_def (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) :
    Γ.limitingRatioPayoff f g s =
      liminf
        (fun n : ℕ ↦
          (∑ m ∈ Finset.range n, Γ.epochReward f g m s) /
            (∑ m ∈ Finset.range n, Γ.epochSojourn f g m s))
        atTop := by
  rfl

/-- **Cesàro limiting transition matrix** $Q^*(f, g)$ of $Q(f, g)$
(`main.tex`, lines 207 and 221). -/
noncomputable def cesaroMatrix (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) : Matrix S S ℝ :=
  cesaroLimitMatrix (Γ.transitionMatrix f g)

theorem cesaroMatrix_def (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) :
    Γ.cesaroMatrix f g = cesaroLimitMatrix (Γ.transitionMatrix f g) := by
  rfl

/-- **Cesàro ratio formula for the undiscounted payoff**
$\phi(s, f, g) = \frac{[Q^*(f, g) r(f, g)](s)}{[Q^*(f, g) \bar{\tau}(f, g)](s)}$
(`main.tex`, line 219). -/
noncomputable def cesaroRatioPayoff (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) : ℝ :=
  ((Γ.cesaroMatrix f g *ᵥ Γ.stationaryReward f g) s) /
    ((Γ.cesaroMatrix f g *ᵥ Γ.stationarySojourn f g) s)

theorem cesaroRatioPayoff_def (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) :
    Γ.cesaroRatioPayoff f g s =
      ((Γ.cesaroMatrix f g *ᵥ Γ.stationaryReward f g) s) /
        ((Γ.cesaroMatrix f g *ᵥ Γ.stationarySojourn f g) s) := by
  rfl

/-- **Section 2.2 fundamental Cesàro payoff identity** (`main.tex`,
lines 205–221): for any stationary strategy pair $(f, g) \in F_1 \times F_2$ and initial state
$s \in S$, the limiting ratio average payoff $\phi(s, f, g)$ converges and equals
$\frac{[Q^*(f, g) r(f, g)](s)}{[Q^*(f, g) \bar{\tau}(f, g)](s)}$. -/
theorem limitingRatioPayoff_eq_cesaroRatioPayoff (Γ : FiniteSemiMarkovGame S A B)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (s : S) :
    Γ.limitingRatioPayoff f g s = Γ.cesaroRatioPayoff f g s :=
  liminf_cesaro_ratio_eq (Γ.isStochasticMatrix_transitionMatrix f g)
    (Γ.stationaryReward f g) (Γ.stationarySojourn_pos f g) s

end FiniteSemiMarkovGame

end StationaryPayoff

/-! ### 4. Definition 3 (Game Value & Optimal Pure Semi-Stationary) & Section 3 Theorem 1 -/

section TheoremOne

namespace FiniteSemiMarkovGame

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
  [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]

/-- **Pure stationary payoff matrix $A_{D_1 \times D_2}(s)$ for initial state $s \in S$**
(`main.tex`, Section 3, lines 229–237):
$A(s)(f_0, g_0) = \phi(s, f_0, g_0)$ for $(f_0, g_0) \in F_1^s \times F_2^s$. -/
noncomputable def purePayoffMatrix (Γ : FiniteSemiMarkovGame S A B) (s : S)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) : ℝ :=
  Γ.cesaroRatioPayoff (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀) s

theorem purePayoffMatrix_def (Γ : FiniteSemiMarkovGame S A B) (s : S)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) :
    Γ.purePayoffMatrix s f₀ g₀ =
      Γ.cesaroRatioPayoff (PureStationaryStrategyI.toStationary f₀)
        (PureStationaryStrategyII.toStationary g₀) s := by
  rfl

/-- Undiscounted payoff $\phi(s, f^*, g^*)$ for a pair of pure semi-stationary strategies
$(f^*, g^*) \in \xi_1^{sp} \times \xi_2^{sp}$ starting from initial state $s \in S$
(`main.tex`, lines 172 and 387). -/
noncomputable def pureSemiStationaryPayoff (Γ : FiniteSemiMarkovGame S A B)
    (fstar : PureSemiStationaryStrategyI S A) (gstar : PureSemiStationaryStrategyII S B)
    (s : S) : ℝ :=
  Γ.purePayoffMatrix s (fstar s) (gstar s)

@[simp, grind =]
theorem pureSemiStationaryPayoff_apply (Γ : FiniteSemiMarkovGame S A B)
    (fstar : PureSemiStationaryStrategyI S A) (gstar : PureSemiStationaryStrategyII S B)
    (s : S) :
    Γ.pureSemiStationaryPayoff fstar gstar s = Γ.purePayoffMatrix s (fstar s) (gstar s) := by
  rfl

/-- **Definition 3 (Value vector and optimal pure semi-stationary strategy pair)**
(`main.tex`, lines 222–223 and 386–388):
$(f^*, g^*) \in \xi_1^{sp} \times \xi_2^{sp}$ is an optimal pure semi-stationary strategy pair
with value vector $\phi = [\phi(s)]_{s \in S}$ if for every initial state $s \in S$,
$(f^*(s), g^*(s)) \in F_1^s \times F_2^s$ is a pure saddle point of `Γ.purePayoffMatrix s` with
value $\phi(s) = \phi(s, f^*(s), g^*(s))$. -/
def IsOptimalPureSemiStationaryPair (Γ : FiniteSemiMarkovGame S A B)
    (fstar : PureSemiStationaryStrategyI S A) (gstar : PureSemiStationaryStrategyII S B)
    (v : S → ℝ) : Prop :=
  ∀ s : S,
    IsPureMatrixSaddlePoint (Γ.purePayoffMatrix s) (fstar s) (gstar s) ∧
      v s = Γ.purePayoffMatrix s (fstar s) (gstar s)

theorem isOptimalPureSemiStationaryPair_def (Γ : FiniteSemiMarkovGame S A B)
    (fstar : PureSemiStationaryStrategyI S A) (gstar : PureSemiStationaryStrategyII S B)
    (v : S → ℝ) :
    Γ.IsOptimalPureSemiStationaryPair fstar gstar v =
      (∀ s : S,
        IsPureMatrixSaddlePoint (Γ.purePayoffMatrix s) (fstar s) (gstar s) ∧
          v s = Γ.purePayoffMatrix s (fstar s) (gstar s)) := by
  rfl

/-- If $(f^*, g^*) \in \xi_1^{sp} \times \xi_2^{sp}$ is an optimal pure semi-stationary strategy
pair with value vector $v$, then for all $(\tilde{f}, \tilde{g}) \in \xi_1^{sp} \times \xi_2^{sp}$
and every initial state $s \in S$,
$\phi(s, \tilde{f}, g^*) \le v(s) \le \phi(s, f^*, \tilde{g})$ (Definition 3, line 223). -/
theorem pureSemiStationaryPayoff_saddle_inequalities {Γ : FiniteSemiMarkovGame S A B}
    {fstar : PureSemiStationaryStrategyI S A} {gstar : PureSemiStationaryStrategyII S B}
    {v : S → ℝ} (hopt : Γ.IsOptimalPureSemiStationaryPair fstar gstar v)
    (f : PureSemiStationaryStrategyI S A) (g : PureSemiStationaryStrategyII S B) (s : S) :
    Γ.pureSemiStationaryPayoff f gstar s ≤ v s ∧
      v s ≤ Γ.pureSemiStationaryPayoff fstar g s := by
  obtain ⟨hsad, hv⟩ := hopt s
  rw [hv]
  exact ⟨hsad.row_le (f s), hsad.le_col (g s)⟩

/-- If $(f^*, g^*) \in \xi_1^{sp} \times \xi_2^{sp}$ is an optimal pure semi-stationary strategy
pair with value vector $v$, then for every initial state $s \in S$, $v(s)$ satisfies the maximin =
minimax identity $\max_{f_0 \in F_1^s} \min_{g_0 \in F_2^s} \phi(s, f_0, g_0) = v(s) =
\min_{g_0 \in F_2^s} \max_{f_0 \in F_1^s} \phi(s, f_0, g_0)$ (Definition 3, line 223). -/
theorem maximin_eq_value_eq_minimax [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    {Γ : FiniteSemiMarkovGame S A B}
    {fstar : PureSemiStationaryStrategyI S A} {gstar : PureSemiStationaryStrategyII S B}
    {v : S → ℝ} (hopt : Γ.IsOptimalPureSemiStationaryPair fstar gstar v) (s : S) :
    (univ.sup' univ_nonempty fun f₀ : PureStationaryStrategyI S A ↦
      univ.inf' univ_nonempty fun g₀ : PureStationaryStrategyII S B ↦
        Γ.purePayoffMatrix s f₀ g₀) = v s ∧
    v s =
      (univ.inf' univ_nonempty fun g₀ : PureStationaryStrategyII S B ↦
        univ.sup' univ_nonempty fun f₀ : PureStationaryStrategyI S A ↦
          Γ.purePayoffMatrix s f₀ g₀) := by
  obtain ⟨hsad, hv⟩ := hopt s
  rw [hv]
  exact ⟨hsad.sup'_inf'_eq, hsad.inf'_sup'_eq.symm⟩

/-- **Separable Cesàro Limit Condition (equation 256, line 256 of `main.tex`)**:
for a PISMG with state partition $S = S_1 \cup S_2$, the Cesàro limiting probabilities
$q^*(t \mid s, f_0, g_0)$ on Player I's states $t \in S_1$ depend only on Player I's pure
stationary strategy $f_0 \in F_1^s$ ($q_1^*(t \mid s, f_0)$), and the Cesàro limiting
probabilities $q^*(v \mid s, f_0, g_0)$ on Player II's states $v \in S_2$ depend only on
Player II's pure stationary strategy $g_0 \in F_2^s$ ($q_2^*(v \mid s, g_0)$). -/
def HasSeparableCesaroLimit (Γ : FiniteSemiMarkovGame S A B) (S₁ S₂ : Finset S) : Prop :=
  ∃ (q₁ : S → PureStationaryStrategyI S A → S → ℝ)
    (q₂ : S → PureStationaryStrategyII S B → S → ℝ),
    ∀ (s : S) (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B),
      (∀ t ∈ S₁,
        Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀) s t = q₁ s f₀ t) ∧
      (∀ v ∈ S₂,
        Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀) s v = q₂ s g₀ v)

theorem hasSeparableCesaroLimit_def (Γ : FiniteSemiMarkovGame S A B) (S₁ S₂ : Finset S) :
    Γ.HasSeparableCesaroLimit S₁ S₂ =
      (∃ (q₁ : S → PureStationaryStrategyI S A → S → ℝ)
        (q₂ : S → PureStationaryStrategyII S B → S → ℝ),
        ∀ (s : S) (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B),
          (∀ t ∈ S₁,
            Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f₀)
              (PureStationaryStrategyII.toStationary g₀) s t = q₁ s f₀ t) ∧
          (∀ v ∈ S₂,
            Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f₀)
              (PureStationaryStrategyII.toStationary g₀) s v = q₂ s g₀ v)) := by
  rfl

/-- **Equation (256) decomposition (`main.tex`, line 256)**:
in a PISMG with partition $(S_1, S_2)$, if the Cesàro limiting matrix satisfies
$Q^*(f_0, g_0)_{s, t} = q_1^*(t \mid s, f_0)$ on $S_1$ and
$Q^*(f_0, g_0)_{s, v} = q_2^*(v \mid s, g_0)$ on $S_2$, then for every initial state $s \in S$,
the pure stationary payoff matrix `Γ.purePayoffMatrix s` is given by
`Papers.arxiv_2201_00179.cesaroSeparableRatioMatrix` (equation 256). -/
theorem purePayoffMatrix_eq_cesaroSeparableRatioMatrix
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂)
    {q₁ : S → PureStationaryStrategyI S A → S → ℝ}
    {q₂ : S → PureStationaryStrategyII S B → S → ℝ}
    (hq : ∀ (s : S) (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B),
      (∀ t ∈ S₁,
        Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀) s t = q₁ s f₀ t) ∧
      (∀ v ∈ S₂,
        Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀) s v = q₂ s g₀ v))
    (s : S) :
    Γ.purePayoffMatrix s =
      cesaroSeparableRatioMatrix (S₁ := S₁) (S₂ := S₂)
        (fun t f₀ ↦ q₁ s f₀ t.1)
        (fun t f₀ ↦ Γ.reward t.1 (f₀ t.1) (Classical.arbitrary (B t.1)))
        (fun t f₀ ↦ Γ.expectedSojourn t.1 (f₀ t.1) (Classical.arbitrary (B t.1)))
        (fun v g₀ ↦ q₂ s g₀ v.1)
        (fun v g₀ ↦ Γ.reward v.1 (Classical.arbitrary (A v.1)) (g₀ v.1))
        (fun v g₀ ↦ Γ.expectedSojourn v.1 (Classical.arbitrary (A v.1)) (g₀ v.1)) := by
  ext f₀ g₀
  rw [purePayoffMatrix_def, cesaroRatioPayoff_def, cesaroSeparableRatioMatrix_apply]
  have hpart : ∀ F : S → ℝ, ∑ x : S, F x = (∑ t ∈ S₁, F t) + ∑ v ∈ S₂, F v := by
    intro F
    rw [← sum_union hPI.disjoint, hPI.union_eq_univ]
  simp only [mulVec, dotProduct, stationaryReward_pure, stationarySojourn_pure]
  rw [hpart, hpart]
  simp only [univ_eq_attach, ← sum_attach S₁, ← sum_attach S₂]
  congr 1
  · congr 1
    · refine sum_congr rfl fun t _ ↦ ?_
      have := hPI.subsingleton_B t.2
      rw [(hq s f₀ g₀).1 t.1 t.2, Subsingleton.elim (g₀ t.1) (Classical.arbitrary (B t.1))]
    · refine sum_congr rfl fun v _ ↦ ?_
      have := hPI.subsingleton_A v.2
      rw [(hq s f₀ g₀).2 v.1 v.2, Subsingleton.elim (f₀ v.1) (Classical.arbitrary (A v.1))]
  · congr 1
    · refine sum_congr rfl fun t _ ↦ ?_
      have := hPI.subsingleton_B t.2
      rw [(hq s f₀ g₀).1 t.1 t.2, Subsingleton.elim (g₀ t.1) (Classical.arbitrary (B t.1))]
    · refine sum_congr rfl fun v _ ↦ ?_
      have := hPI.subsingleton_A v.2
      rw [(hq s f₀ g₀).2 v.1 v.2, Subsingleton.elim (f₀ v.1) (Classical.arbitrary (A v.1))]

/-- **Every $2 \times 2$ submatrix of $A(s)$ has a pure saddle point under equation (256)**
(`main.tex`, Section 3, lines 238–386):
for any PISMG satisfying the separable Cesàro decomposition of equation (256), neither Case 1
(equations 3.1–3.4) nor Case 2 (equations 3.11–3.14) can occur, so every $2 \times 2$ submatrix of
`Γ.purePayoffMatrix s` has a pure saddle point. -/
theorem hasTwoByTwoSaddlePoint_purePayoffMatrix
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) (hsep : Γ.HasSeparableCesaroLimit S₁ S₂)
    (s : S) (f₁ f₂ : PureStationaryStrategyI S A) (g₁ g₂ : PureStationaryStrategyII S B) :
    HasTwoByTwoSaddlePoint (Γ.purePayoffMatrix s) f₁ f₂ g₁ g₂ := by
  obtain ⟨q₁, q₂, hq⟩ := hsep
  have hEq := purePayoffMatrix_eq_cesaroSeparableRatioMatrix hPI hq s
  have hden : ∀ (f : PureStationaryStrategyI S A) (g : PureStationaryStrategyII S B),
      0 < (∑ t : S₁,
            q₁ s f t.1 * Γ.expectedSojourn t.1 (f t.1) (Classical.arbitrary (B t.1))) +
          (∑ v : S₂,
            q₂ s g v.1 * Γ.expectedSojourn v.1 (Classical.arbitrary (A v.1)) (g v.1)) := by
    intro f g
    have hpos :
        0 < ((Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f)
              (PureStationaryStrategyII.toStationary g)) *ᵥ
            (Γ.stationarySojourn (PureStationaryStrategyI.toStationary f)
              (PureStationaryStrategyII.toStationary g))) s :=
      cesaroLimitMatrix_mulVec_pos
        (Γ.isStochasticMatrix_transitionMatrix _ _)
        (Γ.stationarySojourn_pos _ _) s
    have hpart : ∀ F : S → ℝ, ∑ x : S, F x = (∑ t ∈ S₁, F t) + ∑ v ∈ S₂, F v := by
      intro F
      rw [← sum_union hPI.disjoint, hPI.union_eq_univ]
    simp only [mulVec, dotProduct, stationarySojourn_pure] at hpos
    rw [hpart, ← sum_attach S₁, ← sum_attach S₂] at hpos
    simp only [univ_eq_attach]
    have h1 :
        (∑ t ∈ S₁.attach,
          Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f)
            (PureStationaryStrategyII.toStationary g) s t.1 *
            Γ.expectedSojourn t.1 (f t.1) (g t.1)) =
        ∑ t ∈ S₁.attach,
          q₁ s f t.1 * Γ.expectedSojourn t.1 (f t.1) (Classical.arbitrary (B t.1)) := by
      refine sum_congr rfl fun t _ ↦ ?_
      have := hPI.subsingleton_B t.2
      rw [(hq s f g).1 t.1 t.2, Subsingleton.elim (g t.1) (Classical.arbitrary (B t.1))]
    have h2 :
        (∑ v ∈ S₂.attach,
          Γ.cesaroMatrix (PureStationaryStrategyI.toStationary f)
            (PureStationaryStrategyII.toStationary g) s v.1 *
            Γ.expectedSojourn v.1 (f v.1) (g v.1)) =
        ∑ v ∈ S₂.attach,
          q₂ s g v.1 * Γ.expectedSojourn v.1 (Classical.arbitrary (A v.1)) (g v.1) := by
      refine sum_congr rfl fun v _ ↦ ?_
      have := hPI.subsingleton_A v.2
      rw [(hq s f g).2 v.1 v.2, Subsingleton.elim (f v.1) (Classical.arbitrary (A v.1))]
    rwa [h1, h2] at hpos
  rw [hEq, cesaroSeparableRatioMatrix_def]
  exact hasTwoByTwoSaddlePoint_separableRatioMatrix hden f₁ f₂ g₁ g₂

/-- **Theorem 1 (`main.tex`, , lines 225–388)**:
any finite zero-sum two-person perfect information semi-Markov game satisfying the separable
Cesàro decomposition (equation 256) has a value vector $v : S \to \mathbb{R}$ and an optimal pure
semi-stationary strategy pair $(f^*, g^*) \in \xi_1^{sp} \times \xi_2^{sp}$ under limiting ratio
average payoffs. -/
theorem exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) (hsep : Γ.HasSeparableCesaroLimit S₁ S₂) :
    ∃ (fstar : PureSemiStationaryStrategyI S A)
      (gstar : PureSemiStationaryStrategyII S B)
      (v : S → ℝ),
      Γ.IsOptimalPureSemiStationaryPair fstar gstar v := by
  have hsaddle : ∀ s : S,
      ∃ (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B),
        IsPureMatrixSaddlePoint (Γ.purePayoffMatrix s) f₀ g₀ := by
    intro s
    exact exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint
      (hasTwoByTwoSaddlePoint_purePayoffMatrix hPI hsep s)
  choose fstar gstar hfg using hsaddle
  exact ⟨fstar, gstar, fun s ↦ Γ.purePayoffMatrix s (fstar s) (gstar s),
    fun s ↦ ⟨hfg s, rfl⟩⟩

end FiniteSemiMarkovGame

end TheoremOne

end Papers.arxiv_2201_00179
