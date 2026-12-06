module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v1),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_00179.SemiMarkovGame

/-!
# Three-State PISMG Counterexample to Equation (256) and the $2 \times 2$ Submatrix Claim

This module formalizes an explicit 3-state Perfect Information Semi-Markov Game (PISMG)
counterexample (`Papers.arxiv_2201_00179.threeStateCounterexamplePISMG`) showing that the
unqualified separable Cesàro decomposition of equation (256) and the unqualified $2 \times 2$
submatrix saddle-point claim in the proof of Theorem 1
(`main.tex`, lines 256 and 386) do not hold in general when
$|S_1| \ge 2$:

1. **Concrete 3-state PISMG (`threeStateCounterexamplePISMG`)**:
   * State space $S = \mathrm{Fin}\,3$ partitioned into $S_1 = \{0, 1\}$ (Player I active with
     $|A(0)| = |A(1)| = 2$, $|B(0)| = |B(1)| = 1$) and $S_2 = \{2\}$ (Player II active with
     $|A(2)| = 1$, $|B(2)| = 2$), verified via
     `Papers.arxiv_2201_00179.isPerfectInformation_threeStateCounterexamplePISMG`.
   * Deterministic transitions $0, 1 \to 2$ and $2 \xrightarrow{j=0} 0$, $2 \xrightarrow{j=1} 1$,
     unit expected sojourn times $\bar{\tau} \equiv 1$, and rewards
     $r(0, i, \_) = 2 \cdot \mathbf{1}_{i=1}$, $r(1, i, \_) = 2 \cdot \mathbf{1}_{i=0}$,
     $r(2, \_, \_) = 0$.
2. **Failure of equation (256) (`not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG`)**:
   * Exact evaluation of the Cesàro limiting matrices (`cesaroMatrix_threeState_g0`,
     `cesaroMatrix_threeState_g1`) shows that $Q^*(f_{(a, b)}, g_0)_{0, 0} = 1/2$ whereas
     $Q^*(f_{(a, b)}, g_1)_{0, 0} = 0$, violating `HasSeparableCesaroLimit {0, 1} {2}`.
3. **Failure of the $2 \times 2$ submatrix saddle-point property, yet Theorem 1 holds**:
   * The $2 \times 2$ submatrix of `purePayoffMatrix s` on
     $\{f_{(0, 0)}, f_{(1, 1)}\} \times \{g_0, g_1\}$ is
     $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, satisfying Case 1
     (`isStrictCycleCaseOne_threeStateCounterexamplePISMG`) and failing to have a pure saddle
     point (`not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG`).
   * The full $4 \times 2$ matrix nonetheless admits the pure saddle point $(f_{(1, 0)}, g_0)$
     with value $1$ for every initial state
     (`exists_isOptimalPureSemiStationaryPair_threeStateCounterexamplePISMG`).

## Main declarations

* `Papers.arxiv_2201_00179.threeStateCardI`, `Papers.arxiv_2201_00179.threeStateCardII`,
  `Papers.arxiv_2201_00179.ThreeStateActionI`,
  `Papers.arxiv_2201_00179.ThreeStateActionII`.
* `Papers.arxiv_2201_00179.threeStateTransitionProb`,
  `Papers.arxiv_2201_00179.threeStateReward`,
  `Papers.arxiv_2201_00179.threeStateCounterexamplePISMG`,
  `Papers.arxiv_2201_00179.isPerfectInformation_threeStateCounterexamplePISMG`.
* `Papers.arxiv_2201_00179.threeStatePureI`, `Papers.arxiv_2201_00179.threeStatePureII`,
  `Papers.arxiv_2201_00179.threeStateCesaroMatrixG0`,
  `Papers.arxiv_2201_00179.threeStateCesaroMatrixG1`,
  `Papers.arxiv_2201_00179.cesaroMatrix_threeState_g0`,
  `Papers.arxiv_2201_00179.cesaroMatrix_threeState_g1`.
* `Papers.arxiv_2201_00179.not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG`,
  `Papers.arxiv_2201_00179.purePayoffMatrix_threeState_g0`,
  `Papers.arxiv_2201_00179.purePayoffMatrix_threeState_g1`,
  `Papers.arxiv_2201_00179.isStrictCycleCaseOne_threeStateCounterexamplePISMG`,
  `Papers.arxiv_2201_00179.not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG`,
  `exists_isOptimalPureSemiStationaryPair_threeStateCounterexamplePISMG`
  (in `Papers.arxiv_2201_00179`).

## Source correspondence

* `main.tex`:
  * Section 3, proof of Theorem 1, equation (256) (line 256):
    `Papers.arxiv_2201_00179.not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG`.
  * Section 3, proof of Theorem 1, $2 \times 2$ submatrix saddle-point claim (line 386):
    `Papers.arxiv_2201_00179.isStrictCycleCaseOne_threeStateCounterexamplePISMG`,
    `Papers.arxiv_2201_00179.not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG`,
    `exists_isOptimalPureSemiStationaryPair_threeStateCounterexamplePISMG`.

## Formalization notes

In `main.tex` (`arXiv:2201.00179v1`), line 256 writes the Cesàro
limiting entries $q^*(t \mid s, f, g)$ on $t \in S_1$ as $q^*(t \mid s, f_{i.})$ depending only on
$f$, and line 386 invokes Shapley's $2 \times 2$ submatrix criterion via that decomposition. As
witnessed by `Papers.arxiv_2201_00179.threeStateCounterexamplePISMG`, both claims fail for
general PISMGs with $|S_1| \ge 2$ (`not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG`,
`not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG`), even though Theorem 1 itself remains
true. See `Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Finset Matrix ProbabilityTheory

/-! ### Three-State PISMG Counterexample to Unqualified Equation (256) and $2 \times 2$ Claim -/

section ThreeStateCounterexample

/-- Number of Player I actions at each state $s \in \mathrm{Fin}\,3$ in the 3-state
counterexample: $2$ actions in states `0` and `1` ($S_1 = \{0, 1\}$), and $1$ dummy action in
state `2` ($S_2 = \{2\}$). -/
@[expose, reducible] def threeStateCardI : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Number of Player II actions at each state $s \in \mathrm{Fin}\,3$ in the 3-state
counterexample: $1$ dummy action in states `0` and `1` ($S_1 = \{0, 1\}$), and $2$ actions in
state `2` ($S_2 = \{2\}$). -/
@[expose, reducible] def threeStateCardII : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

instance instNeZeroThreeStateCardI (s : Fin 3) : NeZero (threeStateCardI s) := by
  fin_cases s <;> exact ⟨by decide⟩

instance instNeZeroThreeStateCardII (s : Fin 3) : NeZero (threeStateCardII s) := by
  fin_cases s <;> exact ⟨by decide⟩

/-- Action space for Player I in the 3-state PISMG counterexample: `Fin 2` in states `0` and `1`
($S_1 = \{0, 1\}$), and `Fin 1` in state `2` ($S_2 = \{2\}$). -/
abbrev ThreeStateActionI (s : Fin 3) : Type :=
  Fin (threeStateCardI s)

/-- Action space for Player II in the 3-state PISMG counterexample: `Fin 1` in states `0` and `1`
($S_1 = \{0, 1\}$), and `Fin 2` in state `2` ($S_2 = \{2\}$). -/
abbrev ThreeStateActionII (s : Fin 3) : Type :=
  Fin (threeStateCardII s)

/-- Transition probabilities for the 3-state PISMG counterexample:
* From states `0` and `1` ($S_1 = \{0, 1\}$), every action transitions deterministically to state
  `2`.
* From state `2` ($S_2 = \{2\}$), Player II's action `0` transitions deterministically to
  state `0` and action `1` transitions deterministically to state `1`. -/
def threeStateTransitionProb :
    ∀ s : Fin 3, ThreeStateActionI s → ThreeStateActionII s → Fin 3 → ℝ
  | ⟨0, _⟩, _, _, s' => if s' = 2 then 1 else 0
  | ⟨1, _⟩, _, _, s' => if s' = 2 then 1 else 0
  | ⟨2, _⟩, _, j, s' =>
      if j = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)

@[simp]
theorem threeStateTransitionProb_zero (i : ThreeStateActionI 0) (j : ThreeStateActionII 0)
    (s' : Fin 3) :
    threeStateTransitionProb 0 i j s' = if s' = 2 then 1 else 0 := by
  rfl

@[simp]
theorem threeStateTransitionProb_one (i : ThreeStateActionI 1) (j : ThreeStateActionII 1)
    (s' : Fin 3) :
    threeStateTransitionProb 1 i j s' = if s' = 2 then 1 else 0 := by
  rfl

@[simp]
theorem threeStateTransitionProb_two (i : ThreeStateActionI 2) (j : ThreeStateActionII 2)
    (s' : Fin 3) :
    threeStateTransitionProb 2 i j s' =
      if j = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0) := by
  rfl

/-- Immediate rewards for the 3-state PISMG counterexample:
* At state `0`, action `0` gives reward $0$ and action `1` gives reward $2$.
* At state `1`, action `0` gives reward $2$ and action `1` gives reward $0$.
* At state `2`, both actions give reward $0$. -/
def threeStateReward : ∀ s : Fin 3, ThreeStateActionI s → ThreeStateActionII s → ℝ
  | ⟨0, _⟩, i, _ => if i = 0 then 0 else 2
  | ⟨1, _⟩, i, _ => if i = 0 then 2 else 0
  | ⟨2, _⟩, _, _ => 0

@[simp]
theorem threeStateReward_zero (i : ThreeStateActionI 0) (j : ThreeStateActionII 0) :
    threeStateReward 0 i j = if i = 0 then 0 else 2 := by
  rfl

@[simp]
theorem threeStateReward_one (i : ThreeStateActionI 1) (j : ThreeStateActionII 1) :
    threeStateReward 1 i j = if i = 0 then 2 else 0 := by
  rfl

@[simp]
theorem threeStateReward_two (i : ThreeStateActionI 2) (j : ThreeStateActionII 2) :
    threeStateReward 2 i j = 0 := by
  rfl

/-- **3-state PISMG counterexample** (`threeStateCounterexamplePISMG`) on $S = \mathrm{Fin}\,3$
with $S_1 = \{0, 1\}$, $S_2 = \{2\}$, and unit expected sojourn times $\bar{\tau} \equiv 1$. -/
def threeStateCounterexamplePISMG :
    FiniteSemiMarkovGame (Fin 3) ThreeStateActionI ThreeStateActionII :=
  FiniteSemiMarkovGame.ofExpectedSojourn
    threeStateTransitionProb
    (by
      intro s i j s'
      fin_cases s <;> dsimp [threeStateTransitionProb] <;> split_ifs <;> positivity)
    (by
      intro s i j
      fin_cases s
      · simp [threeStateTransitionProb]
      · simp [threeStateTransitionProb]
      · fin_cases j <;> simp [threeStateTransitionProb])
    (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ zero_lt_one)
    threeStateReward

@[simp]
theorem threeStateCounterexamplePISMG_transitionProb (s : Fin 3) (i : ThreeStateActionI s)
    (j : ThreeStateActionII s) (s' : Fin 3) :
    threeStateCounterexamplePISMG.transitionProb s i j s' =
      threeStateTransitionProb s i j s' := by
  simp [threeStateCounterexamplePISMG]

@[simp]
theorem threeStateCounterexamplePISMG_expectedSojourn (s : Fin 3) (i : ThreeStateActionI s)
    (j : ThreeStateActionII s) :
    threeStateCounterexamplePISMG.expectedSojourn s i j = 1 := by
  simp [threeStateCounterexamplePISMG]

@[simp]
theorem threeStateCounterexamplePISMG_reward (s : Fin 3) (i : ThreeStateActionI s)
    (j : ThreeStateActionII s) :
    threeStateCounterexamplePISMG.reward s i j = threeStateReward s i j := by
  simp [threeStateCounterexamplePISMG]

/-- `threeStateCounterexamplePISMG` is a genuine Perfect Information Semi-Markov Game
(Definition 1) with $S_1 = \{0, 1\}$ and $S_2 = \{2\}$. -/
theorem isPerfectInformation_threeStateCounterexamplePISMG :
    threeStateCounterexamplePISMG.IsPerfectInformation ({0, 1} : Finset (Fin 3)) ({2}) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro s hs
    fin_cases s <;> simp at hs ⊢
  · intro s hs
    fin_cases s <;> simp at hs ⊢

/-- Pure stationary strategy $f_{(a, b)} \in F_1^s$ choosing action $a$ at state `0`, action $b$
at state `1`, and the unique action `0` at state `2`. -/
def threeStatePureI (a b : Fin 2) : PureStationaryStrategyI (Fin 3) ThreeStateActionI
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => 0

@[simp]
theorem threeStatePureI_zero (a b : Fin 2) : threeStatePureI a b 0 = a := by
  rfl

@[simp]
theorem threeStatePureI_one (a b : Fin 2) : threeStatePureI a b 1 = b := by
  rfl

@[simp]
theorem threeStatePureI_two (a b : Fin 2) : threeStatePureI a b 2 = 0 := by
  rfl

/-- Pure stationary strategy $g_c \in F_2^s$ choosing the unique action `0` at states `0` and `1`
and action $c \in \mathrm{Fin}\,2$ at state `2`. -/
def threeStatePureII (c : Fin 2) : PureStationaryStrategyII (Fin 3) ThreeStateActionII
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => c

@[simp]
theorem threeStatePureII_zero (c : Fin 2) : threeStatePureII c 0 = 0 := by
  rfl

@[simp]
theorem threeStatePureII_one (c : Fin 2) : threeStatePureII c 1 = 0 := by
  rfl

@[simp]
theorem threeStatePureII_two (c : Fin 2) : threeStatePureII c 2 = c := by
  rfl

/-- Explicit Cesàro limiting matrix $Q^*(f_{(a, b)}, g_0)$ when Player II chooses action `0`
($2 \to 0$): every row converges to the stationary distribution $(1/2, 0, 1/2)$ on the cycle
$0 \leftrightarrow 2$. -/
noncomputable def threeStateCesaroMatrixG0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 0, 1 / 2],
              ![1 / 2, 0, 1 / 2],
              ![1 / 2, 0, 1 / 2]]

theorem threeStateCesaroMatrixG0_def :
    threeStateCesaroMatrixG0 =
      Matrix.of ![![(1 / 2 : ℝ), 0, 1 / 2],
                  ![1 / 2, 0, 1 / 2],
                  ![1 / 2, 0, 1 / 2]] := by
  rfl

@[simp]
theorem threeStateCesaroMatrixG0_apply (i j : Fin 3) :
    threeStateCesaroMatrixG0 i j =
      ![![(1 / 2 : ℝ), 0, 1 / 2],
        ![1 / 2, 0, 1 / 2],
        ![1 / 2, 0, 1 / 2]] i j := by
  rfl

/-- Explicit Cesàro limiting matrix $Q^*(f_{(a, b)}, g_1)$ when Player II chooses action `1`
($2 \to 1$): every row converges to the stationary distribution $(0, 1/2, 1/2)$ on the cycle
$1 \leftrightarrow 2$. -/
noncomputable def threeStateCesaroMatrixG1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2],
              ![0, 1 / 2, 1 / 2],
              ![0, 1 / 2, 1 / 2]]

theorem threeStateCesaroMatrixG1_def :
    threeStateCesaroMatrixG1 =
      Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2],
                  ![0, 1 / 2, 1 / 2],
                  ![0, 1 / 2, 1 / 2]] := by
  rfl

@[simp]
theorem threeStateCesaroMatrixG1_apply (i j : Fin 3) :
    threeStateCesaroMatrixG1 i j =
      ![![(0 : ℝ), 1 / 2, 1 / 2],
        ![0, 1 / 2, 1 / 2],
        ![0, 1 / 2, 1 / 2]] i j := by
  rfl

/-- Exact Cesàro limiting matrix $Q^*(f_{(a, b)}, g_0)$ of the 3-state counterexample under
Player II's pure stationary strategy $g_0$. -/
theorem cesaroMatrix_threeState_g0 (a b : Fin 2) :
    threeStateCounterexamplePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (threeStatePureI a b))
      (PureStationaryStrategyII.toStationary (threeStatePureII 0)) =
      threeStateCesaroMatrixG0 := by
  rw [FiniteSemiMarkovGame.cesaroMatrix_def]
  have hQ :
      threeStateCounterexamplePISMG.transitionMatrix
        (PureStationaryStrategyI.toStationary (threeStatePureI a b))
        (PureStationaryStrategyII.toStationary (threeStatePureII 0)) =
      Matrix.of ![![(0 : ℝ), 0, 1], ![0, 0, 1], ![1, 0, 0]] := by
    ext i j
    rw [FiniteSemiMarkovGame.transitionMatrix_pure]
    fin_cases i <;> fin_cases j <;> simp
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(3 / 4 : ℝ), 0, 1 / 4],
                ![-1 / 4, 1, 1 / 4],
                ![1 / 4, 0, 3 / 4]]
  refine cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq
    (threeStateCounterexamplePISMG.isStochasticMatrix_transitionMatrix _ _)
    (by
      rw [hQ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [threeStateCesaroMatrixG0, Matrix.mul_apply, Fin.sum_univ_three])
    (B := B)
    (by
      rw [hQ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B, threeStateCesaroMatrixG0, Matrix.mul_apply, Fin.sum_univ_three])

/-- Exact Cesàro limiting matrix $Q^*(f_{(a, b)}, g_1)$ of the 3-state counterexample under
Player II's pure stationary strategy $g_1$. -/
theorem cesaroMatrix_threeState_g1 (a b : Fin 2) :
    threeStateCounterexamplePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (threeStatePureI a b))
      (PureStationaryStrategyII.toStationary (threeStatePureII 1)) =
      threeStateCesaroMatrixG1 := by
  rw [FiniteSemiMarkovGame.cesaroMatrix_def]
  have hQ :
      threeStateCounterexamplePISMG.transitionMatrix
        (PureStationaryStrategyI.toStationary (threeStatePureI a b))
        (PureStationaryStrategyII.toStationary (threeStatePureII 1)) =
      Matrix.of ![![(0 : ℝ), 0, 1], ![0, 0, 1], ![0, 1, 0]] := by
    ext i j
    rw [FiniteSemiMarkovGame.transitionMatrix_pure]
    fin_cases i <;> fin_cases j <;> simp
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), -1 / 4, 1 / 4],
                ![0, 3 / 4, 1 / 4],
                ![0, 1 / 4, 3 / 4]]
  refine cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq
    (threeStateCounterexamplePISMG.isStochasticMatrix_transitionMatrix _ _)
    (by
      rw [hQ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [threeStateCesaroMatrixG1, Matrix.mul_apply, Fin.sum_univ_three])
    (B := B)
    (by
      rw [hQ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B, threeStateCesaroMatrixG1, Matrix.mul_apply, Fin.sum_univ_three])

/-- **Failure of equation (256) on `threeStateCounterexamplePISMG`**: the Cesàro limiting entry
$Q^*(f, g)_{0, 0}$ at state $0 \in S_1$ equals $1/2$ under $g_0$ and $0$ under $g_1$, so it cannot
be written as a function $q^*(0 \mid 0, f)$ of Player I's strategy alone. -/
theorem not_hasSeparableCesaroLimit_threeStateCounterexamplePISMG :
    ¬ threeStateCounterexamplePISMG.HasSeparableCesaroLimit ({0, 1}) ({2}) := by
  intro hsep
  rw [FiniteSemiMarkovGame.hasSeparableCesaroLimit_def] at hsep
  rcases hsep with ⟨q₁, _, hq⟩
  have h0 := (hq 0 (threeStatePureI 0 0) (threeStatePureII 0)).1 0 (by simp)
  have h1 := (hq 0 (threeStatePureI 0 0) (threeStatePureII 1)).1 0 (by simp)
  rw [cesaroMatrix_threeState_g0] at h0
  rw [cesaroMatrix_threeState_g1] at h1
  have heq : (threeStateCesaroMatrixG0 0 0 : ℝ) = threeStateCesaroMatrixG1 0 0 :=
    h0.trans h1.symm
  simp only [threeStateCesaroMatrixG0_apply, threeStateCesaroMatrixG1_apply] at heq
  norm_num at heq

/-- Pure stationary payoff $\phi(s, f_{(a, b)}, g_0)$ in the 3-state counterexample equals $0$
when $a = 0$ and $1$ when $a = 1$, for every initial state $s \in \mathrm{Fin}\,3$. -/
theorem purePayoffMatrix_threeState_g0 (s : Fin 3) (a b : Fin 2) :
    threeStateCounterexamplePISMG.purePayoffMatrix s
      (threeStatePureI a b) (threeStatePureII 0) =
      if a = 0 then 0 else 1 := by
  rw [FiniteSemiMarkovGame.purePayoffMatrix_def, FiniteSemiMarkovGame.cesaroRatioPayoff_def,
    cesaroMatrix_threeState_g0]
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, FiniteSemiMarkovGame.stationaryReward_pure,
      FiniteSemiMarkovGame.stationarySojourn_pure] <;>
    norm_num

/-- Pure stationary payoff $\phi(s, f_{(a, b)}, g_1)$ in the 3-state counterexample equals $1$
when $b = 0$ and $0$ when $b = 1$, for every initial state $s \in \mathrm{Fin}\,3$. -/
theorem purePayoffMatrix_threeState_g1 (s : Fin 3) (a b : Fin 2) :
    threeStateCounterexamplePISMG.purePayoffMatrix s
      (threeStatePureI a b) (threeStatePureII 1) =
      if b = 0 then 1 else 0 := by
  rw [FiniteSemiMarkovGame.purePayoffMatrix_def, FiniteSemiMarkovGame.cesaroRatioPayoff_def,
    cesaroMatrix_threeState_g1]
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, FiniteSemiMarkovGame.stationaryReward_pure,
      FiniteSemiMarkovGame.stationarySojourn_pure] <;>
    norm_num

/-- In `threeStateCounterexamplePISMG`, the $2 \times 2$ submatrix on rows
$\{f_{(0, 0)}, f_{(1, 1)}\}$ and columns $\{g_0, g_1\}$ is
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, which satisfies **Case 1**
(`IsStrictCycleCaseOne`, equations 3.1–3.4). -/
theorem isStrictCycleCaseOne_threeStateCounterexamplePISMG (s : Fin 3) :
    IsStrictCycleCaseOne (threeStateCounterexamplePISMG.purePayoffMatrix s)
      (threeStatePureI 0 0) (threeStatePureI 1 1)
      (threeStatePureII 0) (threeStatePureII 1) := by
  rw [isStrictCycleCaseOne_iff]
  simp [purePayoffMatrix_threeState_g0, purePayoffMatrix_threeState_g1]

/-- **Counterexample to the unqualified $2 \times 2$ submatrix claim in the proof of Theorem 1**
(`main.tex`, line 386):
in `threeStateCounterexamplePISMG`, the $2 \times 2$ submatrix on
$\{f_{(0, 0)}, f_{(1, 1)}\} \times \{g_0, g_1\}$ has no pure saddle point. -/
theorem not_hasTwoByTwoSaddlePoint_threeStateCounterexamplePISMG (s : Fin 3) :
    ¬ HasTwoByTwoSaddlePoint (threeStateCounterexamplePISMG.purePayoffMatrix s)
      (threeStatePureI 0 0) (threeStatePureI 1 1)
      (threeStatePureII 0) (threeStatePureII 1) := by
  rw [hasTwoByTwoSaddlePoint_iff_not_caseOne_and_not_caseTwo]
  intro h
  exact h.1 (isStrictCycleCaseOne_threeStateCounterexamplePISMG s)

/-- Even though the $2 \times 2$ submatrix on $\{f_{(0, 0)}, f_{(1, 1)}\} \times \{g_0, g_1\}$ has
no pure saddle point, the full $4 \times 2$ payoff matrix of `threeStateCounterexamplePISMG` has a
pure saddle point at $(f_{(1, 0)}, g_0)$ with value $1$ for every initial state
$s \in \mathrm{Fin}\,3$, so Theorem 1 holds on `threeStateCounterexamplePISMG`. -/
theorem exists_isOptimalPureSemiStationaryPair_threeStateCounterexamplePISMG :
    threeStateCounterexamplePISMG.IsOptimalPureSemiStationaryPair
      (fun _ ↦ threeStatePureI 1 0) (fun _ ↦ threeStatePureII 0) (fun _ ↦ 1) := by
  rw [FiniteSemiMarkovGame.isOptimalPureSemiStationaryPair_def]
  intro s
  refine ⟨?_, ?_⟩
  · rw [isPureMatrixSaddlePoint_iff]
    refine ⟨fun f₀ ↦ ?_, fun g₀ ↦ ?_⟩
    · have hf : f₀ = threeStatePureI (f₀ 0) (f₀ 1) := by
        funext x
        fin_cases x
        · rfl
        · rfl
        · exact Subsingleton.elim (f₀ 2) 0
      rw [hf, purePayoffMatrix_threeState_g0, purePayoffMatrix_threeState_g0]
      by_cases h : f₀ 0 = 0 <;> simp [h]
    · have hg : g₀ = threeStatePureII (g₀ 2) := by
        funext x
        fin_cases x
        · exact Subsingleton.elim (g₀ 0) 0
        · exact Subsingleton.elim (g₀ 1) 0
        · rfl
      rw [hg, purePayoffMatrix_threeState_g0]
      change (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) ≤
        threeStateCounterexamplePISMG.purePayoffMatrix s
          (threeStatePureI 1 0) (threeStatePureII (g₀ 2))
      have hc : (g₀ 2 : Fin 2) = 0 ∨ (g₀ 2 : Fin 2) = 1 := by
        generalize (g₀ 2 : Fin 2) = c
        fin_cases c <;> simp
      rcases hc with h0 | h1
      · rw [h0, purePayoffMatrix_threeState_g0]
      · rw [h1, purePayoffMatrix_threeState_g1]
        norm_num
  · rw [purePayoffMatrix_threeState_g0]
    norm_num

end ThreeStateCounterexample

end Papers.arxiv_2201_00179
