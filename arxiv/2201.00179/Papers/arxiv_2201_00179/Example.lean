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
# Section 5 Four-State Perfect Information Semi-Markov Game Example

This module formalizes the four-state Perfect Information Semi-Markov Game (PISMG) numerical
example of Section 5 (`main.tex`, lines 403–506) from Sagnik Sinha
and Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect Information Semi-Markov Games*
(`arXiv:2201.00179v1`):

1. **Concrete 4-state PISMG $\Gamma$ (`Papers.arxiv_2201_00179.sectionFivePISMG`,
   lines 404–440)**:
   * State space $S = \mathrm{Fin}\,4$ representing states $\{1, 2, 3, 4\}$, partitioned into
     $S_1 = \{0, 1\}$ (states 1 and 2, where Player II is a dummy: $|A(1)| = |A(2)| = 2$,
     $|B(1)| = |B(2)| = 1$) and $S_2 = \{2, 3\}$ (states 3 and 4, where Player I is a dummy:
     $|A(3)| = |A(4)| = 1$, $|B(3)| = |B(4)| = 2$).
   * Verification of Definition 1
     (`Papers.arxiv_2201_00179.isPerfectInformation_sectionFivePISMG`).
   * The four pure stationary strategies $f_1, f_2, f_3, f_4 \in F_1^s$ (`sectionFivePureI`) and
     $g_1, g_2, g_3, g_4 \in F_2^s$ (`sectionFivePureII`, line 440).
2. **Exact Cesàro limiting matrices $Q^*(f_k, g_l)$ via the Lazari–Lozovanu algorithm
   (`Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f1`, `cesaroMatrix_sectionFive_f2`,
   `cesaroMatrix_sectionFive_f3`, `cesaroMatrix_sectionFive_f4`)**:
   * Exact evaluation of $Q^*(f_k, g_l)$ for all 16 pure stationary strategy pairs $(f_k, g_l)$.
   * Verification that `sectionFivePISMG` satisfies `HasSeparableCesaroLimit {0, 1} {2, 3}`
     (`hasSeparableCesaroLimit_sectionFivePISMG`), so Theorem 1 applies directly
     (`exists_isOptimalPureSemiStationaryPair_sectionFivePISMG`).
3. **Exact and printed undiscounted payoff matrices $A^1, A^2, A^3, A^4$ and optimal pure
   semi-stationary strategies (lines 466–506)**:
   * Exact evaluation of the $4 \times 4$ payoff matrices `sectionFivePISMG.purePayoffMatrix s`
     for every initial state $s \in \mathrm{Fin}\,4$ (`sectionFiveExactPayoffMatrix`) and explicit
     verification of the optimal pure semi-stationary strategy pair $(f_3, f_3, f_1, f_3)$ and
     $(g_3, g_3, g_3, g_2)$ with exact rational value vector
     $\left(\frac{154}{67}, \frac{154}{67}, \frac{29}{10}, \frac{364}{137}\right)$
     (`isOptimalPureSemiStationaryPair_sectionFivePISMG`).
   * Formalization of the printed payoff tables $A^1_{4 \times 4}, A^2_{4 \times 4},
     A^3_{4 \times 4}, A^4_{4 \times 4}$ (lines 477–506) and verification of their pure saddle
     points (`isPureMatrixSaddlePoint_printedMatrixA1`,
     `isPureMatrixSaddlePoint_printedMatrixA2`, `isPureMatrixSaddlePoint_printedMatrixA3`,
     `isPureMatrixSaddlePoint_printedMatrixA4`) alongside the discrepancy witnesses between the
     printed matrices $Q^*(f_k, g_l)$ on lines 441–466 and the stationary equations $Q^* Q = Q^*$.

## Main declarations

* `Papers.arxiv_2201_00179.sectionFiveCardI`, `Papers.arxiv_2201_00179.sectionFiveCardII`,
  `Papers.arxiv_2201_00179.SectionFiveActionI`,
  `Papers.arxiv_2201_00179.SectionFiveActionII`,
  `Papers.arxiv_2201_00179.sectionFivePISMG`,
  `Papers.arxiv_2201_00179.isPerfectInformation_sectionFivePISMG`,
  `Papers.arxiv_2201_00179.sectionFivePureI`,
  `Papers.arxiv_2201_00179.sectionFivePureII`.
* `Papers.arxiv_2201_00179.sectionFiveCesaroF1`,
  `Papers.arxiv_2201_00179.sectionFiveCesaroF2`,
  `Papers.arxiv_2201_00179.sectionFiveCesaroF3`,
  `Papers.arxiv_2201_00179.sectionFiveCesaroF4`,
  `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f1`,
  `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f2`,
  `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f3`,
  `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f4`,
  `Papers.arxiv_2201_00179.hasSeparableCesaroLimit_sectionFivePISMG`.
* `Papers.arxiv_2201_00179.sectionFiveExactPayoffMatrix`,
  `Papers.arxiv_2201_00179.purePayoffMatrix_sectionFive_eq`,
  `Papers.arxiv_2201_00179.sectionFiveOptimalI`,
  `Papers.arxiv_2201_00179.sectionFiveOptimalII`,
  `Papers.arxiv_2201_00179.sectionFiveValueVector`,
  `isOptimalPureSemiStationaryPair_sectionFivePISMG` (in `Papers.arxiv_2201_00179`).
* `Papers.arxiv_2201_00179.printedCesaroF1`, `Papers.arxiv_2201_00179.printedCesaroF2`,
  `Papers.arxiv_2201_00179.printedMatrixA1`, `Papers.arxiv_2201_00179.printedMatrixA2`,
  `Papers.arxiv_2201_00179.printedMatrixA3`, `Papers.arxiv_2201_00179.printedMatrixA4`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_printedMatrixA1`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_printedMatrixA2`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_printedMatrixA3`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_printedMatrixA4`,
  `Papers.arxiv_2201_00179.printedMatrixA1_discrepancies`,
  `Papers.arxiv_2201_00179.printedMatrixA2_discrepancies`,
  `Papers.arxiv_2201_00179.printedMatrixA4_discrepancies`.

## Source correspondence

* `main.tex`:
  * Section 5, four-state PISMG specification and pure stationary strategies (lines 404–440):
    `Papers.arxiv_2201_00179.sectionFivePISMG`,
    `Papers.arxiv_2201_00179.isPerfectInformation_sectionFivePISMG`,
    `Papers.arxiv_2201_00179.sectionFivePureI`,
    `Papers.arxiv_2201_00179.sectionFivePureII`.
  * Section 5, Cesàro limiting matrices $Q^*(f_k, g_l)$ (lines 441–466):
    `Papers.arxiv_2201_00179.sectionFiveCesaroF1`,
    `Papers.arxiv_2201_00179.sectionFiveCesaroF2`,
    `Papers.arxiv_2201_00179.sectionFiveCesaroF3`,
    `Papers.arxiv_2201_00179.sectionFiveCesaroF4`,
    `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f1`,
    `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f2`,
    `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f3`,
    `Papers.arxiv_2201_00179.cesaroMatrix_sectionFive_f4`.
  * Section 5, payoff matrices $A^1, A^2, A^3, A^4$ and optimal pure semi-stationary strategies
    (lines 466–506):
    `Papers.arxiv_2201_00179.sectionFiveExactPayoffMatrix`,
    `Papers.arxiv_2201_00179.purePayoffMatrix_sectionFive_eq`,
    `isOptimalPureSemiStationaryPair_sectionFivePISMG`,
    `Papers.arxiv_2201_00179.printedMatrixA1`,
    `Papers.arxiv_2201_00179.printedMatrixA2`,
    `Papers.arxiv_2201_00179.printedMatrixA3`,
    `Papers.arxiv_2201_00179.printedMatrixA4`.

## Formalization notes

In Section 5 (`main.tex`, lines 441–506, `arXiv:2201.00179v1`), the
printed matrices $Q^*(f_2, g_j)$, $Q^*(f_3, g_j)$, and $Q^*(f_4, g_j)$ reproduce the one-step
transition matrices $Q(f_i, g_j)$ rather than their Cesàro limits, and row 4 of the printed
$Q^*(f_1, g_j)$ is $(1/2, 1/2, 0, 0)$ instead of $(1/4, 1/4, 1/2, 0)$ (since state 4 transitions
with probability $1/2$ to state 1 and $1/2$ to the absorbing state 3; see
`Papers.arxiv_2201_00179.printedCesaroF1_mul_ne_self` and
`Papers.arxiv_2201_00179.printedCesaroF2_mul_ne_self`). This in turn shifts several entries of
the printed payoff tables $A^1, A^2, A^4$ and the printed state-4 value and saddle pair
`(f₁, g₂)` (`0.9` vs exact `(f₃, g₂)` with value `364/137`, see
`Papers.arxiv_2201_00179.printedMatrixA1_discrepancies`,
`Papers.arxiv_2201_00179.printedMatrixA2_discrepancies`, and
`Papers.arxiv_2201_00179.printedMatrixA4_discrepancies`). Both the exact Cesàro payoff matrices
(`Papers.arxiv_2201_00179.sectionFiveExactPayoffMatrix`) and the printed payoff matrices
(`Papers.arxiv_2201_00179.printedMatrixA1`–`printedMatrixA4`) possess pure saddle points for
every initial state. See `Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Finset Matrix ProbabilityTheory

/-! ### 1. Four-State PISMG Specification (Section 5, lines 404–440) -/

section GameSpecification

/-- Number of Player I actions $|A(s)|$ at state $s \in \mathrm{Fin}\,4$ in the Section 5 example:
$2$ actions in states 1 and 2 (`0` and `1`), and $1$ dummy action in states 3 and 4
(`2` and `3`). -/
@[expose, reducible] def sectionFiveCardI : Fin 4 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Number of Player II actions $|B(s)|$ at state $s \in \mathrm{Fin}\,4$ in the Section 5
example: $1$ dummy action in states 1 and 2 (`0` and `1`), and $2$ actions in states 3 and 4
(`2` and `3`). -/
@[expose, reducible] def sectionFiveCardII : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2

instance instNeZeroSectionFiveCardI (s : Fin 4) : NeZero (sectionFiveCardI s) := by
  fin_cases s <;> exact ⟨by decide⟩

instance instNeZeroSectionFiveCardII (s : Fin 4) : NeZero (sectionFiveCardII s) := by
  fin_cases s <;> exact ⟨by decide⟩

/-- Action space $A(s)$ for Player I in the Section 5 example (`Fin 4` indexing states
1, 2, 3, 4): $A(1) = A(2) = \{1, 2\}$ (`Fin 2`) and $A(3) = A(4) = \{1\}$ (`Fin 1`). -/
abbrev SectionFiveActionI (s : Fin 4) : Type :=
  Fin (sectionFiveCardI s)

/-- Action space $B(s)$ for Player II in the Section 5 example:
$B(1) = B(2) = \{1\}$ (`Fin 1`) and $B(3) = B(4) = \{1, 2\}$ (`Fin 2`). -/
abbrev SectionFiveActionII (s : Fin 4) : Type :=
  Fin (sectionFiveCardII s)

/-- Transition probabilities $q(s' \mid s, i, j)$ of the Section 5 example
(`main.tex`, lines 406–435):
* State 1 (`0`): action 1 gives $(1/2, 1/2, 0, 0)$; action 2 gives $(1/3, 2/3, 0, 0)$.
* State 2 (`1`): action 1 gives $(1/2, 1/2, 0, 0)$; action 2 gives $(2/3, 1/3, 0, 0)$.
* State 3 (`2`): both actions give $(0, 0, 1, 0)$.
* State 4 (`3`): both actions give $(1/2, 0, 1/2, 0)$. -/
noncomputable def sectionFiveTransitionProb :
    ∀ s : Fin 4, SectionFiveActionI s → SectionFiveActionII s → Fin 4 → ℝ
  | ⟨0, _⟩, i, _, s' =>
      if i = 0 then
        ![1 / 2, 1 / 2, 0, 0] s'
      else
        ![1 / 3, 2 / 3, 0, 0] s'
  | ⟨1, _⟩, i, _, s' =>
      if i = 0 then
        ![1 / 2, 1 / 2, 0, 0] s'
      else
        ![2 / 3, 1 / 3, 0, 0] s'
  | ⟨2, _⟩, _, _, s' => ![0, 0, 1, 0] s'
  | ⟨3, _⟩, _, _, s' => ![1 / 2, 0, 1 / 2, 0] s'

@[simp]
theorem sectionFiveTransitionProb_zero (i : SectionFiveActionI 0)
    (j : SectionFiveActionII 0) (s' : Fin 4) :
    sectionFiveTransitionProb 0 i j s' =
      if i = 0 then ![1 / 2, 1 / 2, 0, 0] s' else ![1 / 3, 2 / 3, 0, 0] s' := by
  rfl

@[simp]
theorem sectionFiveTransitionProb_one (i : SectionFiveActionI 1)
    (j : SectionFiveActionII 1) (s' : Fin 4) :
    sectionFiveTransitionProb 1 i j s' =
      if i = 0 then ![1 / 2, 1 / 2, 0, 0] s' else ![2 / 3, 1 / 3, 0, 0] s' := by
  rfl

@[simp]
theorem sectionFiveTransitionProb_two (i : SectionFiveActionI 2)
    (j : SectionFiveActionII 2) (s' : Fin 4) :
    sectionFiveTransitionProb 2 i j s' = ![0, 0, 1, 0] s' := by
  rfl

@[simp]
theorem sectionFiveTransitionProb_three (i : SectionFiveActionI 3)
    (j : SectionFiveActionII 3) (s' : Fin 4) :
    sectionFiveTransitionProb 3 i j s' = ![1 / 2, 0, 1 / 2, 0] s' := by
  rfl

/-- Immediate rewards $r(s, i, j)$ of the Section 5 example (lines 406–435):
* State 1 (`0`): action 1 gives $1.1 = 11/10$; action 2 gives $1$.
* State 2 (`1`): action 1 gives $3.1 = 31/10$; action 2 gives $3$.
* State 3 (`2`): action 1 gives $3$; action 2 gives $5.8 = 29/5$.
* State 4 (`3`): action 1 gives $4$; action 2 gives $2$. -/
noncomputable def sectionFiveReward :
    ∀ s : Fin 4, SectionFiveActionI s → SectionFiveActionII s → ℝ
  | ⟨0, _⟩, i, _ => if i = 0 then 11 / 10 else 1
  | ⟨1, _⟩, i, _ => if i = 0 then 31 / 10 else 3
  | ⟨2, _⟩, _, j => if j = 0 then 3 else 29 / 5
  | ⟨3, _⟩, _, j => if j = 0 then 4 else 2

@[simp]
theorem sectionFiveReward_zero (i : SectionFiveActionI 0) (j : SectionFiveActionII 0) :
    sectionFiveReward 0 i j = if i = 0 then 11 / 10 else 1 := by
  rfl

@[simp]
theorem sectionFiveReward_one (i : SectionFiveActionI 1) (j : SectionFiveActionII 1) :
    sectionFiveReward 1 i j = if i = 0 then 31 / 10 else 3 := by
  rfl

@[simp]
theorem sectionFiveReward_two (i : SectionFiveActionI 2) (j : SectionFiveActionII 2) :
    sectionFiveReward 2 i j = if j = 0 then 3 else 29 / 5 := by
  rfl

@[simp]
theorem sectionFiveReward_three (i : SectionFiveActionI 3) (j : SectionFiveActionII 3) :
    sectionFiveReward 3 i j = if j = 0 then 4 else 2 := by
  rfl

/-- Expected sojourn times $\bar{\tau}(s, i, j)$ of the Section 5 example (lines 406–435):
* State 1 (`0`): action 1 gives $1$; action 2 gives $0.9 = 9/10$.
* State 2 (`1`): action 1 gives $1$; action 2 gives $1.1 = 11/10$.
* State 3 (`2`): action 1 gives $1$; action 2 gives $2$.
* State 4 (`3`): action 1 gives $2$; action 2 gives $1.1 = 11/10$. -/
noncomputable def sectionFiveSojourn :
    ∀ s : Fin 4, SectionFiveActionI s → SectionFiveActionII s → ℝ
  | ⟨0, _⟩, i, _ => if i = 0 then 1 else 9 / 10
  | ⟨1, _⟩, i, _ => if i = 0 then 1 else 11 / 10
  | ⟨2, _⟩, _, j => if j = 0 then 1 else 2
  | ⟨3, _⟩, _, j => if j = 0 then 2 else 11 / 10

@[simp]
theorem sectionFiveSojourn_zero (i : SectionFiveActionI 0) (j : SectionFiveActionII 0) :
    sectionFiveSojourn 0 i j = if i = 0 then 1 else 9 / 10 := by
  rfl

@[simp]
theorem sectionFiveSojourn_one (i : SectionFiveActionI 1) (j : SectionFiveActionII 1) :
    sectionFiveSojourn 1 i j = if i = 0 then 1 else 11 / 10 := by
  rfl

@[simp]
theorem sectionFiveSojourn_two (i : SectionFiveActionI 2) (j : SectionFiveActionII 2) :
    sectionFiveSojourn 2 i j = if j = 0 then 1 else 2 := by
  rfl

@[simp]
theorem sectionFiveSojourn_three (i : SectionFiveActionI 3) (j : SectionFiveActionII 3) :
    sectionFiveSojourn 3 i j = if j = 0 then 2 else 11 / 10 := by
  rfl

/-- **The four-state PISMG $\Gamma$ of Section 5**
(`main.tex`, lines 404–440). -/
noncomputable def sectionFivePISMG :
    FiniteSemiMarkovGame (Fin 4) SectionFiveActionI SectionFiveActionII :=
  FiniteSemiMarkovGame.ofExpectedSojourn
    sectionFiveTransitionProb
    (by
      intro s i j s'
      fin_cases s <;> fin_cases s' <;>
        dsimp [sectionFiveTransitionProb] <;> (try split_ifs) <;> norm_num)
    (by
      intro s i j
      fin_cases s
      · fin_cases i <;> norm_num [sectionFiveTransitionProb, Fin.sum_univ_four]
      · fin_cases i <;> norm_num [sectionFiveTransitionProb, Fin.sum_univ_four]
      · norm_num [sectionFiveTransitionProb, Fin.sum_univ_four]
      · norm_num [sectionFiveTransitionProb, Fin.sum_univ_four])
    sectionFiveSojourn
    (by
      intro s i j
      fin_cases s <;> dsimp [sectionFiveSojourn] <;> split_ifs <;> norm_num)
    sectionFiveReward

@[simp]
theorem sectionFivePISMG_transitionProb (s : Fin 4) (i : SectionFiveActionI s)
    (j : SectionFiveActionII s) (s' : Fin 4) :
    sectionFivePISMG.transitionProb s i j s' = sectionFiveTransitionProb s i j s' := by
  simp [sectionFivePISMG]

@[simp]
theorem sectionFivePISMG_expectedSojourn (s : Fin 4) (i : SectionFiveActionI s)
    (j : SectionFiveActionII s) :
    sectionFivePISMG.expectedSojourn s i j = sectionFiveSojourn s i j := by
  simp [sectionFivePISMG]

@[simp]
theorem sectionFivePISMG_reward (s : Fin 4) (i : SectionFiveActionI s)
    (j : SectionFiveActionII s) :
    sectionFivePISMG.reward s i j = sectionFiveReward s i j := by
  simp [sectionFivePISMG]

/-- `sectionFivePISMG` satisfies Definition 1 (`IsPerfectInformation`) with $S_1 = \{0, 1\}$
(states 1 and 2) and $S_2 = \{2, 3\}$ (states 3 and 4). -/
theorem isPerfectInformation_sectionFivePISMG :
    sectionFivePISMG.IsPerfectInformation ({0, 1} : Finset (Fin 4)) ({2, 3}) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro s hs
    fin_cases s
    · rfl
    · rfl
    · simp at hs
    · simp at hs
  · intro s hs
    fin_cases s
    · simp at hs
    · simp at hs
    · rfl
    · rfl

/-- The four pure stationary strategies $f_1, f_2, f_3, f_4 \in F_1^s$ of Player I (line 440),
indexed by `k : Fin 4`:
* `k = 0` ($f_1$): $((1, 0), (1, 0), 1, 1)$, i.e., action `0` in state 1, `0` in state 2.
* `k = 1` ($f_2$): $((1, 0), (0, 1), 1, 1)$, i.e., action `0` in state 1, `1` in state 2.
* `k = 2` ($f_3$): $((0, 1), (1, 0), 1, 1)$, i.e., action `1` in state 1, `0` in state 2.
* `k = 3` ($f_4$): $((0, 1), (0, 1), 1, 1)$, i.e., action `1` in state 1, `1` in state 2. -/
def sectionFivePureI (k : Fin 4) : PureStationaryStrategyI (Fin 4) SectionFiveActionI
  | ⟨0, _⟩ => if k = 0 ∨ k = 1 then 0 else 1
  | ⟨1, _⟩ => if k = 0 ∨ k = 2 then 0 else 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

@[simp]
theorem sectionFivePureI_zero (k : Fin 4) :
    sectionFivePureI k 0 = if k = 0 ∨ k = 1 then 0 else 1 := by
  rfl

@[simp]
theorem sectionFivePureI_one (k : Fin 4) :
    sectionFivePureI k 1 = if k = 0 ∨ k = 2 then 0 else 1 := by
  rfl

@[simp]
theorem sectionFivePureI_two (k : Fin 4) :
    sectionFivePureI k 2 = 0 := by
  rfl

@[simp]
theorem sectionFivePureI_three (k : Fin 4) :
    sectionFivePureI k 3 = 0 := by
  rfl

/-- The four pure stationary strategies $g_1, g_2, g_3, g_4 \in F_2^s$ of Player II (line 440),
indexed by `l : Fin 4`:
* `l = 0` ($g_1$): $(1, 1, (1, 0), (1, 0))$, i.e., action `0` in state 3, `0` in state 4.
* `l = 1` ($g_2$): $(1, 1, (1, 0), (0, 1))$, i.e., action `0` in state 3, `1` in state 4.
* `l = 2` ($g_3$): $(1, 1, (0, 1), (1, 0))$, i.e., action `1` in state 3, `0` in state 4.
* `l = 3` ($g_4$): $(1, 1, (0, 1), (0, 1))$, i.e., action `1` in state 3, `1` in state 4. -/
def sectionFivePureII (l : Fin 4) : PureStationaryStrategyII (Fin 4) SectionFiveActionII
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => if l = 0 ∨ l = 1 then 0 else 1
  | ⟨3, _⟩ => if l = 0 ∨ l = 2 then 0 else 1

@[simp]
theorem sectionFivePureII_zero (l : Fin 4) :
    sectionFivePureII l 0 = 0 := by
  rfl

@[simp]
theorem sectionFivePureII_one (l : Fin 4) :
    sectionFivePureII l 1 = 0 := by
  rfl

@[simp]
theorem sectionFivePureII_two (l : Fin 4) :
    sectionFivePureII l 2 = if l = 0 ∨ l = 1 then 0 else 1 := by
  rfl

@[simp]
theorem sectionFivePureII_three (l : Fin 4) :
    sectionFivePureII l 3 = if l = 0 ∨ l = 2 then 0 else 1 := by
  rfl

theorem exists_sectionFivePureI (f₀ : PureStationaryStrategyI (Fin 4) SectionFiveActionI) :
    ∃ k : Fin 4, f₀ = sectionFivePureI k := by
  have h0 : (f₀ 0 : Fin 2) = 0 ∨ (f₀ 0 : Fin 2) = 1 := by
    generalize (f₀ 0 : Fin 2) = a; fin_cases a <;> simp
  have h1 : (f₀ 1 : Fin 2) = 0 ∨ (f₀ 1 : Fin 2) = 1 := by
    generalize (f₀ 1 : Fin 2) = b; fin_cases b <;> simp
  rcases h0 with h00 | h01 <;> rcases h1 with h10 | h11
  · refine ⟨0, ?_⟩
    funext s; fin_cases s
    · exact h00
    · exact h10
    · exact Subsingleton.elim (f₀ 2) 0
    · exact Subsingleton.elim (f₀ 3) 0
  · refine ⟨1, ?_⟩
    funext s; fin_cases s
    · exact h00
    · exact h11
    · exact Subsingleton.elim (f₀ 2) 0
    · exact Subsingleton.elim (f₀ 3) 0
  · refine ⟨2, ?_⟩
    funext s; fin_cases s
    · exact h01
    · exact h10
    · exact Subsingleton.elim (f₀ 2) 0
    · exact Subsingleton.elim (f₀ 3) 0
  · refine ⟨3, ?_⟩
    funext s; fin_cases s
    · exact h01
    · exact h11
    · exact Subsingleton.elim (f₀ 2) 0
    · exact Subsingleton.elim (f₀ 3) 0

theorem exists_sectionFivePureII (g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII) :
    ∃ l : Fin 4, g₀ = sectionFivePureII l := by
  have h2 : (g₀ 2 : Fin 2) = 0 ∨ (g₀ 2 : Fin 2) = 1 := by
    generalize (g₀ 2 : Fin 2) = a; fin_cases a <;> simp
  have h3 : (g₀ 3 : Fin 2) = 0 ∨ (g₀ 3 : Fin 2) = 1 := by
    generalize (g₀ 3 : Fin 2) = b; fin_cases b <;> simp
  rcases h2 with h20 | h21 <;> rcases h3 with h30 | h31
  · refine ⟨0, ?_⟩
    funext s; fin_cases s
    · exact Subsingleton.elim (g₀ 0) 0
    · exact Subsingleton.elim (g₀ 1) 0
    · exact h20
    · exact h30
  · refine ⟨1, ?_⟩
    funext s; fin_cases s
    · exact Subsingleton.elim (g₀ 0) 0
    · exact Subsingleton.elim (g₀ 1) 0
    · exact h20
    · exact h31
  · refine ⟨2, ?_⟩
    funext s; fin_cases s
    · exact Subsingleton.elim (g₀ 0) 0
    · exact Subsingleton.elim (g₀ 1) 0
    · exact h21
    · exact h30
  · refine ⟨3, ?_⟩
    funext s; fin_cases s
    · exact Subsingleton.elim (g₀ 0) 0
    · exact Subsingleton.elim (g₀ 1) 0
    · exact h21
    · exact h31

end GameSpecification

/-! ### 2. Exact Cesàro Limiting Matrices $Q^*(f_k, g_l)$ (Section 5, lines 441–466) -/

section ExactCesaroMatrices

/-- Exact Cesàro limiting matrix $Q^*(f_1, g_l)$ for $l \in \mathrm{Fin}\,4$. -/
noncomputable def sectionFiveCesaroF1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
              ![1 / 2, 1 / 2, 0, 0],
              ![0, 0, 1, 0],
              ![1 / 4, 1 / 4, 1 / 2, 0]]

theorem sectionFiveCesaroF1_def :
    sectionFiveCesaroF1 =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
                  ![1 / 2, 1 / 2, 0, 0],
                  ![0, 0, 1, 0],
                  ![1 / 4, 1 / 4, 1 / 2, 0]] := by
  rfl

@[simp]
theorem sectionFiveCesaroF1_apply (i j : Fin 4) :
    sectionFiveCesaroF1 i j =
      ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
        ![1 / 2, 1 / 2, 0, 0],
        ![0, 0, 1, 0],
        ![1 / 4, 1 / 4, 1 / 2, 0]] i j := by
  rfl

/-- Exact Cesàro limiting matrix $Q^*(f_2, g_l)$ for $l \in \mathrm{Fin}\,4$. -/
noncomputable def sectionFiveCesaroF2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(4 / 7 : ℝ), 3 / 7, 0, 0],
              ![4 / 7, 3 / 7, 0, 0],
              ![0, 0, 1, 0],
              ![2 / 7, 3 / 14, 1 / 2, 0]]

theorem sectionFiveCesaroF2_def :
    sectionFiveCesaroF2 =
      Matrix.of ![![(4 / 7 : ℝ), 3 / 7, 0, 0],
                  ![4 / 7, 3 / 7, 0, 0],
                  ![0, 0, 1, 0],
                  ![2 / 7, 3 / 14, 1 / 2, 0]] := by
  rfl

@[simp]
theorem sectionFiveCesaroF2_apply (i j : Fin 4) :
    sectionFiveCesaroF2 i j =
      ![![(4 / 7 : ℝ), 3 / 7, 0, 0],
        ![4 / 7, 3 / 7, 0, 0],
        ![0, 0, 1, 0],
        ![2 / 7, 3 / 14, 1 / 2, 0]] i j := by
  rfl

/-- Exact Cesàro limiting matrix $Q^*(f_3, g_l)$ for $l \in \mathrm{Fin}\,4$. -/
noncomputable def sectionFiveCesaroF3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(3 / 7 : ℝ), 4 / 7, 0, 0],
              ![3 / 7, 4 / 7, 0, 0],
              ![0, 0, 1, 0],
              ![3 / 14, 2 / 7, 1 / 2, 0]]

theorem sectionFiveCesaroF3_def :
    sectionFiveCesaroF3 =
      Matrix.of ![![(3 / 7 : ℝ), 4 / 7, 0, 0],
                  ![3 / 7, 4 / 7, 0, 0],
                  ![0, 0, 1, 0],
                  ![3 / 14, 2 / 7, 1 / 2, 0]] := by
  rfl

@[simp]
theorem sectionFiveCesaroF3_apply (i j : Fin 4) :
    sectionFiveCesaroF3 i j =
      ![![(3 / 7 : ℝ), 4 / 7, 0, 0],
        ![3 / 7, 4 / 7, 0, 0],
        ![0, 0, 1, 0],
        ![3 / 14, 2 / 7, 1 / 2, 0]] i j := by
  rfl

/-- Exact Cesàro limiting matrix $Q^*(f_4, g_l)$ for $l \in \mathrm{Fin}\,4$. -/
noncomputable def sectionFiveCesaroF4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
              ![1 / 2, 1 / 2, 0, 0],
              ![0, 0, 1, 0],
              ![1 / 4, 1 / 4, 1 / 2, 0]]

theorem sectionFiveCesaroF4_def :
    sectionFiveCesaroF4 =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
                  ![1 / 2, 1 / 2, 0, 0],
                  ![0, 0, 1, 0],
                  ![1 / 4, 1 / 4, 1 / 2, 0]] := by
  rfl

@[simp]
theorem sectionFiveCesaroF4_apply (i j : Fin 4) :
    sectionFiveCesaroF4 i j =
      ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
        ![1 / 2, 1 / 2, 0, 0],
        ![0, 0, 1, 0],
        ![1 / 4, 1 / 4, 1 / 2, 0]] i j := by
  rfl

private lemma sectionFive_transitionMatrix_eq (k : Fin 4)
    (g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : ∀ i j : Fin 4,
      sectionFiveTransitionProb i (sectionFivePureI k i) (g₀ i) j = Q i j) :
    sectionFivePISMG.transitionMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI k))
      (PureStationaryStrategyII.toStationary g₀) = Q := by
  ext i j
  rw [FiniteSemiMarkovGame.transitionMatrix_pure, sectionFivePISMG_transitionProb]
  exact hQ i j

private lemma cesaroMatrix_sectionFive_cert {k : Fin 4}
    {g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII}
    {Q M B : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : sectionFivePISMG.transitionMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI k))
      (PureStationaryStrategyII.toStationary g₀) = Q)
    (hMQ : M * Q = M) (hB : B * (1 - Q) = 1 - M) :
    sectionFivePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI k))
      (PureStationaryStrategyII.toStationary g₀) = M := by
  rw [FiniteSemiMarkovGame.cesaroMatrix_def]
  exact cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq
    (sectionFivePISMG.isStochasticMatrix_transitionMatrix _ _)
    (by rwa [hQ]) (B := B) (by rwa [hQ])

theorem cesaroMatrix_sectionFive_f1 (g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII) :
    sectionFivePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI 0))
      (PureStationaryStrategyII.toStationary g₀) =
      sectionFiveCesaroF1 := by
  refine cesaroMatrix_sectionFive_cert
    (Q := Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
                      ![1 / 2, 1 / 2, 0, 0],
                      ![0, 0, 1, 0],
                      ![1 / 2, 0, 1 / 2, 0]])
    (B := Matrix.of ![![(1 : ℝ), 0, 0, 0],
                      ![0, 1, 0, 0],
                      ![0, 0, 1, 0],
                      ![1 / 2, 0, 0, 1]]) ?_ ?_ ?_
  · refine sectionFive_transitionMatrix_eq 0 g₀ _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sectionFiveTransitionProb, sectionFivePureI]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF1, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF1, Matrix.mul_apply, Fin.sum_univ_four]

theorem cesaroMatrix_sectionFive_f2 (g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII) :
    sectionFivePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI 1))
      (PureStationaryStrategyII.toStationary g₀) =
      sectionFiveCesaroF2 := by
  refine cesaroMatrix_sectionFive_cert
    (Q := Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
                      ![2 / 3, 1 / 3, 0, 0],
                      ![0, 0, 1, 0],
                      ![1 / 2, 0, 1 / 2, 0]])
    (B := Matrix.of ![![(6 / 7 : ℝ), 0, 0, 0],
                      ![0, 6 / 7, 0, 0],
                      ![0, 0, 1, 0],
                      ![3 / 7, 0, 0, 1]]) ?_ ?_ ?_
  · refine sectionFive_transitionMatrix_eq 1 g₀ _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sectionFiveTransitionProb, sectionFivePureI]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF2, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF2, Matrix.mul_apply, Fin.sum_univ_four]

theorem cesaroMatrix_sectionFive_f3 (g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII) :
    sectionFivePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI 2))
      (PureStationaryStrategyII.toStationary g₀) =
      sectionFiveCesaroF3 := by
  refine cesaroMatrix_sectionFive_cert
    (Q := Matrix.of ![![(1 / 3 : ℝ), 2 / 3, 0, 0],
                      ![1 / 2, 1 / 2, 0, 0],
                      ![0, 0, 1, 0],
                      ![1 / 2, 0, 1 / 2, 0]])
    (B := Matrix.of ![![(6 / 7 : ℝ), 0, 0, 0],
                      ![0, 6 / 7, 0, 0],
                      ![0, 0, 1, 0],
                      ![3 / 7, 0, 0, 1]]) ?_ ?_ ?_
  · refine sectionFive_transitionMatrix_eq 2 g₀ _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sectionFiveTransitionProb, sectionFivePureI]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF3, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF3, Matrix.mul_apply, Fin.sum_univ_four]

theorem cesaroMatrix_sectionFive_f4 (g₀ : PureStationaryStrategyII (Fin 4) SectionFiveActionII) :
    sectionFivePISMG.cesaroMatrix
      (PureStationaryStrategyI.toStationary (sectionFivePureI 3))
      (PureStationaryStrategyII.toStationary g₀) =
      sectionFiveCesaroF4 := by
  refine cesaroMatrix_sectionFive_cert
    (Q := Matrix.of ![![(1 / 3 : ℝ), 2 / 3, 0, 0],
                      ![2 / 3, 1 / 3, 0, 0],
                      ![0, 0, 1, 0],
                      ![1 / 2, 0, 1 / 2, 0]])
    (B := Matrix.of ![![(3 / 4 : ℝ), 0, 0, 0],
                      ![0, 3 / 4, 0, 0],
                      ![0, 0, 1, 0],
                      ![3 / 8, 0, 0, 1]]) ?_ ?_ ?_
  · refine sectionFive_transitionMatrix_eq 3 g₀ _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sectionFiveTransitionProb, sectionFivePureI]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sectionFiveCesaroF4, Matrix.mul_apply, Fin.sum_univ_four]

/-- `sectionFivePISMG` satisfies `HasSeparableCesaroLimit {0, 1} {2, 3}`, confirming that the
hypotheses of Theorem 1 (`exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit`) hold
on the Section 5 example. -/
theorem hasSeparableCesaroLimit_sectionFivePISMG :
    sectionFivePISMG.HasSeparableCesaroLimit ({0, 1} : Finset (Fin 4)) ({2, 3}) := by
  rw [FiniteSemiMarkovGame.hasSeparableCesaroLimit_def]
  let g_def := sectionFivePureII 0
  let f_def := sectionFivePureI 0
  refine ⟨fun s f₀ t ↦
      sectionFivePISMG.cesaroMatrix
        (PureStationaryStrategyI.toStationary f₀)
        (PureStationaryStrategyII.toStationary g_def) s t,
    fun s _ v ↦
      sectionFivePISMG.cesaroMatrix
        (PureStationaryStrategyI.toStationary f_def)
        (PureStationaryStrategyII.toStationary g_def) s v,
    fun s f₀ g₀ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := exists_sectionFivePureI f₀
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    fin_cases k <;> simp
  refine ⟨fun t _ ↦ ?_, fun v hv ↦ ?_⟩
  · rcases hk with rfl | rfl | rfl | rfl
    · exact congr_fun (congr_fun ((cesaroMatrix_sectionFive_f1 g₀).trans
        (cesaroMatrix_sectionFive_f1 g_def).symm) s) t
    · exact congr_fun (congr_fun ((cesaroMatrix_sectionFive_f2 g₀).trans
        (cesaroMatrix_sectionFive_f2 g_def).symm) s) t
    · exact congr_fun (congr_fun ((cesaroMatrix_sectionFive_f3 g₀).trans
        (cesaroMatrix_sectionFive_f3 g_def).symm) s) t
    · exact congr_fun (congr_fun ((cesaroMatrix_sectionFive_f4 g₀).trans
        (cesaroMatrix_sectionFive_f4 g_def).symm) s) t
  · have hv23 : v = 2 ∨ v = 3 := by
      fin_cases v <;> simp at hv ⊢
    rcases hk with rfl | rfl | rfl | rfl
    · exact congr_fun (congr_fun ((cesaroMatrix_sectionFive_f1 g₀).trans
        (cesaroMatrix_sectionFive_f1 g_def).symm) s) v
    · dsimp only
      rw [congr_fun (congr_fun (cesaroMatrix_sectionFive_f2 g₀) s) v,
        congr_fun (congr_fun (cesaroMatrix_sectionFive_f1 g_def) s) v]
      rcases hv23 with rfl | rfl <;> fin_cases s <;>
        norm_num [sectionFiveCesaroF2, sectionFiveCesaroF1]
    · dsimp only
      rw [congr_fun (congr_fun (cesaroMatrix_sectionFive_f3 g₀) s) v,
        congr_fun (congr_fun (cesaroMatrix_sectionFive_f1 g_def) s) v]
      rcases hv23 with rfl | rfl <;> fin_cases s <;>
        norm_num [sectionFiveCesaroF3, sectionFiveCesaroF1]
    · dsimp only
      rw [congr_fun (congr_fun (cesaroMatrix_sectionFive_f4 g₀) s) v,
        congr_fun (congr_fun (cesaroMatrix_sectionFive_f1 g_def) s) v]
      rcases hv23 with rfl | rfl <;> fin_cases s <;>
        norm_num [sectionFiveCesaroF4, sectionFiveCesaroF1]

/-- Direct application of Theorem 1 to `sectionFivePISMG`. -/
theorem exists_isOptimalPureSemiStationaryPair_sectionFivePISMG :
    ∃ (fstar : PureSemiStationaryStrategyI (Fin 4) SectionFiveActionI)
      (gstar : PureSemiStationaryStrategyII (Fin 4) SectionFiveActionII)
      (v : Fin 4 → ℝ),
      sectionFivePISMG.IsOptimalPureSemiStationaryPair fstar gstar v :=
  FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_hasSeparableCesaroLimit
    isPerfectInformation_sectionFivePISMG hasSeparableCesaroLimit_sectionFivePISMG

end ExactCesaroMatrices

/-! ### 3. Exact Undiscounted Payoff Matrices $A^1, A^2, A^3, A^4$ and Optimal Strategies -/

section ExactPayoffMatrices

/-- Exact $4 \times 4$ pure stationary payoff matrices $A^1, A^2, A^3, A^4$ for initial states
$s \in \mathrm{Fin}\,4$ computed from Definition 2 and Equation (219):
* For initial states 1 and 2 (`s = 0` and `s = 1`), rows 1–4 are constant equal to
  $\frac{21}{10} = 2.1$, $\frac{134}{73} \approx 1.8356$, $\frac{154}{67} \approx 2.2985$,
  and $2$.
* For initial state 3 (`s = 2`), every row is $(3, 3, 29/10, 29/10) = (3, 3, 2.9, 2.9)$.
* For initial state 4 (`s = 3`), the four rows are:
  * $f_1$: $(51/20, 51/20, 79/30, 79/30)$,
  * $f_2$: $(344/143, 344/143, 180/71, 180/71)$,
  * $f_3$: $(364/137, 364/137, 560/207, 560/207)$,
  * $f_4$: $(5/2, 5/2, 13/5, 13/5)$. -/
noncomputable def sectionFiveExactPayoffMatrix (s : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (![
    ![![(21 / 10 : ℝ), 21 / 10, 21 / 10, 21 / 10],
      ![134 / 73, 134 / 73, 134 / 73, 134 / 73],
      ![154 / 67, 154 / 67, 154 / 67, 154 / 67],
      ![2, 2, 2, 2]],
    ![![(21 / 10 : ℝ), 21 / 10, 21 / 10, 21 / 10],
      ![134 / 73, 134 / 73, 134 / 73, 134 / 73],
      ![154 / 67, 154 / 67, 154 / 67, 154 / 67],
      ![2, 2, 2, 2]],
    ![![(3 : ℝ), 3, 29 / 10, 29 / 10],
      ![3, 3, 29 / 10, 29 / 10],
      ![3, 3, 29 / 10, 29 / 10],
      ![3, 3, 29 / 10, 29 / 10]],
    ![![(51 / 20 : ℝ), 51 / 20, 79 / 30, 79 / 30],
      ![344 / 143, 344 / 143, 180 / 71, 180 / 71],
      ![364 / 137, 364 / 137, 560 / 207, 560 / 207],
      ![5 / 2, 5 / 2, 13 / 5, 13 / 5]]] s)

theorem sectionFiveExactPayoffMatrix_def :
    sectionFiveExactPayoffMatrix = fun s : Fin 4 ↦
      Matrix.of (![
        ![![(21 / 10 : ℝ), 21 / 10, 21 / 10, 21 / 10],
          ![134 / 73, 134 / 73, 134 / 73, 134 / 73],
          ![154 / 67, 154 / 67, 154 / 67, 154 / 67],
          ![2, 2, 2, 2]],
        ![![(21 / 10 : ℝ), 21 / 10, 21 / 10, 21 / 10],
          ![134 / 73, 134 / 73, 134 / 73, 134 / 73],
          ![154 / 67, 154 / 67, 154 / 67, 154 / 67],
          ![2, 2, 2, 2]],
        ![![(3 : ℝ), 3, 29 / 10, 29 / 10],
          ![3, 3, 29 / 10, 29 / 10],
          ![3, 3, 29 / 10, 29 / 10],
          ![3, 3, 29 / 10, 29 / 10]],
        ![![(51 / 20 : ℝ), 51 / 20, 79 / 30, 79 / 30],
          ![344 / 143, 344 / 143, 180 / 71, 180 / 71],
          ![364 / 137, 364 / 137, 560 / 207, 560 / 207],
          ![5 / 2, 5 / 2, 13 / 5, 13 / 5]]] s) := by
  rfl

@[simp]
theorem sectionFiveExactPayoffMatrix_apply (s i j : Fin 4) :
    sectionFiveExactPayoffMatrix s i j =
      ![![![(21 / 10 : ℝ), 21 / 10, 21 / 10, 21 / 10],
          ![134 / 73, 134 / 73, 134 / 73, 134 / 73],
          ![154 / 67, 154 / 67, 154 / 67, 154 / 67],
          ![2, 2, 2, 2]],
        ![![(21 / 10 : ℝ), 21 / 10, 21 / 10, 21 / 10],
          ![134 / 73, 134 / 73, 134 / 73, 134 / 73],
          ![154 / 67, 154 / 67, 154 / 67, 154 / 67],
          ![2, 2, 2, 2]],
        ![![(3 : ℝ), 3, 29 / 10, 29 / 10],
          ![3, 3, 29 / 10, 29 / 10],
          ![3, 3, 29 / 10, 29 / 10],
          ![3, 3, 29 / 10, 29 / 10]],
        ![![(51 / 20 : ℝ), 51 / 20, 79 / 30, 79 / 30],
          ![344 / 143, 344 / 143, 180 / 71, 180 / 71],
          ![364 / 137, 364 / 137, 560 / 207, 560 / 207],
          ![5 / 2, 5 / 2, 13 / 5, 13 / 5]]] s i j := by
  rfl

theorem purePayoffMatrix_sectionFive_eq (s k l : Fin 4) :
    sectionFivePISMG.purePayoffMatrix s (sectionFivePureI k) (sectionFivePureII l) =
      sectionFiveExactPayoffMatrix s k l := by
  rw [FiniteSemiMarkovGame.purePayoffMatrix_def, FiniteSemiMarkovGame.cesaroRatioPayoff_def]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · rw [cesaroMatrix_sectionFive_f1]
    fin_cases s <;> fin_cases l <;>
      norm_num [sectionFiveCesaroF1, sectionFiveExactPayoffMatrix, mulVec, dotProduct,
        Fin.sum_univ_four, FiniteSemiMarkovGame.stationaryReward_pure,
        FiniteSemiMarkovGame.stationarySojourn_pure, sectionFiveReward, sectionFiveSojourn,
        sectionFivePureI, sectionFivePureII]
  · rw [cesaroMatrix_sectionFive_f2]
    fin_cases s <;> fin_cases l <;>
      norm_num [sectionFiveCesaroF2, sectionFiveExactPayoffMatrix, mulVec, dotProduct,
        Fin.sum_univ_four, FiniteSemiMarkovGame.stationaryReward_pure,
        FiniteSemiMarkovGame.stationarySojourn_pure, sectionFiveReward, sectionFiveSojourn,
        sectionFivePureI, sectionFivePureII]
  · rw [cesaroMatrix_sectionFive_f3]
    fin_cases s <;> fin_cases l <;>
      norm_num [sectionFiveCesaroF3, sectionFiveExactPayoffMatrix, mulVec, dotProduct,
        Fin.sum_univ_four, FiniteSemiMarkovGame.stationaryReward_pure,
        FiniteSemiMarkovGame.stationarySojourn_pure, sectionFiveReward, sectionFiveSojourn,
        sectionFivePureI, sectionFivePureII]
  · rw [cesaroMatrix_sectionFive_f4]
    fin_cases s <;> fin_cases l <;>
      norm_num [sectionFiveCesaroF4, sectionFiveExactPayoffMatrix, mulVec, dotProduct,
        Fin.sum_univ_four, FiniteSemiMarkovGame.stationaryReward_pure,
        FiniteSemiMarkovGame.stationarySojourn_pure, sectionFiveReward, sectionFiveSojourn,
        sectionFivePureI, sectionFivePureII]

/-- Optimal pure semi-stationary strategy $f^* = (f_3, f_3, f_1, f_3)$ for Player I in
`sectionFivePISMG`. -/
def sectionFiveOptimalI : PureSemiStationaryStrategyI (Fin 4) SectionFiveActionI :=
  ![sectionFivePureI 2, sectionFivePureI 2, sectionFivePureI 0, sectionFivePureI 2]

theorem sectionFiveOptimalI_def :
    sectionFiveOptimalI =
      ![sectionFivePureI 2, sectionFivePureI 2, sectionFivePureI 0, sectionFivePureI 2] := by
  rfl

@[simp]
theorem sectionFiveOptimalI_apply (s : Fin 4) :
    sectionFiveOptimalI s =
      ![sectionFivePureI 2, sectionFivePureI 2, sectionFivePureI 0, sectionFivePureI 2] s := by
  rfl

/-- Optimal pure semi-stationary strategy $g^* = (g_3, g_3, g_3, g_2)$ for Player II in
`sectionFivePISMG` (matching line 506 of `main.tex`). -/
def sectionFiveOptimalII : PureSemiStationaryStrategyII (Fin 4) SectionFiveActionII :=
  ![sectionFivePureII 2, sectionFivePureII 2, sectionFivePureII 2, sectionFivePureII 1]

theorem sectionFiveOptimalII_def :
    sectionFiveOptimalII =
      ![sectionFivePureII 2, sectionFivePureII 2, sectionFivePureII 2,
        sectionFivePureII 1] := by
  rfl

@[simp]
theorem sectionFiveOptimalII_apply (s : Fin 4) :
    sectionFiveOptimalII s =
      ![sectionFivePureII 2, sectionFivePureII 2, sectionFivePureII 2,
        sectionFivePureII 1] s := by
  rfl

/-- Exact rational value vector $v = \left(\frac{154}{67}, \frac{154}{67}, \frac{29}{10},
\frac{364}{137}\right)$ of `sectionFivePISMG` (where $\frac{154}{67} \approx 2.2985$ and
$\frac{29}{10} = 2.9$). -/
noncomputable def sectionFiveValueVector : Fin 4 → ℝ :=
  ![154 / 67, 154 / 67, 29 / 10, 364 / 137]

theorem sectionFiveValueVector_def :
    sectionFiveValueVector = ![154 / 67, 154 / 67, 29 / 10, 364 / 137] := by
  rfl

@[simp]
theorem sectionFiveValueVector_apply (s : Fin 4) :
    sectionFiveValueVector s = ![154 / 67, 154 / 67, 29 / 10, 364 / 137] s := by
  rfl

/-- `(sectionFiveOptimalI, sectionFiveOptimalII)` is an optimal pure semi-stationary strategy pair
of `sectionFivePISMG` with value vector `sectionFiveValueVector`. -/
theorem isOptimalPureSemiStationaryPair_sectionFivePISMG :
    sectionFivePISMG.IsOptimalPureSemiStationaryPair
      sectionFiveOptimalI sectionFiveOptimalII sectionFiveValueVector := by
  rw [FiniteSemiMarkovGame.isOptimalPureSemiStationaryPair_def]
  intro s
  refine ⟨?_, ?_⟩
  · rw [isPureMatrixSaddlePoint_iff]
    refine ⟨fun f₀ ↦ ?_, fun g₀ ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := exists_sectionFivePureI f₀
      fin_cases s <;> fin_cases k <;>
        dsimp [sectionFiveOptimalI, sectionFiveOptimalII] <;>
        simp only [purePayoffMatrix_sectionFive_eq] <;>
        norm_num [sectionFiveExactPayoffMatrix]
    · obtain ⟨l, rfl⟩ := exists_sectionFivePureII g₀
      fin_cases s <;> fin_cases l <;>
        dsimp [sectionFiveOptimalI, sectionFiveOptimalII] <;>
        simp only [purePayoffMatrix_sectionFive_eq] <;>
        norm_num [sectionFiveExactPayoffMatrix]
  · fin_cases s <;>
      dsimp [sectionFiveOptimalI, sectionFiveOptimalII, sectionFiveValueVector] <;>
      rw [purePayoffMatrix_sectionFive_eq] <;>
      norm_num [sectionFiveExactPayoffMatrix]

end ExactPayoffMatrices

/-! ### 4. Printed Matrices in Section 5 (lines 441–506) and Discrepancy Analysis -/

section PrintedMatrices

/-- The matrix printed on lines 441–447 of `main.tex` as
$Q^*(f_1, g_1)$, which has $(1/2, 1/2, 0, 0)$ in row 4 instead of $(1/4, 1/4, 1/2, 0)$. -/
noncomputable def printedCesaroF1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
              ![1 / 2, 1 / 2, 0, 0],
              ![0, 0, 1, 0],
              ![1 / 2, 1 / 2, 0, 0]]

theorem printedCesaroF1_def :
    printedCesaroF1 =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
                  ![1 / 2, 1 / 2, 0, 0],
                  ![0, 0, 1, 0],
                  ![1 / 2, 1 / 2, 0, 0]] := by
  rfl

@[simp]
theorem printedCesaroF1_apply (i j : Fin 4) :
    printedCesaroF1 i j =
      ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
        ![1 / 2, 1 / 2, 0, 0],
        ![0, 0, 1, 0],
        ![1 / 2, 1 / 2, 0, 0]] i j := by
  rfl

/-- The matrix printed on lines 448–454 of `main.tex` as
$Q^*(f_2, g_j)$, which equals the one-step transition matrix $Q(f_2, g_j)$ rather than its Cesàro
limit `sectionFiveCesaroF2`. -/
noncomputable def printedCesaroF2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
              ![2 / 3, 1 / 3, 0, 0],
              ![0, 0, 1, 0],
              ![1 / 2, 0, 1 / 2, 0]]

theorem printedCesaroF2_def :
    printedCesaroF2 =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
                  ![2 / 3, 1 / 3, 0, 0],
                  ![0, 0, 1, 0],
                  ![1 / 2, 0, 1 / 2, 0]] := by
  rfl

@[simp]
theorem printedCesaroF2_apply (i j : Fin 4) :
    printedCesaroF2 i j =
      ![![(1 / 2 : ℝ), 1 / 2, 0, 0],
        ![2 / 3, 1 / 3, 0, 0],
        ![0, 0, 1, 0],
        ![1 / 2, 0, 1 / 2, 0]] i j := by
  rfl

/-- Discrepancy witness for `printedCesaroF1` (lines 441–447): multiplying $Q(f_1, g_1)$ by
`printedCesaroF1` does not leave row 4 invariant ($Q \cdot Q_{\mathrm{printed}}^* \ne
Q_{\mathrm{printed}}^*$). -/
theorem printedCesaroF1_mul_ne_self :
    sectionFivePISMG.transitionMatrix
        (PureStationaryStrategyI.toStationary (sectionFivePureI 0))
        (PureStationaryStrategyII.toStationary (sectionFivePureII 0)) *
      printedCesaroF1 ≠
      printedCesaroF1 := by
  intro h
  have h30 := congr_fun (congr_fun h 3) 0
  rw [Matrix.mul_apply] at h30
  norm_num [Fin.sum_univ_four, FiniteSemiMarkovGame.transitionMatrix_pure,
    sectionFiveTransitionProb, sectionFivePureI, printedCesaroF1] at h30

/-- Discrepancy witness for `printedCesaroF2` (lines 448–454): `printedCesaroF2` is not idempotent
($(Q_{\mathrm{printed}}^*)^2 \ne Q_{\mathrm{printed}}^*$). -/
theorem printedCesaroF2_mul_ne_self :
    printedCesaroF2 * printedCesaroF2 ≠ printedCesaroF2 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_four, printedCesaroF2] at h00

/-- The printed payoff matrix $A^1_{4 \times 4}$ for initial state 1
(`main.tex`, lines 477–484). -/
noncomputable def printedMatrixA1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(2.1 : ℝ), 2.1, 2.1, 2.1],
              ![1.8353, 1.8353, 1.8353, 1.8353],
              ![2.2985, 2.2985, 2.2985, 2.2985],
              ![2.2979, 2.112, 2.112, 2.112]]

theorem printedMatrixA1_def :
    printedMatrixA1 =
      Matrix.of ![![(2.1 : ℝ), 2.1, 2.1, 2.1],
                  ![1.8353, 1.8353, 1.8353, 1.8353],
                  ![2.2985, 2.2985, 2.2985, 2.2985],
                  ![2.2979, 2.112, 2.112, 2.112]] := by
  rfl

@[simp]
theorem printedMatrixA1_apply (i j : Fin 4) :
    printedMatrixA1 i j =
      ![![(2.1 : ℝ), 2.1, 2.1, 2.1],
        ![1.8353, 1.8353, 1.8353, 1.8353],
        ![2.2985, 2.2985, 2.2985, 2.2985],
        ![2.2979, 2.112, 2.112, 2.112]] i j := by
  rfl

/-- The printed payoff matrix $A^2_{4 \times 4}$ for initial state 2
(`main.tex`, lines 486–492). -/
noncomputable def printedMatrixA2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(2.1 : ℝ), 2.1, 2, 2.1],
              ![1.8362, 1.8362, 1.8362, 1.8362],
              ![2.2985, 2.2985, 2.2985, 2.2988],
              ![2.2985, 2.1129, 2.1129, 2.1129]]

theorem printedMatrixA2_def :
    printedMatrixA2 =
      Matrix.of ![![(2.1 : ℝ), 2.1, 2, 2.1],
                  ![1.8362, 1.8362, 1.8362, 1.8362],
                  ![2.2985, 2.2985, 2.2985, 2.2988],
                  ![2.2985, 2.1129, 2.1129, 2.1129]] := by
  rfl

@[simp]
theorem printedMatrixA2_apply (i j : Fin 4) :
    printedMatrixA2 i j =
      ![![(2.1 : ℝ), 2.1, 2, 2.1],
        ![1.8362, 1.8362, 1.8362, 1.8362],
        ![2.2985, 2.2985, 2.2985, 2.2988],
        ![2.2985, 2.1129, 2.1129, 2.1129]] i j := by
  rfl

/-- The printed payoff matrix $A^3_{4 \times 4}$ for initial state 3
(`main.tex`, lines 493–499), which coincides identically with the
exact payoff matrix `sectionFiveExactPayoffMatrix 2`. -/
noncomputable def printedMatrixA3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(3 : ℝ), 3, 2.9, 2.9],
              ![3, 3, 2.9, 2.9],
              ![3, 3, 2.9, 2.9],
              ![3, 3, 2.9, 2.9]]

theorem printedMatrixA3_def :
    printedMatrixA3 =
      Matrix.of ![![(3 : ℝ), 3, 2.9, 2.9],
                  ![3, 3, 2.9, 2.9],
                  ![3, 3, 2.9, 2.9],
                  ![3, 3, 2.9, 2.9]] := by
  rfl

@[simp]
theorem printedMatrixA3_apply (i j : Fin 4) :
    printedMatrixA3 i j =
      ![![(3 : ℝ), 3, 2.9, 2.9],
        ![3, 3, 2.9, 2.9],
        ![3, 3, 2.9, 2.9],
        ![3, 3, 2.9, 2.9]] i j := by
  rfl

/-- The printed payoff matrix $A^4_{4 \times 4}$ for initial state 4
(`main.tex`, lines 500–506). -/
noncomputable def printedMatrixA4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(0.9 : ℝ), 0.9, 0.9, 0.9],
              ![0.53, 0.58, 1.2776, 1.2773],
              ![0.4088, 0.4088, 0.4088, 1.2182],
              ![0.4277, 0.4267, 1.2141, 1.2137]]

theorem printedMatrixA4_def :
    printedMatrixA4 =
      Matrix.of ![![(0.9 : ℝ), 0.9, 0.9, 0.9],
                  ![0.53, 0.58, 1.2776, 1.2773],
                  ![0.4088, 0.4088, 0.4088, 1.2182],
                  ![0.4277, 0.4267, 1.2141, 1.2137]] := by
  rfl

@[simp]
theorem printedMatrixA4_apply (i j : Fin 4) :
    printedMatrixA4 i j =
      ![![(0.9 : ℝ), 0.9, 0.9, 0.9],
        ![0.53, 0.58, 1.2776, 1.2773],
        ![0.4088, 0.4088, 0.4088, 1.2182],
        ![0.4277, 0.4267, 1.2141, 1.2137]] i j := by
  rfl

/-- The printed matrix $A^1_{4 \times 4}$ has a pure saddle point at $(f_3, g_3)$ (`(2, 2)`) with
value $2.2985$ (lines 485 and 506). -/
theorem isPureMatrixSaddlePoint_printedMatrixA1 :
    IsPureMatrixSaddlePoint printedMatrixA1 2 2 :=
  isPureMatrixSaddlePoint_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [printedMatrixA1],
      fun j ↦ by fin_cases j <;> norm_num [printedMatrixA1]⟩

/-- The printed matrix $A^2_{4 \times 4}$ has a pure saddle point at $(f_3, g_3)$ (`(2, 2)`) with
value $2.2985$ (line 506). -/
theorem isPureMatrixSaddlePoint_printedMatrixA2 :
    IsPureMatrixSaddlePoint printedMatrixA2 2 2 :=
  isPureMatrixSaddlePoint_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [printedMatrixA2],
      fun j ↦ by fin_cases j <;> norm_num [printedMatrixA2]⟩

/-- The printed matrix $A^3_{4 \times 4}$ equals the exact matrix `sectionFiveExactPayoffMatrix 2`
and has a pure saddle point at $(f_1, g_3)$ (`(0, 2)`) with value $2.9$ (line 506). -/
theorem isPureMatrixSaddlePoint_printedMatrixA3 :
    IsPureMatrixSaddlePoint printedMatrixA3 0 2 :=
  isPureMatrixSaddlePoint_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [printedMatrixA3],
      fun j ↦ by fin_cases j <;> norm_num [printedMatrixA3]⟩

/-- The printed matrix $A^4_{4 \times 4}$ has a pure saddle point at $(f_1, g_2)$ (`(0, 1)`) with
value $0.9$ (line 506). -/
theorem isPureMatrixSaddlePoint_printedMatrixA4 :
    IsPureMatrixSaddlePoint printedMatrixA4 0 1 :=
  isPureMatrixSaddlePoint_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [printedMatrixA4],
      fun j ↦ by fin_cases j <;> norm_num [printedMatrixA4]⟩

/-- Discrepancy witness for `printedMatrixA1` (lines 477–484): row 2 (`f₂`) is printed as
`1.8353` whereas the exact Cesàro ratio at state 1 is `134 / 73 > 1.8353`, and row 4 (`f₄`) is
printed as `(2.2979, 2.112, 2.112, 2.112)` whereas the exact value is `2` (`2 < 21 / 10`),
while the saddle strategy pair `(f₃, g₃)` still has exact value `154 / 67`. -/
theorem printedMatrixA1_discrepancies :
    printedMatrixA1 1 0 < sectionFiveExactPayoffMatrix 0 1 0 ∧
      sectionFiveExactPayoffMatrix 0 3 0 < printedMatrixA1 3 0 ∧
      sectionFiveExactPayoffMatrix 0 3 1 < printedMatrixA1 3 1 := by
  norm_num [printedMatrixA1, sectionFiveExactPayoffMatrix]

/-- Discrepancy witness for `printedMatrixA2` (lines 486–492): `(0, 2)` is printed as `2` whereas
the exact entry is `21 / 10`, and row 4 (`f₄`) differs from the exact value `2`. -/
theorem printedMatrixA2_discrepancies :
    printedMatrixA2 0 2 < sectionFiveExactPayoffMatrix 1 0 2 ∧
      sectionFiveExactPayoffMatrix 1 3 0 < printedMatrixA2 3 0 := by
  norm_num [printedMatrixA2, sectionFiveExactPayoffMatrix]

/-- Discrepancy witness for `printedMatrixA4` (lines 500–506): `A⁴` disagrees with
`sectionFiveExactPayoffMatrix 3` (including at printed `(0, 1)` and exact `(2, 1)`), and
`(sectionFivePureI 0, sectionFivePureII 1)` (`(f₁, g₂)`) is strictly dominated by
`(sectionFivePureI 2, sectionFivePureII 1)` (`(f₃, g₂)`), since `51 / 20 < 364 / 137`. -/
theorem printedMatrixA4_discrepancies :
    printedMatrixA4 0 0 ≠ sectionFiveExactPayoffMatrix 3 0 0 ∧
      printedMatrixA4 2 2 ≠ sectionFiveExactPayoffMatrix 3 2 2 ∧
      sectionFivePISMG.purePayoffMatrix 3 (sectionFivePureI 0) (sectionFivePureII 1) <
        sectionFivePISMG.purePayoffMatrix 3 (sectionFivePureI 2) (sectionFivePureII 1) ∧
      ¬ IsPureMatrixSaddlePoint (sectionFivePISMG.purePayoffMatrix 3)
          (sectionFivePureI 0) (sectionFivePureII 1) := by
  refine ⟨by norm_num [printedMatrixA4, sectionFiveExactPayoffMatrix],
    by norm_num [printedMatrixA4, sectionFiveExactPayoffMatrix], ?_, ?_⟩
  · rw [purePayoffMatrix_sectionFive_eq, purePayoffMatrix_sectionFive_eq]
    norm_num [sectionFiveExactPayoffMatrix]
  · intro h
    have hle := h.row_le (sectionFivePureI 2)
    rw [purePayoffMatrix_sectionFive_eq, purePayoffMatrix_sectionFive_eq] at hle
    norm_num [sectionFiveExactPayoffMatrix] at hle

end PrintedMatrices

end Papers.arxiv_2201_00179
