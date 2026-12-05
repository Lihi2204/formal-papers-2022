module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Vito Fragnelli, Stefano
   Moretti, "Lexicographic Ranking based on Minimal Winning Coalitions", arXiv:2207.07302 (v2),
   https://arxiv.org/abs/2207.07302. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07302.Characterization

import Mathlib.Tactic.FinCases

/-!
# Section 4 (Independence): Examples 7 and 8 (No DM and No AMWC)

This module formalizes Examples 7 and 8 from the end of Section 4 (`\label{sec:ax}`,
`main.tex`, lines 572–598) of Michele Aleandri, Vito Fragnelli,
and Stefano Moretti, *Lexicographic Ranking based on Minimal Winning Coalitions*
(`arXiv:2207.07302v2`), establishing the first two logical independence witnesses for the axioms
of Theorem 1:

- **Example 7 (`\label{non}`, lines 574–579, [No Property 1 / DM])**:
  The singleton-worth ranking solution `noDMSolution` defined by
  $i \, R_{DM}^v \, j \iff v(\{i\}) \ge v(\{j\})$ satisfies Property 2
  (`satisfiesAMWC_noDMSolution`) and Property 3 (`satisfiesILMWC_noDMSolution`), and violates
  Property 1 (`not_satisfiesDesirableMonotonicity_noDMSolution`).
- **Example 8 (`\label{nodca}`, lines 581–598, [No Property 2 / AMWC])**:
  We formalize the minimum-partner index functional
  $B^v(i) = \max_{S \in \mathcal{W}^v_{\min} : i \in S} (\min_{j \in S \setminus \{i\}} j)$
  (`SimpleGame.maxMinPartnerIndex`), verify the paper's values $B^v(3) = B^v(4) = 1$ in
  `example4Game` ($v$) and $B^{v_\pi}(3) = 1$, $B^{v_\pi}(4) = 2$ in `example5Game` ($v_\pi$)
  (`maxMinPartnerIndex_example4Game`, `maxMinPartnerIndex_example5Game`), exhibit the boundary
  and transitivity counterexamples showing why the unguarded tie-breaker in display (585–593) can
  conflict with $i \sim^v j$, fail transitivity on `example8TransitivityGame`
  (`example8_literal_not_totalPreorder`), or reverse under an ILMWC extension
  (`example8DMCounterexampleGame`, `example8ILMWCCounterexampleBase`,
  `example8ILMWCCounterexampleExt`), and prove that the guarded tie-breaking ranking solution
  `noAMWCSolution` satisfies Property 1 (`satisfiesDesirableMonotonicity_noAMWCSolution`) and
  Property 3 (`satisfiesILMWC_noAMWCSolution`) while violating both Property 2
  (`not_satisfiesAMWC_noAMWCSolution`) and the single-direction `SatisfiesAMWCLiteral`
  (`not_satisfiesAMWCLiteral_noAMWCSolution`) on `example4Game` vs `example5Game`.

## Formalization Notes

In Example 8 (`\label{nodca}`, `main.tex`, lines 583–597), the
unguarded $B^v(i) > B^v(j)$ tie-breaker when $\theta_v(i) = \theta_v(j)$ has three edge-case
issues: (a) equally desirable players $i \sim^v j$ can have distinct $B^v$ values
(`example8DMCounterexampleGame`), (b) without equating $B^v$ on $\sim^v$-classes, transitivity can
fail among players sharing $\theta_v$ (`example8TransitivityGame`,
`example8_literal_not_totalPreorder`), and (c) an ILMWC extension adding coalitions of size $> h$
can break a $\theta_v$-tie (`example8ILMWCCounterexampleBase` / `example8ILMWCCounterexampleExt`).
Guarding the $B^v$ tie-breaker by $\sim^v$-invariance and saturation above $h$
(`SimpleGame.CanBreakTies`) yields the total-preorder ranking solution `noAMWCSolution`, which
remains active on `example5Game` ($v_\pi$) and satisfies DM and ILMWC while violating AMWC on
`example4Game` vs `example5Game`.
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Example 7: No Property 1 (Desirable Monotonicity) -/

section Example7

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The ranking solution $R_{DM}$ of Example 7 (`\label{non}`,
`main.tex`, lines 574–579):
$i \, R_{DM}^v \, j \iff v(\{i\}) \ge v(\{j\})$. -/
noncomputable def noDMSolution : RankingSolution N :=
  fun v ↦ totalPreorderOfOrder (fun i ↦ v.toGame {i})

omit [DecidableEq N] in
/-- Definitional expansion of `noDMSolution`. -/
theorem noDMSolution_def :
    (noDMSolution : RankingSolution N) =
      fun v ↦ totalPreorderOfOrder (fun i ↦ v.toGame {i}) := by
  rfl

omit [DecidableEq N] in
/-- Explicit characterization of `noDMSolution v i j`. -/
@[simp]
theorem noDMSolution_apply (v : SimpleGame N) (i j : N) :
    noDMSolution v i j ↔ v.toGame {j} ≤ v.toGame {i} := by
  rw [noDMSolution_def, totalPreorderOfOrder_apply]

omit [DecidableEq N] in
/-- Explicit characterization of the strict part `(noDMSolution v).Strict i j`. -/
theorem noDMSolution_asymmPart_iff (v : SimpleGame N) (i j : N) :
    (noDMSolution v).Strict i j ↔ v.toGame {j} < v.toGame {i} := by
  rw [noDMSolution_def]
  exact strict_totalPreorderOfOrder (fun x ↦ v.toGame {x}) i j

/-- For any simple game $v$ and player $x \in N$, the singleton $\{x\}$ is winning in $v$ if and
only if $\{x\} \in \mathcal{W}^v_{\min}$. -/
theorem SimpleGame.singleton_mem_winning_iff_mem_minWinningCoalitions
    (v : SimpleGame N) (x : N) :
    {x} ∈ v.winning ↔ {x} ∈ v.minWinningCoalitions := by
  refine ⟨fun hwin ↦ ?_, v.winning_of_mem_minWinningCoalitions⟩
  rw [GameTheory.Coalition.SimpleGame.mem_minWinningCoalitions]
  refine ⟨hwin, fun T hT ↦ ?_⟩
  have hTeq : T = ∅ := ssubset_singleton_iff.mp hT
  subst hTeq
  exact v.empty_notMem

/-- For any simple game $v$ and player $x \in N$, $v(\{x\}) = 1$ if
$\{x\} \in \mathcal{W}^v_{\min}$ and $v(\{x\}) = 0$ otherwise. -/
theorem SimpleGame.toGame_singleton_eq_ite (v : SimpleGame N) (x : N) :
    v.toGame {x} = if {x} ∈ v.minWinningCoalitions then 1 else 0 := by
  split_ifs with h
  · exact v.toGame_of_mem ((v.singleton_mem_winning_iff_mem_minWinningCoalitions x).mpr h)
  · exact v.toGame_of_notMem
      (mt (v.singleton_mem_winning_iff_mem_minWinningCoalitions x).mp h)

/-- Under an AMWC pair $(v, v_\pi, i, j, \pi)$ with $i \neq j$, singleton minimal winning
coalitions for $i$ and $j$ are preserved: $\{i\} \in \mathcal{W}^v_{\min} \iff \{i\} \in
\mathcal{W}^{v_\pi}_{\min}$ and $\{j\} \in \mathcal{W}^v_{\min} \iff \{j\} \in
\mathcal{W}^{v_\pi}_{\min}$. -/
theorem IsAMWCPair.singleton_mem_minWinningCoalitions_iff {v v_π : SimpleGame N} {i j : N}
    {π : Equiv.Perm (SubcoalitionWithout N i j)} (hπ : IsAMWCPair v v_π i j π) :
    ({i} ∈ v.minWinningCoalitions ↔ {i} ∈ v_π.minWinningCoalitions) ∧
    ({j} ∈ v.minWinningCoalitions ↔ {j} ∈ v_π.minWinningCoalitions) := by
  rw [isAMWCPair_iff] at hπ
  let emptySub : SubcoalitionWithout N i j := ⟨∅, notMem_empty i, notMem_empty j⟩
  have hπ_empty : (π emptySub).1 = ∅ := by
    rw [← card_eq_zero, hπ.1 emptySub, card_empty]
  have hi := hπ.2.1 emptySub
  have hj := hπ.2.2 emptySub
  dsimp only [emptySub] at hi hj
  rw [hπ_empty] at hj
  simp only [empty_union] at hi hj
  exact ⟨hi, hj⟩

/-- Example 7 (`\label{non}`, `main.tex`, line 578):
The ranking solution $R_{DM}$ (`noDMSolution`) satisfies Property 2 (AMWC). -/
theorem satisfiesAMWC_noDMSolution : SatisfiesAMWC (noDMSolution (N := N)) := by
  rw [satisfiesAMWC_iff]
  intro v v_π i j π hπ
  obtain ⟨hi, hj⟩ := hπ.singleton_mem_minWinningCoalitions_iff
  rw [noDMSolution_apply, noDMSolution_apply, noDMSolution_apply, noDMSolution_apply,
    v.toGame_singleton_eq_ite i, v.toGame_singleton_eq_ite j,
    v_π.toGame_singleton_eq_ite i, v_π.toGame_singleton_eq_ite j]
  simp only [hi, hj, and_self]

/-- Example 7 (`\label{non}`, `main.tex`, line 578):
The ranking solution $R_{DM}$ (`noDMSolution`) satisfies Property 3 (ILMWC). -/
theorem satisfiesILMWC_noDMSolution : SatisfiesILMWC (noDMSolution (N := N)) := by
  rw [satisfiesILMWC_iff]
  intro v v' i j 𝒮_h hext hP
  rw [isILMWCExtension_iff] at hext
  rw [noDMSolution_asymmPart_iff, v.toGame_singleton_eq_ite i,
    v.toGame_singleton_eq_ite j] at hP
  rw [noDMSolution_asymmPart_iff, v'.toGame_singleton_eq_ite i,
    v'.toGame_singleton_eq_ite j]
  have hi_mem : {i} ∈ v.minWinningCoalitions := by
    by_contra hi
    simp only [hi, ↓reduceIte] at hP
    split_ifs at hP
    · exact absurd hP zero_le_one.not_gt
    · exact lt_irrefl _ hP
  have hj_notMem : {j} ∉ v.minWinningCoalitions := by
    intro hj
    simp only [hi_mem, hj, ↓reduceIte] at hP
    exact lt_irrefl _ hP
  have hmax_pos : 1 ≤ v.maxCoalitionSizePair i j := by
    have := v.card_le_maxCoalitionSizePair (i := i) (j := j) hi_mem
      (Or.inl (mem_singleton_self i))
    simpa using this
  have hi_mem' : {i} ∈ v'.minWinningCoalitions := by
    rw [hext.2]
    exact mem_union_left _ hi_mem
  have hj_notMem' : {j} ∉ v'.minWinningCoalitions := by
    rw [hext.2, mem_union, not_or]
    refine ⟨hj_notMem, fun hj𝒮 ↦ ?_⟩
    have hlt := hext.1 {j} hj𝒮
    rw [card_singleton] at hlt
    omega
  simp [hi_mem', hj_notMem']

/-- Example 7 (`\label{non}`, `main.tex`, line 578):
The ranking solution $R_{DM}$ (`noDMSolution`) does NOT satisfy Property 1 (Desirable Monotonicity).
In `example4Game`, player `1` (index `0`) is strictly more desirable than player `2` (index `1`),
yet $v(\{1\}) = v(\{2\}) = 0$, so $1 \, I_{DM}^v \, 2$ and $\neg(1 \, P_{DM}^v \, 2)$. -/
theorem not_satisfiesDesirableMonotonicity_noDMSolution :
    ¬ SatisfiesDesirableMonotonicity (noDMSolution (N := Fin 5)) := by
  rw [satisfiesDesirableMonotonicity_iff]
  intro hDM
  have hstrict : example4Game.StrictlyDesirable 0 1 := desirability_example4Game.1
  have hP : (noDMSolution example4Game).Strict 0 1 := (hDM example4Game 0 1).2 hstrict
  rw [noDMSolution_asymmPart_iff, example4Game.toGame_singleton_eq_ite 0,
    example4Game.toGame_singleton_eq_ite 1, minWinningCoalitions_example4Game] at hP
  have h0 : ({(0 : Fin 5)} : Finset (Fin 5)) ∉ example4MinCoalitions := by decide
  have h1 : ({(1 : Fin 5)} : Finset (Fin 5)) ∉ example4MinCoalitions := by decide
  simp only [h0, h1, ↓reduceIte] at hP
  exact lt_irrefl (0 : ℝ) hP

end Example7

/-! ### 2. Example 8: No Property 2 (Anonymity of Minimal Winning Coalitions) -/

section Example8

/-- Minimum 1-based partner index $\min_{j \in S \setminus \{i\}} (j + 1)$ of coalition $S$ for
player $i \in \mathrm{Fin}\,(n + 1)$ (returning `0` if $S \setminus \{i\} = \emptyset$). -/
def SimpleGame.minPartnerIndex {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℕ :=
  ((S.erase i).image fun j ↦ j.val + 1).min.getD 0

/-- Definitional expansion of `SimpleGame.minPartnerIndex`. -/
theorem SimpleGame.minPartnerIndex_def {n : ℕ} (S : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) :
    SimpleGame.minPartnerIndex S i =
      ((S.erase i).image fun j ↦ j.val + 1).min.getD 0 := by
  rfl

/-- The functional $B^v(i) = \max_{S \in \mathcal{W}^v_{\min} : i \in S}
(\min_{j \in S \setminus \{i\}} j)$ of Example 8 (`\label{nodca}`,
`main.tex`, line 583), using 1-based player indices $1, \dots, n+1$
on $\mathrm{Fin}\,(n + 1)$. -/
noncomputable def SimpleGame.maxMinPartnerIndex {n : ℕ} (v : SimpleGame (Fin (n + 1)))
    (i : Fin (n + 1)) : ℕ :=
  ((v.minWinningCoalitions.filter (i ∈ ·)).image
    fun S ↦ SimpleGame.minPartnerIndex S i).max.getD 0

/-- Definitional expansion of `SimpleGame.maxMinPartnerIndex`. -/
theorem SimpleGame.maxMinPartnerIndex_def {n : ℕ} (v : SimpleGame (Fin (n + 1)))
    (i : Fin (n + 1)) :
    v.maxMinPartnerIndex i =
      ((v.minWinningCoalitions.filter (i ∈ ·)).image
        fun S ↦ SimpleGame.minPartnerIndex S i).max.getD 0 := by
  rfl

/-- In `example4Game` ($v$ of Example 5), $B^v(3) = 1$ and $B^v(4) = 1$ (for players `3` and `4`,
indices `2` and `3`), matching `main.tex`, line 597. -/
theorem maxMinPartnerIndex_example4Game :
    example4Game.maxMinPartnerIndex 2 = 1 ∧ example4Game.maxMinPartnerIndex 3 = 1 := by
  have hmwc : (example4Game : SimpleGame (Fin (4 + 1))).minWinningCoalitions =
      example4MinCoalitions := minWinningCoalitions_example4Game
  simp only [SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def, hmwc]
  decide

/-- In `example5Game` ($v_\pi$ of Example 5), $B^{v_\pi}(3) = 1$ and $B^{v_\pi}(4) = 2$ (for
players `3` and `4`, indices `2` and `3`), matching `main.tex`,
line 597. -/
theorem maxMinPartnerIndex_example5Game :
    example5Game.maxMinPartnerIndex 2 = 1 ∧ example5Game.maxMinPartnerIndex 3 = 2 := by
  have hmwc : (example5Game : SimpleGame (Fin (4 + 1))).minWinningCoalitions =
      example5MinCoalitions := minWinningCoalitions_example5Game
  simp only [SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def, hmwc]
  decide

/-! #### 2a. Edge-case and transitivity counterexamples for the unguarded $B^v$ tie-breaker -/

/-- Counterexample showing that equally desirable players $i \sim^v j$ can have different values
of $B^v$: in the 4-player simple game with minimal winning coalitions
$\mathcal{W}^v_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 3, 4\}\}$ (`{{0, 1}, {0, 2}, {1, 2, 3}}`),
players `2` and `3` (indices `1` and `2`) satisfy $2 \sim^v 3$, yet $B^v(2) = 3 \neq 2 = B^v(3)$.
-/
@[expose]
def example8DMCounterexampleCoalitions : Finset (Finset (Fin 4)) :=
  {{0, 1}, {0, 2}, {1, 2, 3}}

/-- Definitional expansion of `example8DMCounterexampleCoalitions`. -/
theorem example8DMCounterexampleCoalitions_def :
    example8DMCounterexampleCoalitions = {{0, 1}, {0, 2}, {1, 2, 3}} := rfl

/-- `example8DMCounterexampleCoalitions` is nonempty, avoids `∅`, and is an inclusion antichain. -/
theorem example8DMCounterexampleCoalitions_valid :
    example8DMCounterexampleCoalitions.Nonempty ∧
    ∅ ∉ example8DMCounterexampleCoalitions ∧
    IsAntichain (· ⊆ ·) (example8DMCounterexampleCoalitions : Set (Finset (Fin 4))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ example8DMCounterexampleCoalitions,
    ∀ B ∈ example8DMCounterexampleCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The 4-player simple game with minimal winning coalitions
$\{\{1, 2\}, \{1, 3\}, \{2, 3, 4\}\}$. -/
def example8DMCounterexampleGame : SimpleGame (Fin 4) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example8DMCounterexampleCoalitions
    example8DMCounterexampleCoalitions_valid.1 example8DMCounterexampleCoalitions_valid.2.1

/-- Definitional expansion of `example8DMCounterexampleGame`. -/
theorem example8DMCounterexampleGame_def :
    example8DMCounterexampleGame =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example8DMCounterexampleCoalitions
        example8DMCounterexampleCoalitions_valid.1
        example8DMCounterexampleCoalitions_valid.2.1 := by
  rfl

/-- Winning coalition membership in `example8DMCounterexampleGame`. -/
@[simp]
theorem mem_example8DMCounterexampleGame_winning_iff {S : Finset (Fin 4)} :
    S ∈ example8DMCounterexampleGame.winning ↔
      ∃ W ∈ example8DMCounterexampleCoalitions, W ⊆ S := by
  rw [example8DMCounterexampleGame_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- Minimal winning coalitions of `example8DMCounterexampleGame`. -/
@[simp]
theorem minWinningCoalitions_example8DMCounterexampleGame :
    example8DMCounterexampleGame.minWinningCoalitions = example8DMCounterexampleCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example8DMCounterexampleCoalitions_valid.1
    example8DMCounterexampleCoalitions_valid.2.1
    example8DMCounterexampleCoalitions_valid.2.2

/-- In `example8DMCounterexampleGame`, players `2` and `3` (indices `1` and `2`) are equally
desirable ($2 \sim^v 3$), yet $B^v(2) = 3 \neq 2 = B^v(3)$. -/
theorem equallyDesirable_and_maxMinPartnerIndex_ne_example8DMCounterexampleGame :
    example8DMCounterexampleGame.EquallyDesirable 1 2 ∧
    example8DMCounterexampleGame.maxMinPartnerIndex 1 = 3 ∧
    example8DMCounterexampleGame.maxMinPartnerIndex 2 = 2 := by
  have hmwc :
      (example8DMCounterexampleGame : SimpleGame (Fin (3 + 1))).minWinningCoalitions =
        example8DMCounterexampleCoalitions :=
    minWinningCoalitions_example8DMCounterexampleGame
  simp only [GameTheory.Coalition.SimpleGame.equallyDesirable_iff,
    GameTheory.Coalition.SimpleGame.desirable_iff,
    mem_example8DMCounterexampleGame_winning_iff,
    SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def, hmwc]
  decide

/-- Minimal winning coalitions of the 5-player transitivity counterexample game
$\mathcal{W}^v_{\min} = \{\{1, 3\}, \{1, 4\}, \{2, 3\}, \{2, 4\}, \{3, 4, 5\}, \{1, 2, 5\}\}$
(`{{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3, 4}, {0, 1, 4}}`), showing that the unguarded $B^v$
tie-breaker fails transitivity when $B^v$ is not constant on $\sim^v$-classes. -/
@[expose]
def example8TransitivityCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3, 4}, {0, 1, 4}}

/-- Definitional expansion of `example8TransitivityCoalitions`. -/
theorem example8TransitivityCoalitions_def :
    example8TransitivityCoalitions =
      {{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3, 4}, {0, 1, 4}} := rfl

/-- `example8TransitivityCoalitions` is nonempty, avoids `∅`, and is an inclusion antichain. -/
theorem example8TransitivityCoalitions_valid :
    example8TransitivityCoalitions.Nonempty ∧
    ∅ ∉ example8TransitivityCoalitions ∧
    IsAntichain (· ⊆ ·) (example8TransitivityCoalitions : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ example8TransitivityCoalitions,
    ∀ B ∈ example8TransitivityCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The 5-player simple game with minimal winning coalitions
`example8TransitivityCoalitions`. -/
def example8TransitivityGame : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example8TransitivityCoalitions
    example8TransitivityCoalitions_valid.1 example8TransitivityCoalitions_valid.2.1

/-- Definitional expansion of `example8TransitivityGame`. -/
theorem example8TransitivityGame_def :
    example8TransitivityGame =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example8TransitivityCoalitions
        example8TransitivityCoalitions_valid.1
        example8TransitivityCoalitions_valid.2.1 := by
  rfl

/-- Winning coalition membership in `example8TransitivityGame`. -/
@[simp]
theorem mem_example8TransitivityGame_winning_iff {S : Finset (Fin 5)} :
    S ∈ example8TransitivityGame.winning ↔
      ∃ W ∈ example8TransitivityCoalitions, W ⊆ S := by
  rw [example8TransitivityGame_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- Minimal winning coalitions of `example8TransitivityGame`. -/
@[simp]
theorem minWinningCoalitions_example8TransitivityGame :
    example8TransitivityGame.minWinningCoalitions = example8TransitivityCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example8TransitivityCoalitions_valid.1
    example8TransitivityCoalitions_valid.2.1
    example8TransitivityCoalitions_valid.2.2

/-- In `example8TransitivityGame`:
1. players `3` and `4` (indices `2` and `3`) satisfy $3 \sim^v 4$,
2. players `1` and `4` (indices `0` and `3`) are desirability-incomparable with
   $\theta_v(1) = \theta_v(4)$ and $B^v(1) = 4 > 3 = B^v(4)$, and
3. players `1` and `3` (indices `0` and `2`) are desirability-incomparable with
   $\theta_v(1) = \theta_v(3)$ and $B^v(1) = 4 = B^v(3)$.
Consequently, no `TotalPreorder (Fin 5)` on `example8TransitivityGame` can simultaneously satisfy
the literal clauses of Example 8's unguarded display (`\label{nodca}`,
`main.tex`, lines 585–593). -/
theorem example8_literal_not_totalPreorder :
    example8TransitivityGame.EquallyDesirable 2 3 ∧
    (¬ example8TransitivityGame.Desirable 0 3 ∧
      ¬ example8TransitivityGame.Desirable 3 0 ∧
      example8TransitivityGame.theta 0 = example8TransitivityGame.theta 3 ∧
      example8TransitivityGame.maxMinPartnerIndex 3 <
        example8TransitivityGame.maxMinPartnerIndex 0) ∧
    (¬ example8TransitivityGame.Desirable 0 2 ∧
      ¬ example8TransitivityGame.Desirable 2 0 ∧
      example8TransitivityGame.theta 0 = example8TransitivityGame.theta 2 ∧
      example8TransitivityGame.maxMinPartnerIndex 0 =
        example8TransitivityGame.maxMinPartnerIndex 2) ∧
    ¬ ∃ R : TotalPreorder (Fin 5),
      (example8TransitivityGame.EquallyDesirable 2 3 → R.Indiff 2 3) ∧
      ((¬ example8TransitivityGame.Desirable 0 3 ∧
        ¬ example8TransitivityGame.Desirable 3 0 ∧
        example8TransitivityGame.theta 0 = example8TransitivityGame.theta 3 ∧
        example8TransitivityGame.maxMinPartnerIndex 3 <
          example8TransitivityGame.maxMinPartnerIndex 0) → R.Strict 0 3) ∧
      ((¬ example8TransitivityGame.Desirable 0 2 ∧
        ¬ example8TransitivityGame.Desirable 2 0 ∧
        example8TransitivityGame.theta 0 = example8TransitivityGame.theta 2 ∧
        example8TransitivityGame.maxMinPartnerIndex 0 =
          example8TransitivityGame.maxMinPartnerIndex 2) → R.Indiff 0 2) := by
  have hmwc :
      (example8TransitivityGame : SimpleGame (Fin (4 + 1))).minWinningCoalitions =
        example8TransitivityCoalitions :=
    minWinningCoalitions_example8TransitivityGame
  have h23 : example8TransitivityGame.EquallyDesirable 2 3 := by
    simp only [GameTheory.Coalition.SimpleGame.equallyDesirable_iff,
      GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example8TransitivityGame_winning_iff]
    decide
  have h03_des : ¬ example8TransitivityGame.Desirable 0 3 ∧
      ¬ example8TransitivityGame.Desirable 3 0 := by
    simp only [GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example8TransitivityGame_winning_iff]
    decide
  have h03_th : example8TransitivityGame.theta 0 = example8TransitivityGame.theta 3 := by
    funext m
    simp only [SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter, hmwc]
    revert m; decide
  have h03_B : example8TransitivityGame.maxMinPartnerIndex 3 <
      example8TransitivityGame.maxMinPartnerIndex 0 := by
    simp only [SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def, hmwc]
    decide
  have h02_des : ¬ example8TransitivityGame.Desirable 0 2 ∧
      ¬ example8TransitivityGame.Desirable 2 0 := by
    simp only [GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example8TransitivityGame_winning_iff]
    decide
  have h02_th : example8TransitivityGame.theta 0 = example8TransitivityGame.theta 2 := by
    funext m
    simp only [SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter, hmwc]
    revert m; decide
  have h02_B : example8TransitivityGame.maxMinPartnerIndex 0 =
      example8TransitivityGame.maxMinPartnerIndex 2 := by
    simp only [SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def, hmwc]
    decide
  have h03 : ¬ example8TransitivityGame.Desirable 0 3 ∧
      ¬ example8TransitivityGame.Desirable 3 0 ∧
      example8TransitivityGame.theta 0 = example8TransitivityGame.theta 3 ∧
      example8TransitivityGame.maxMinPartnerIndex 3 <
        example8TransitivityGame.maxMinPartnerIndex 0 :=
    ⟨h03_des.1, h03_des.2, h03_th, h03_B⟩
  have h02 : ¬ example8TransitivityGame.Desirable 0 2 ∧
      ¬ example8TransitivityGame.Desirable 2 0 ∧
      example8TransitivityGame.theta 0 = example8TransitivityGame.theta 2 ∧
      example8TransitivityGame.maxMinPartnerIndex 0 =
        example8TransitivityGame.maxMinPartnerIndex 2 :=
    ⟨h02_des.1, h02_des.2, h02_th, h02_B⟩
  refine ⟨h23, h03, h02, ?_⟩
  rintro ⟨R, hR23, hR03, hR02⟩
  have hI03 : R.Indiff 0 3 := R.indiff_trans (hR02 h02) (hR23 h23)
  have hP03 : R.Strict 0 3 := hR03 h03
  rw [GameTheory.WeakOrderPref.indiff_iff] at hI03
  rw [GameTheory.WeakOrderPref.strict_iff] at hP03
  exact hP03.2 hI03.2

/-- In `example8TransitivityGame`, no `TotalPreorder (Fin 5)` can satisfy the `i ~^v j`
indifference clause and the $B^v$-strict clause while restricting strict preference `R.Strict`
to the clauses printed in Example 8's unguarded display (`\label{nodca}`,
`main.tex`, lines 588–590). -/
theorem example8_literal_rules_not_totalPreorder :
    ¬ ∃ R : TotalPreorder (Fin 5),
      (∀ i j, example8TransitivityGame.EquallyDesirable i j → R.Indiff i j) ∧
      (∀ i j,
        ¬ example8TransitivityGame.Desirable i j →
        ¬ example8TransitivityGame.Desirable j i →
        example8TransitivityGame.theta i = example8TransitivityGame.theta j →
        example8TransitivityGame.maxMinPartnerIndex j <
          example8TransitivityGame.maxMinPartnerIndex i → R.Strict i j) ∧
      (∀ i j, R.Strict i j →
        lexGt (example8TransitivityGame.theta i) (example8TransitivityGame.theta j) ∨
        (¬ example8TransitivityGame.Desirable i j ∧
          ¬ example8TransitivityGame.Desirable j i ∧
          example8TransitivityGame.theta i = example8TransitivityGame.theta j ∧
          example8TransitivityGame.maxMinPartnerIndex j <
            example8TransitivityGame.maxMinPartnerIndex i)) := by
  obtain ⟨_, _, h02, hnot⟩ := example8_literal_not_totalPreorder
  rintro ⟨R, hEq, hB, hOnly⟩
  have hI02 : R.Indiff 0 2 := by
    rcases R.trichotomy 0 2 with h02_lt | h02_eq | h20_lt
    · exfalso
      rcases hOnly 0 2 h02_lt with hlex | hcond
      · rw [h02.2.2.1, lexGt_def] at hlex
        exact lt_irrefl _ hlex
      · have hlt := hcond.2.2.2
        rw [h02.2.2.2] at hlt
        exact lt_irrefl _ hlt
    · exact h02_eq
    · exfalso
      rcases hOnly 2 0 h20_lt with hlex | hcond
      · rw [h02.2.2.1, lexGt_def] at hlex
        exact lt_irrefl _ hlex
      · have hlt := hcond.2.2.2
        rw [h02.2.2.2] at hlt
        exact lt_irrefl _ hlt
  exact hnot ⟨R, fun h ↦ hEq 2 3 h, fun h ↦ hB 0 3 h.1 h.2.1 h.2.2.1 h.2.2.2, fun _ ↦ hI02⟩

/-- Base game $\mathcal{W}^v_{\min} = \{\{1, 3\}, \{2, 4\}\}$ (`{{0, 2}, {1, 3}}`) on `Fin 5`
showing that the unguarded $B^v$ tie-breaker in Example 8 can be reversed by an ILMWC extension. -/
@[expose]
def example8ILMWCCounterexampleBaseCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 3}}

/-- Definitional expansion of `example8ILMWCCounterexampleBaseCoalitions`. -/
theorem example8ILMWCCounterexampleBaseCoalitions_def :
    example8ILMWCCounterexampleBaseCoalitions = {{0, 2}, {1, 3}} := rfl

/-- `example8ILMWCCounterexampleBaseCoalitions` is valid. -/
theorem example8ILMWCCounterexampleBaseCoalitions_valid :
    example8ILMWCCounterexampleBaseCoalitions.Nonempty ∧
    ∅ ∉ example8ILMWCCounterexampleBaseCoalitions ∧
    IsAntichain (· ⊆ ·) (example8ILMWCCounterexampleBaseCoalitions : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ example8ILMWCCounterexampleBaseCoalitions,
    ∀ B ∈ example8ILMWCCounterexampleBaseCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The base game $v$ with $\mathcal{W}^v_{\min} = \{\{1, 3\}, \{2, 4\}\}$. -/
def example8ILMWCCounterexampleBase : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example8ILMWCCounterexampleBaseCoalitions
    example8ILMWCCounterexampleBaseCoalitions_valid.1
    example8ILMWCCounterexampleBaseCoalitions_valid.2.1

/-- Definitional expansion of `example8ILMWCCounterexampleBase`. -/
theorem example8ILMWCCounterexampleBase_def :
    example8ILMWCCounterexampleBase =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions
        example8ILMWCCounterexampleBaseCoalitions
        example8ILMWCCounterexampleBaseCoalitions_valid.1
        example8ILMWCCounterexampleBaseCoalitions_valid.2.1 := by
  rfl

/-- Winning coalition membership in `example8ILMWCCounterexampleBase`. -/
@[simp]
theorem mem_example8ILMWCCounterexampleBase_winning_iff {S : Finset (Fin 5)} :
    S ∈ example8ILMWCCounterexampleBase.winning ↔
      ∃ W ∈ example8ILMWCCounterexampleBaseCoalitions, W ⊆ S := by
  rw [example8ILMWCCounterexampleBase_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- Minimal winning coalitions of `example8ILMWCCounterexampleBase`. -/
@[simp]
theorem minWinningCoalitions_example8ILMWCCounterexampleBase :
    example8ILMWCCounterexampleBase.minWinningCoalitions =
      example8ILMWCCounterexampleBaseCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example8ILMWCCounterexampleBaseCoalitions_valid.1
    example8ILMWCCounterexampleBaseCoalitions_valid.2.1
    example8ILMWCCounterexampleBaseCoalitions_valid.2.2

/-- Extended game $\mathcal{W}^{v'}_{\min} = \{\{1, 3\}, \{2, 4\}, \{2, 3, 5\}\}$
(`{{0, 2}, {1, 3}, {1, 2, 4}}`) on `Fin 5`. -/
@[expose]
def example8ILMWCCounterexampleExtCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 3}, {1, 2, 4}}

/-- Definitional expansion of `example8ILMWCCounterexampleExtCoalitions`. -/
theorem example8ILMWCCounterexampleExtCoalitions_def :
    example8ILMWCCounterexampleExtCoalitions = {{0, 2}, {1, 3}, {1, 2, 4}} := rfl

/-- `example8ILMWCCounterexampleExtCoalitions` is valid. -/
theorem example8ILMWCCounterexampleExtCoalitions_valid :
    example8ILMWCCounterexampleExtCoalitions.Nonempty ∧
    ∅ ∉ example8ILMWCCounterexampleExtCoalitions ∧
    IsAntichain (· ⊆ ·) (example8ILMWCCounterexampleExtCoalitions : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ example8ILMWCCounterexampleExtCoalitions,
    ∀ B ∈ example8ILMWCCounterexampleExtCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The extended game $v'$ with $\mathcal{W}^{v'}_{\min} = \{\{1, 3\}, \{2, 4\}, \{2, 3, 5\}\}$. -/
def example8ILMWCCounterexampleExt : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example8ILMWCCounterexampleExtCoalitions
    example8ILMWCCounterexampleExtCoalitions_valid.1
    example8ILMWCCounterexampleExtCoalitions_valid.2.1

/-- Definitional expansion of `example8ILMWCCounterexampleExt`. -/
theorem example8ILMWCCounterexampleExt_def :
    example8ILMWCCounterexampleExt =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions
        example8ILMWCCounterexampleExtCoalitions
        example8ILMWCCounterexampleExtCoalitions_valid.1
        example8ILMWCCounterexampleExtCoalitions_valid.2.1 := by
  rfl

/-- Winning coalition membership in `example8ILMWCCounterexampleExt`. -/
@[simp]
theorem mem_example8ILMWCCounterexampleExt_winning_iff {S : Finset (Fin 5)} :
    S ∈ example8ILMWCCounterexampleExt.winning ↔
      ∃ W ∈ example8ILMWCCounterexampleExtCoalitions, W ⊆ S := by
  rw [example8ILMWCCounterexampleExt_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- Minimal winning coalitions of `example8ILMWCCounterexampleExt`. -/
@[simp]
theorem minWinningCoalitions_example8ILMWCCounterexampleExt :
    example8ILMWCCounterexampleExt.minWinningCoalitions =
      example8ILMWCCounterexampleExtCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example8ILMWCCounterexampleExtCoalitions_valid.1
    example8ILMWCCounterexampleExtCoalitions_valid.2.1
    example8ILMWCCounterexampleExtCoalitions_valid.2.2

/-- In `example8ILMWCCounterexampleBase` ($v$), players `4` (index `3`) and `3` (index `2`) are
desirability-incomparable with $\theta_v(4) = \theta_v(3) = (0, 1, 0, 0, 0)$ and
$B^v(4) = 2 > 1 = B^v(3)$ (so the unguarded formula of Example 8 ranks $4 \, P^v \, 3$), yet
`example8ILMWCCounterexampleExt` ($v'$) is a valid ILMWC extension by $\mathcal{S}_h =
\{\{2, 3, 5\}\}$ of size $3 > h = 2$ in which $\theta_{v'}(3) = (0, 1, 1, 0, 0) >_L
(0, 1, 0, 0, 0) = \theta_{v'}(4)$ (so the unguarded formula ranks $3 \, P^{v'} \, 4$). -/
theorem example8_unguarded_violates_ilmwc :
    IsILMWCExtension example8ILMWCCounterexampleBase example8ILMWCCounterexampleExt
      3 2 {{1, 2, 4}} ∧
    ¬ example8ILMWCCounterexampleBase.Desirable 3 2 ∧
    ¬ example8ILMWCCounterexampleBase.Desirable 2 3 ∧
    example8ILMWCCounterexampleBase.theta 3 = example8ILMWCCounterexampleBase.theta 2 ∧
    example8ILMWCCounterexampleBase.maxMinPartnerIndex 2 <
      example8ILMWCCounterexampleBase.maxMinPartnerIndex 3 ∧
    lexGt (example8ILMWCCounterexampleExt.theta 2) (example8ILMWCCounterexampleExt.theta 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isILMWCExtension_iff]
    simp only [SimpleGame.maxCoalitionSizePair_def,
      minWinningCoalitions_example8ILMWCCounterexampleBase,
      minWinningCoalitions_example8ILMWCCounterexampleExt]
    exact ⟨by decide, by decide⟩
  · simp only [GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example8ILMWCCounterexampleBase_winning_iff]
    decide
  · simp only [GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example8ILMWCCounterexampleBase_winning_iff]
    decide
  · funext m
    simp only [SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
      minWinningCoalitions_example8ILMWCCounterexampleBase]
    revert m; decide
  · have hmwc :
        (example8ILMWCCounterexampleBase : SimpleGame (Fin (4 + 1))).minWinningCoalitions =
          example8ILMWCCounterexampleBaseCoalitions :=
      minWinningCoalitions_example8ILMWCCounterexampleBase
    simp only [SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def, hmwc]
    decide
  · rw [lexGt_iff]
    simp only [SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
      minWinningCoalitions_example8ILMWCCounterexampleExt]
    refine ⟨⟨2, by decide⟩, fun t ht ↦ ?_, by decide⟩
    revert t ht; decide

/-! #### 2b. The guarded tie-breaking ranking solution `noAMWCSolution` -/

/-- Guard predicate specifying when the $B^v$ tie-breaker of Example 8 can be activated without
conflicting with Desirable Monotonicity or ILMWC extensions:
1. every equally desirable pair $i \sim^v j$ has $B^v(i) = B^v(j)$, and
2. for every pair $(i, j)$ with $\theta_v(i) = \theta_v(j)$, every minimal winning coalition of $v$
   has size $\le v.\mathrm{maxCoalitionSizePair}\,i\,j$ and every coalition of size
   $> v.\mathrm{maxCoalitionSizePair}\,i\,j$ is already winning in $v$ (so no proper ILMWC
   extension exists on $(i, j)$). -/
def SimpleGame.CanBreakTies {n : ℕ} (v : SimpleGame (Fin (n + 1))) : Prop :=
  (∀ i j : Fin (n + 1), v.EquallyDesirable i j →
    v.maxMinPartnerIndex i = v.maxMinPartnerIndex j) ∧
  (∀ i j : Fin (n + 1), (∀ m, v.theta i m = v.theta j m) →
    (∀ W ∈ v.minWinningCoalitions, W.card ≤ v.maxCoalitionSizePair i j) ∧
    (∀ S : Finset (Fin (n + 1)), v.maxCoalitionSizePair i j < S.card → S ∈ v.winning))

/-- Definitional expansion of `SimpleGame.CanBreakTies`. -/
theorem SimpleGame.canBreakTies_def {n : ℕ} (v : SimpleGame (Fin (n + 1))) :
    v.CanBreakTies =
      ((∀ i j : Fin (n + 1), v.EquallyDesirable i j →
        v.maxMinPartnerIndex i = v.maxMinPartnerIndex j) ∧
      (∀ i j : Fin (n + 1), (∀ m, v.theta i m = v.theta j m) →
        (∀ W ∈ v.minWinningCoalitions, W.card ≤ v.maxCoalitionSizePair i j) ∧
        (∀ S : Finset (Fin (n + 1)), v.maxCoalitionSizePair i j < S.card → S ∈ v.winning))) := by
  rfl

/-- Logical characterization of `SimpleGame.CanBreakTies`. -/
theorem SimpleGame.canBreakTies_iff {n : ℕ} {v : SimpleGame (Fin (n + 1))} :
    v.CanBreakTies ↔
      (∀ i j : Fin (n + 1), v.EquallyDesirable i j →
        v.maxMinPartnerIndex i = v.maxMinPartnerIndex j) ∧
      (∀ i j : Fin (n + 1), (∀ m, v.theta i m = v.theta j m) →
        (∀ W ∈ v.minWinningCoalitions, W.card ≤ v.maxCoalitionSizePair i j) ∧
        (∀ S : Finset (Fin (n + 1)), v.maxCoalitionSizePair i j < S.card → S ∈ v.winning)) := by
  rw [SimpleGame.canBreakTies_def]

/-- Guarded $B^v(i)$ tie-breaker of Example 8: equals `v.maxMinPartnerIndex i` ($B^v(i)$) when
`v.CanBreakTies` holds, and `0` otherwise. -/
noncomputable def SimpleGame.tieBreaker {n : ℕ} (v : SimpleGame (Fin (n + 1)))
    (i : Fin (n + 1)) : ℕ := by
  classical
  exact if v.CanBreakTies then v.maxMinPartnerIndex i else 0

/-- Definitional expansion of `SimpleGame.tieBreaker`. -/
theorem SimpleGame.tieBreaker_def {n : ℕ} (v : SimpleGame (Fin (n + 1))) (i : Fin (n + 1)) :
    v.tieBreaker i =
      @ite ℕ v.CanBreakTies (Classical.propDecidable _) (v.maxMinPartnerIndex i) 0 := by
  rfl

/-- Evaluation of `v.tieBreaker i` when `v.CanBreakTies` holds. -/
theorem SimpleGame.tieBreaker_of_canBreakTies {n : ℕ} {v : SimpleGame (Fin (n + 1))}
    (h : v.CanBreakTies) (i : Fin (n + 1)) :
    v.tieBreaker i = v.maxMinPartnerIndex i := by
  classical
  rw [SimpleGame.tieBreaker_def]
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

/-- Evaluation of `v.tieBreaker i` when `¬ v.CanBreakTies` holds. -/
theorem SimpleGame.tieBreaker_of_not_canBreakTies {n : ℕ} {v : SimpleGame (Fin (n + 1))}
    (h : ¬ v.CanBreakTies) (i : Fin (n + 1)) :
    v.tieBreaker i = 0 := by
  classical
  rw [SimpleGame.tieBreaker_def]
  exact ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

/-- The game `example5Game` ($v_\pi$ of Examples 5 and 8) satisfies `CanBreakTies`, so its
tie-breaker is directly $B^{v_\pi}(i) = \mathrm{maxMinPartnerIndex}\,v_\pi\,i$. -/
theorem canBreakTies_example5Game : example5Game.CanBreakTies := by
  rw [SimpleGame.canBreakTies_iff (n := 4)]
  have hmwc : (example5Game : SimpleGame (Fin (4 + 1))).minWinningCoalitions =
      example5MinCoalitions := minWinningCoalitions_example5Game
  refine ⟨fun (i j : Fin 5) ↦ ?_, fun (i j : Fin 5) ↦ ?_⟩
  · simp only [GameTheory.Coalition.SimpleGame.equallyDesirable_iff,
      GameTheory.Coalition.SimpleGame.desirable_iff,
      SimpleGame.maxMinPartnerIndex_def, SimpleGame.minPartnerIndex_def]
    rw [hmwc, example5Game_def]
    simp only [GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]
    fin_cases i <;> fin_cases j <;> decide
  · simp only [SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
      SimpleGame.maxCoalitionSizePair_def]
    rw [hmwc, example5Game_def]
    simp only [GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]
    intro _
    refine ⟨?_, fun (S : Finset (Fin 5)) ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases j <;> revert S <;> decide

/-- The ranking solution $R_{AMWC}$ (`noAMWCSolution`) of Example 8 (`\label{nodca}`,
`main.tex`, lines 581–598): players are ordered lexicographically by
$\theta_v(i)$ first and by the guarded $B^v(i)$ tie-breaker second. -/
noncomputable def noAMWCSolution {n : ℕ} : RankingSolution (Fin (n + 1)) :=
  fun v ↦
    { rel := fun i j ↦
        lexGe (v.theta i) (v.theta j) ∧
        (v.theta i = v.theta j → v.tieBreaker j ≤ v.tieBreaker i)
      isPreferenceRel := Order.isPreferenceRel_iff.mpr
        ⟨fun i j ↦ by
          rcases (lrmSolution v).trichotomy i j with hlt | hEq | hgt
          · rw [GameTheory.WeakOrderPref.strict_iff, lrmSolution_apply,
              lrmSolution_apply] at hlt
            refine Or.inl ⟨hlt.1, fun h ↦ False.elim (hlt.2 ?_)⟩
            rw [h]
            exact (lrmSolution_apply v j j).mp ((lrmSolution v).refl j)
          · rw [GameTheory.WeakOrderPref.indiff_iff, lrmSolution_apply,
              lrmSolution_apply] at hEq
            rcases le_total (v.tieBreaker j) (v.tieBreaker i) with hle | hle
            · exact Or.inl ⟨hEq.1, fun _ ↦ hle⟩
            · exact Or.inr ⟨hEq.2, fun _ ↦ hle⟩
          · rw [GameTheory.WeakOrderPref.strict_iff, lrmSolution_apply,
              lrmSolution_apply] at hgt
            refine Or.inr ⟨hgt.1, fun h ↦ False.elim (hgt.2 ?_)⟩
            rw [h]
            exact (lrmSolution_apply v i i).mp ((lrmSolution v).refl i),
        fun {i j k} hij hjk ↦ by
          refine ⟨(lrmSolution_apply v i k).mp
            ((lrmSolution v).trans ((lrmSolution_apply v i j).mpr hij.1)
              ((lrmSolution_apply v j k).mpr hjk.1)), fun hik_eq ↦ ?_⟩
          have hji : lexGe (v.theta j) (v.theta i) := hik_eq ▸ hjk.1
          have hij_eq : v.theta i = v.theta j := by
            rw [← lrmSymm_iff v i j, lrmSymm_def, GameTheory.WeakOrderPref.indiff_iff,
              lrmSolution_apply, lrmSolution_apply]
            exact ⟨hij.1, hji⟩
          have hjk_eq : v.theta j = v.theta k := hij_eq.symm.trans hik_eq
          exact (hjk.2 hjk_eq).trans (hij.2 hij_eq)⟩ }

/-- Definitional expansion of `noAMWCSolution`. -/
theorem noAMWCSolution_def {n : ℕ} (v : SimpleGame (Fin (n + 1))) (i j : Fin (n + 1)) :
    noAMWCSolution v i j =
      (lexGe (v.theta i) (v.theta j) ∧
        (v.theta i = v.theta j → v.tieBreaker j ≤ v.tieBreaker i)) := by
  rfl

/-- Explicit characterization of `noAMWCSolution v i j`. -/
@[simp]
theorem noAMWCSolution_apply {n : ℕ} (v : SimpleGame (Fin (n + 1))) (i j : Fin (n + 1)) :
    noAMWCSolution v i j ↔
      lexGe (v.theta i) (v.theta j) ∧
      (v.theta i = v.theta j → v.tieBreaker j ≤ v.tieBreaker i) :=
  Iff.rfl

/-- Characterization of the strict part `(noAMWCSolution v).Strict i j`. -/
theorem noAMWCSolution_asymmPart_iff {n : ℕ} (v : SimpleGame (Fin (n + 1)))
    (i j : Fin (n + 1)) :
    (noAMWCSolution v).Strict i j ↔
      lexGt (v.theta i) (v.theta j) ∨
      (v.theta i = v.theta j ∧ v.tieBreaker j < v.tieBreaker i) := by
  simp only [GameTheory.WeakOrderPref.strict_iff, noAMWCSolution_apply, lexGe_iff, ← lexGt_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h1 with hEq | hgt
    · right
      refine ⟨hEq, lt_of_le_of_ne (h2 hEq) fun htb ↦
        hnot ⟨Or.inl hEq.symm, fun _ ↦ htb.ge⟩⟩
    · exact Or.inl hgt
  · rcases h with hgt | ⟨hEq, hlt⟩
    · have hgt_lt : toLex (v.theta j) < toLex (v.theta i) := by rwa [← lexGt_def]
      refine ⟨⟨Or.inr hgt, fun hEq ↦ False.elim (lt_irrefl _ (hEq ▸ hgt_lt))⟩, ?_⟩
      rintro ⟨hEq | hgt', _⟩
      · exact lt_irrefl _ (hEq ▸ hgt_lt)
      · have hgt'_lt : toLex (v.theta i) < toLex (v.theta j) := by rwa [← lexGt_def]
        exact lt_irrefl _ (lt_trans hgt_lt hgt'_lt)
    · refine ⟨⟨Or.inl hEq, fun _ ↦ hlt.le⟩, ?_⟩
      rintro ⟨_, hle⟩
      exact not_le_of_gt hlt (hle hEq.symm)

/-- Example 8 (`\label{nodca}`, `main.tex`, lines 595–597):
The ranking solution `noAMWCSolution` satisfies Property 1 (Desirable Monotonicity). -/
theorem satisfiesDesirableMonotonicity_noAMWCSolution {n : ℕ} :
    SatisfiesDesirableMonotonicity (noAMWCSolution (n := n)) := by
  rw [satisfiesDesirableMonotonicity_iff]
  intro v i j
  refine ⟨fun hEq ↦ ?_, fun hStrict ↦ ?_⟩
  · have hI_lrm : (lrmSolution v).Indiff i j :=
      (satisfiesDesirableMonotonicity_iff.mp
        satisfiesDesirableMonotonicity_lrmSolution v i j).1 hEq
    rw [GameTheory.WeakOrderPref.indiff_iff, lrmSolution_apply,
      lrmSolution_apply] at hI_lrm
    have htb : v.tieBreaker i = v.tieBreaker j := by
      by_cases hcan : v.CanBreakTies
      · rw [v.tieBreaker_of_canBreakTies hcan i, v.tieBreaker_of_canBreakTies hcan j]
        exact hcan.1 i j hEq
      · rw [v.tieBreaker_of_not_canBreakTies hcan i, v.tieBreaker_of_not_canBreakTies hcan j]
    rw [GameTheory.WeakOrderPref.indiff_iff, noAMWCSolution_apply, noAMWCSolution_apply]
    exact ⟨⟨hI_lrm.1, fun _ ↦ htb.ge⟩, ⟨hI_lrm.2, fun _ ↦ htb.le⟩⟩
  · have hP_lrm : (lrmSolution v).Strict i j :=
      (satisfiesDesirableMonotonicity_iff.mp
        satisfiesDesirableMonotonicity_lrmSolution v i j).2 hStrict
    rw [← lrmAsymm_def] at hP_lrm
    rw [noAMWCSolution_asymmPart_iff]
    exact Or.inl ((lrmAsymm_iff v i j).mp hP_lrm)

/-- Example 8 (`\label{nodca}`, `main.tex`, lines 595–597):
The ranking solution `noAMWCSolution` satisfies Property 3 (ILMWC). -/
theorem satisfiesILMWC_noAMWCSolution {n : ℕ} :
    SatisfiesILMWC (noAMWCSolution (n := n)) := by
  rw [satisfiesILMWC_iff]
  intro v v' i j 𝒮_h hext hP
  rw [noAMWCSolution_asymmPart_iff] at hP ⊢
  rcases hP with hgt | ⟨htheta, hlt⟩
  · have hP_lrm : (lrmSolution v).Strict i j := by
      rw [← lrmAsymm_def]
      exact (lrmAsymm_iff v i j).mpr hgt
    have hP'_lrm : (lrmSolution v').Strict i j :=
      (satisfiesILMWC_iff.mp satisfiesILMWC_lrmSolution) v v' i j 𝒮_h hext hP_lrm
    rw [← lrmAsymm_def] at hP'_lrm
    exact Or.inl ((lrmAsymm_iff v' i j).mp hP'_lrm)
  · rw [isILMWCExtension_iff] at hext
    have hcan : v.CanBreakTies := by
      by_contra hnot
      rw [v.tieBreaker_of_not_canBreakTies hnot i,
        v.tieBreaker_of_not_canBreakTies hnot j] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨hle_max, hwin_gt⟩ := hcan.2 i j (congrFun htheta)
    have h𝒮_empty : 𝒮_h = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      have hgt_S : v.maxCoalitionSizePair i j < S.card := hext.1 S hS
      have hwin_S : S ∈ v.winning := hwin_gt S hgt_S
      obtain ⟨W, hW_mem, hWS⟩ := v.mem_winning_iff_exists_mem_minWinningCoalitions.mp hwin_S
      have hW_card : W.card ≤ v.maxCoalitionSizePair i j := hle_max W hW_mem
      have hW_ne_S : W ≠ S := fun hEq ↦ by
        have := congrArg Finset.card hEq
        omega
      have hW_mem' : W ∈ v'.minWinningCoalitions := by
        rw [hext.2]
        exact mem_union_left _ hW_mem
      have hS_mem' : S ∈ v'.minWinningCoalitions := by
        rw [hext.2]
        exact mem_union_right _ hS
      exact v'.isAntichain_minWinningCoalitions hW_mem' hS_mem' hW_ne_S hWS
    have hv_eq : v' = v := by
      apply GameTheory.Coalition.SimpleGame.ext_minWinningCoalitions
      rw [hext.2, h𝒮_empty, union_empty]
    subst hv_eq
    exact Or.inr ⟨htheta, hlt⟩

/-- In Example 8 (`\label{nodca}`, `main.tex`, line 597),
`noAMWCSolution` ranks players `3` and `4` (indices `2` and `3`) as indifferent in `example4Game`
($3 \, I_{AMWC}^v \, 4$), while ranking player `4` strictly above player `3` in `example5Game`
($4 \, P_{AMWC}^{v_\pi} \, 3$). -/
theorem noAMWCSolution_example4Game_and_example5Game :
    (noAMWCSolution example4Game).Indiff 2 3 ∧
    (noAMWCSolution example5Game).Strict 3 2 := by
  refine ⟨?_, ?_⟩
  · have hI_lrm : lrmSymm example4Game 2 3 := lrm_eq_desirable_example4Game.2.2.1
    rw [lrmSymm_def, GameTheory.WeakOrderPref.indiff_iff, lrmSolution_apply,
      lrmSolution_apply] at hI_lrm
    have htb : example4Game.tieBreaker 2 = example4Game.tieBreaker 3 := by
      by_cases hcan : example4Game.CanBreakTies
      · rw [example4Game.tieBreaker_of_canBreakTies hcan 2,
          example4Game.tieBreaker_of_canBreakTies hcan 3,
          maxMinPartnerIndex_example4Game.1, maxMinPartnerIndex_example4Game.2]
      · rw [example4Game.tieBreaker_of_not_canBreakTies hcan 2,
          example4Game.tieBreaker_of_not_canBreakTies hcan 3]
    rw [GameTheory.WeakOrderPref.indiff_iff, noAMWCSolution_apply, noAMWCSolution_apply]
    exact ⟨⟨hI_lrm.1, fun _ ↦ htb.ge⟩, ⟨hI_lrm.2, fun _ ↦ htb.le⟩⟩
  · rw [noAMWCSolution_asymmPart_iff]
    right
    refine ⟨?_, ?_⟩
    · funext m
      have hmwc : (example5Game : SimpleGame (Fin (4 + 1))).minWinningCoalitions =
          example5MinCoalitions := minWinningCoalitions_example5Game
      simp only [SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter, hmwc]
      revert m; decide
    · rw [example5Game.tieBreaker_of_canBreakTies canBreakTies_example5Game 3,
        example5Game.tieBreaker_of_canBreakTies canBreakTies_example5Game 2,
        maxMinPartnerIndex_example5Game.1, maxMinPartnerIndex_example5Game.2]
      decide

/-- Example 8 (`\label{nodca}`, `main.tex`, lines 595–598):
The ranking solution `noAMWCSolution` does NOT satisfy Property 2 (AMWC). -/
theorem not_satisfiesAMWC_noAMWCSolution :
    ¬ SatisfiesAMWC (noAMWCSolution (n := 4)) := by
  intro hAMWC
  have hpair := isAMWCPair_example4Game_example5Game
  have hI_v : (noAMWCSolution example4Game).Indiff 2 3 :=
    noAMWCSolution_example4Game_and_example5Game.1
  have hP_vπ : (noAMWCSolution example5Game).Strict 3 2 :=
    noAMWCSolution_example4Game_and_example5Game.2
  have hI_vπ : (noAMWCSolution example5Game).Indiff 2 3 :=
    (hAMWC.indiff_iff hpair).mp hI_v
  rw [GameTheory.WeakOrderPref.strict_iff] at hP_vπ
  rw [GameTheory.WeakOrderPref.indiff_iff] at hI_vπ
  exact hP_vπ.2 hI_vπ.1

/-- Example 8 (`\label{nodca}`, `main.tex`, lines 595–598):
The ranking solution `noAMWCSolution` also violates the literal single-direction AMWC formula
`SatisfiesAMWCLiteral` on `example4Game` vs `example5Game` for players `3` and `4` (indices `2`
and `3`). -/
theorem not_satisfiesAMWCLiteral_noAMWCSolution :
    ¬ SatisfiesAMWCLiteral (noAMWCSolution (n := 4)) := by
  intro hAMWC
  have hpair := isAMWCPair_example4Game_example5Game
  have hI_v : (noAMWCSolution example4Game).Indiff 2 3 :=
    noAMWCSolution_example4Game_and_example5Game.1
  have hP_vπ : (noAMWCSolution example5Game).Strict 3 2 :=
    noAMWCSolution_example4Game_and_example5Game.2
  rw [GameTheory.WeakOrderPref.indiff_iff] at hI_v
  rw [GameTheory.WeakOrderPref.strict_iff] at hP_vπ
  exact hP_vπ.2 (((satisfiesAMWCLiteral_iff.mp hAMWC)
    example4Game example5Game 2 3 _ hpair).mp hI_v.1)

end Example8

end

end Papers.arxiv_2207_07302
